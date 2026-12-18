// sn_sat_tool_r06.cpp - High-speed C++17 SAT encoder/decoder/verifier for Sorting Networks (Round 6).
// Incorporates lossless Codish et al. (2019, JCSS 104:184-201) & Wang (2025, arXiv:2511.04107) optimizations:
//   1. Exact last-two-layer constraints (when suffix_D is empty): span<=1 on d-1, span<=3 on d-2,
//      (i,i+3) -> (i,i+1) & (i+2,i+3), (i,i+2) -> (i,i+1) | (i+1,i+2), optional maximal d-1 + Lemma 9.
//   2. Incremental one_up / one_down O(n^2 d) auxiliary extension variables (mirror-shared when sym).
//   3. Strict per-vector active window [first_one, last_zero] clamping for comparator & bypass clauses.
//   4. Pairwise binary AMO (zero aux vars) or Sinz sequential counter (--amo pairwise|sinz).
//   5. Mirror-complement U halving (--sym-halve-u) when all remaining layers & suffix_D are symmetric.
//   6. Controllable partial symmetry breaking (--sym-layers K: first K layers sym, rest asymmetric).
//   7. Channel permutation window minimization (--opt-window) with right-to-left Knuth standardization.
//   8. Mandatory adjacent comparator clauses (--mand-adj, Knuth TAOCP 5.3.4 Ex. 37).
//   9. Exact sequential-counter cardinality (--max-ce / --min-ce) + optional --max-span-seq.
//  10. Sequential-comparator mode (suffix-size / window-size / lb-size) with mandatory adjacent & last-2 pruning.
//
// Compile: g++ -O3 -std=c++17 -Wall -Wextra sn_sat_tool_r06.cpp -o sn_sat_tool_r06

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int LIT_TRUE = 1000000000;
constexpr int LIT_FALSE = -1000000000;

struct Comp {
    int i, j;
    bool operator==(const Comp& o) const { return i == o.i && j == o.j; }
    bool operator<(const Comp& o) const { return i != o.i ? i < o.i : j < o.j; }
};

struct Op {
    std::vector<Comp> comps;
    int cost = 1;
    uint32_t wire_mask = 0;
};

static inline uint32_t n_mask(int n) {
    return (n >= 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);
}

static inline bool is_sorted_u32(uint32_t x, int n) {
    uint32_t mask = n_mask(n);
    return ((x & ~(x >> 1)) & (mask >> 1)) == 0u;
}

static inline uint32_t apply_comp_u32(uint32_t x, int i, int j) {
    uint32_t bi = (x >> i) & 1u;
    uint32_t bj = (x >> j) & 1u;
    if (bi > bj) x ^= (1u << i) | (1u << j);
    return x;
}

static inline int popcount_u32(uint32_t x) {
    return __builtin_popcount(x);
}

static inline uint32_t mirror_vec_u32(uint32_t x, int n) {
    uint32_t m = 0;
    for (int w = 0; w < n; ++w) {
        uint32_t b = 1u - ((x >> (n - 1 - w)) & 1u);
        m |= (b << w);
    }
    return m;
}

static inline uint32_t permute_vec_u32(uint32_t x, int n, const std::vector<int>& perm) {
    // Wire w maps to output wire perm[w].
    uint32_t y = 0;
    for (int w = 0; w < n; ++w) {
        if ((x >> w) & 1u) y |= (1u << perm[w]);
    }
    return y;
}

struct VecStats {
    int wt = 0;
    int first_one = 0;
    int last_zero = -1;
    int64_t score = 0;
};

static inline VecStats analyze_vec(uint32_t x, int n) {
    VecStats st;
    st.wt = popcount_u32(x);
    uint32_t m = n_mask(n);
    uint32_t z = (~x) & m;
    st.first_one = (x == 0u) ? n : __builtin_ctz(x);
    st.last_zero = (z == 0u) ? -1 : (31 - __builtin_clz(z));
    if (st.first_one <= st.last_zero) {
        int span = st.last_zero - st.first_one;
        int split = n - st.wt;
        uint32_t lom = (split <= 0) ? 0u : ((split >= 32) ? 0xFFFFFFFFu : ((1u << split) - 1u));
        int hd = 2 * popcount_u32(x & lom);
        int adj = popcount_u32((x & ~(x >> 1)) & (m >> 1));
        st.score = (int64_t)span * 1000 + hd * 40 + adj * 10;
    }
    return st;
}

static bool parse_int_csv(const std::string& s, std::vector<int>& out) {
    out.clear();
    if (s.empty()) return true;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, ',')) {
        if (item.empty()) return false;
        char* endp = nullptr;
        long val = std::strtol(item.c_str(), &endp, 10);
        if (endp == item.c_str() || *endp != '\0' || val < 0 || val > 1000000) return false;
        out.push_back(static_cast<int>(val));
    }
    return !out.empty();
}

static std::vector<std::vector<Comp>> group_layers(int n, const std::vector<Comp>& cs) {
    std::vector<int> step(n, 0);
    int max_s = 0;
    std::vector<std::vector<Comp>> layers;
    for (auto c : cs) {
        int s = std::max(step[c.i], step[c.j]) + 1;
        step[c.i] = step[c.j] = s;
        if (s > max_s) {
            max_s = s;
            layers.resize(max_s);
        }
        layers[s - 1].push_back(c);
    }
    return layers;
}

static int network_depth(int n, const std::vector<Comp>& cs) {
    std::vector<int> step(n, 0);
    int max_s = 0;
    for (auto c : cs) {
        int s = std::max(step[c.i], step[c.j]) + 1;
        step[c.i] = step[c.j] = s;
        max_s = std::max(max_s, s);
    }
    return max_s;
}

static bool is_symmetric_net(int n, const std::vector<Comp>& cs) {
    auto layers = group_layers(n, cs);
    for (auto& layer : layers) {
        std::vector<Comp> norm = layer;
        std::vector<Comp> mir;
        mir.reserve(layer.size());
        for (auto c : layer) {
            mir.push_back({n - 1 - c.j, n - 1 - c.i});
        }
        std::sort(norm.begin(), norm.end());
        std::sort(mir.begin(), mir.end());
        if (norm != mir) return false;
    }
    return true;
}

// Left-to-right Knuth standardization (TAOCP 5.3.4 Ex. 16, formalized in SortNet/LowerBounds.lean):
// converts ANY general comparator sorting network into a standard one (i < j) with identical size & depth.
static std::vector<Comp> standardize_ltr(const std::vector<Comp>& gen_cs) {
    std::vector<Comp> out = gen_cs;
    for (size_t t = 0; t < out.size(); ++t) {
        int a = out[t].i, b = out[t].j;
        if (a > b) {
            out[t] = {b, a};
            for (size_t k = t + 1; k < out.size(); ++k) {
                if (out[k].i == a) out[k].i = b;
                else if (out[k].i == b) out[k].i = a;
                if (out[k].j == a) out[k].j = b;
                else if (out[k].j == b) out[k].j = a;
            }
        }
    }
    return out;
}

static bool load_net_json(const std::string& path, int& n, std::vector<Comp>& cs) {
    std::ifstream f(path);
    if (!f) return false;
    std::stringstream ss;
    ss << f.rdbuf();
    std::string s = ss.str();
    auto pn = s.find("\"n\"");
    if (pn == std::string::npos) return false;
    auto pc = s.find(':', pn);
    if (pc == std::string::npos) return false;
    n = std::atoi(s.c_str() + pc + 1);
    auto pa = s.find("\"comparators\"");
    if (pa == std::string::npos) return false;
    auto lb = s.find('[', pa);
    if (lb == std::string::npos) return false;
    size_t i = lb + 1;
    cs.clear();
    while (i < s.size()) {
        if (s[i] == ']') break;
        if (s[i] == '[') {
            int a = 0, b = 0;
            if (std::sscanf(s.c_str() + i, "[%d, %d]", &a, &b) == 2 ||
                std::sscanf(s.c_str() + i, "[%d,%d]", &a, &b) == 2) {
                if (a < 0 || b < 0 || a >= n || b >= n || a == b) return false;
                cs.push_back({std::min(a, b), std::max(a, b)});
            }
            i = s.find(']', i);
            if (i == std::string::npos) break;
        }
        ++i;
    }
    return n >= 2;
}

static bool save_net_json(const std::string& path, int n, const std::vector<Comp>& cs, const std::string& source = "") {
    std::ofstream f(path);
    if (!f) return false;
    int d = network_depth(n, cs);
    f << "{\n";
    f << "  \"n\": " << n << ",\n";
    f << "  \"size\": " << cs.size() << ",\n";
    f << "  \"depth\": " << d << ",\n";
    if (!source.empty()) {
        f << "  \"source\": \"" << source << "\",\n";
    }
    f << "  \"comparators\": [";
    for (size_t k = 0; k < cs.size(); ++k) {
        if (k) f << ", ";
        f << "[" << cs[k].i << ", " << cs[k].j << "]";
    }
    f << "]\n";
    f << "}\n";
    return true;
}

// Exact incremental component-product output-set computation for ANY prefix A on n <= 32.
static bool compute_exact_prefix_oset(int n, const std::vector<Comp>& prefix,
                                      std::vector<uint32_t>& out, size_t max_limit = 4000000) {
    if (n < 2 || n > 32) return false;
    if (prefix.empty()) {
        if (n > 22) return false;
        size_t total = 1ULL << n;
        if (total > max_limit) return false;
        out.resize(total);
        for (size_t x = 0; x < total; ++x) out[x] = static_cast<uint32_t>(x);
        return true;
    }

    auto layers = group_layers(n, prefix);
    std::vector<int> comp_id(n);
    std::vector<std::vector<uint32_t>> comp_sets(n);
    for (int w = 0; w < n; ++w) {
        comp_id[w] = w;
        comp_sets[w] = {0u, 1u << w};
    }

    auto dedup_vec = [](std::vector<uint32_t>& v) {
        std::sort(v.begin(), v.end());
        v.erase(std::unique(v.begin(), v.end()), v.end());
    };

    for (const auto& layer : layers) {
        std::vector<Comp> rem = layer;
        while (!rem.empty()) {
            std::vector<Comp> cross;
            std::vector<bool> touched_comp(n, false);
            for (auto c : rem) {
                int ca = comp_id[c.i];
                int cb = comp_id[c.j];
                if (ca == cb) {
                    for (uint32_t& x : comp_sets[ca]) x = apply_comp_u32(x, c.i, c.j);
                    touched_comp[ca] = true;
                } else {
                    cross.push_back(c);
                }
            }
            for (int c = 0; c < n; ++c) {
                if (touched_comp[c]) dedup_vec(comp_sets[c]);
            }
            if (cross.empty()) break;

            size_t best_idx = 0;
            size_t best_prod = std::numeric_limits<size_t>::max();
            for (size_t idx = 0; idx < cross.size(); ++idx) {
                int ca = comp_id[cross[idx].i];
                int cb = comp_id[cross[idx].j];
                size_t sa = comp_sets[ca].size();
                size_t sb = comp_sets[cb].size();
                if (sa > max_limit / std::max<size_t>(1, sb)) continue;
                size_t p = sa * sb;
                if (p < best_prod) {
                    best_prod = p;
                    best_idx = idx;
                }
            }
            if (best_prod == std::numeric_limits<size_t>::max()) return false;

            Comp mc = cross[best_idx];
            int keep = std::min(comp_id[mc.i], comp_id[mc.j]);
            int drop = std::max(comp_id[mc.i], comp_id[mc.j]);
            std::vector<uint32_t> merged;
            merged.reserve(comp_sets[keep].size() * comp_sets[drop].size());
            for (uint32_t a : comp_sets[keep]) {
                for (uint32_t b : comp_sets[drop]) {
                    merged.push_back(a | b);
                }
            }
            comp_sets[keep].swap(merged);
            comp_sets[drop].clear();
            for (int w = 0; w < n; ++w) {
                if (comp_id[w] == drop) comp_id[w] = keep;
            }
            rem.swap(cross);
        }
    }

    std::vector<std::vector<uint32_t>> active;
    for (int c = 0; c < n; ++c) {
        if (!comp_sets[c].empty()) active.push_back(std::move(comp_sets[c]));
    }
    std::sort(active.begin(), active.end(), [](const auto& a, const auto& b) {
        return a.size() < b.size();
    });
    out = {0u};
    for (const auto& s : active) {
        if (out.size() > max_limit / std::max<size_t>(1, s.size())) return false;
        std::vector<uint32_t> nxt;
        nxt.reserve(out.size() * s.size());
        for (uint32_t a : out) {
            for (uint32_t b : s) nxt.push_back(a | b);
        }
        out.swap(nxt);
    }
    dedup_vec(out);
    return true;
}

static bool verify_network_oset(int n, const std::vector<Comp>& cs) {
    for (auto c : cs) {
        if (c.i < 0 || c.j < 0 || c.i >= n || c.j >= n || c.i >= c.j) return false;
    }
    std::vector<uint32_t> oset;
    if (!compute_exact_prefix_oset(n, cs, oset, 4000000)) return false;
    for (uint32_t x : oset) {
        if (!is_sorted_u32(x, n)) return false;
    }
    return true;
}

// Optimize wire permutation to minimize sum of active window lengths (last_zero - first_one + 1)
// across all unsorted vectors in O (following Codish 2019 / Wang 2025).
static std::vector<int> optimize_window_perm(int n, const std::vector<uint32_t>& O,
                                             bool symmetric, uint32_t seed) {
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    if (O.empty()) return perm;
    if (symmetric && (n % 2 != 0)) symmetric = false;

    std::mt19937 rng(seed);
    std::vector<int> ones(n, 0);
    for (uint32_t x : O) {
        for (int w = 0; w < n; ++w) if ((x >> w) & 1u) ones[w]++;
    }

    // Initial ordering: sort wires by ones count ascending.
    // inv[pos] = original wire currently at position pos.
    std::vector<int> inv(n);
    if (!symmetric) {
        std::iota(inv.begin(), inv.end(), 0);
        std::stable_sort(inv.begin(), inv.end(), [&](int a, int b) { return ones[a] < ones[b]; });
    } else {
        int h = n / 2;
        std::vector<int> reps;
        reps.reserve(h);
        for (int w = 0; w < h; ++w) {
            int mw = n - 1 - w;
            reps.push_back((ones[w] <= ones[mw]) ? w : mw);
        }
        std::stable_sort(reps.begin(), reps.end(), [&](int a, int b) { return ones[a] < ones[b]; });
        for (int p = 0; p < h; ++p) {
            inv[p] = reps[p];
            inv[n - 1 - p] = n - 1 - reps[p];
        }
    }
    for (int p = 0; p < n; ++p) perm[inv[p]] = p;

    auto eval_sum = [&](const std::vector<uint32_t>& curO) -> std::pair<int64_t, int> {
        int64_t sum = 0;
        int mspan = 0;
        uint32_t m = n_mask(n);
        for (uint32_t x : curO) {
            if (x == 0u || x == m) continue;
            int f1 = __builtin_ctz(x);
            int lz = 31 - __builtin_clz((~x) & m);
            if (f1 < lz) {
                int sp = lz - f1 + 1;
                sum += sp;
                if (sp > mspan) mspan = sp;
            }
        }
        return {sum, mspan};
    };

    std::vector<uint32_t> curO(O.size());
    for (size_t k = 0; k < O.size(); ++k) curO[k] = permute_vec_u32(O[k], n, perm);
    auto best = eval_sum(curO);

    for (int pass = 0; pass < 30; ++pass) {
        bool improved = false;
        std::vector<int> pi(n), pj(n);
        std::iota(pi.begin(), pi.end(), 0);
        std::iota(pj.begin(), pj.end(), 0);
        std::shuffle(pi.begin(), pi.end(), rng);
        for (int p : pi) {
            std::shuffle(pj.begin(), pj.end(), rng);
            for (int q : pj) {
                if (p >= q) continue;
                int mp = n - 1 - p, mq = n - 1 - q;
                if (symmetric && mq < p) continue;
                uint32_t bp = 1u << p, bq = 1u << q, bmp = 1u << mp, bmq = 1u << mq;
                bool pair_swap = symmetric && (p + q != n - 1);
                for (uint32_t& x : curO) {
                    uint32_t dp = (x >> p) & 1u, dq = (x >> q) & 1u;
                    if (dp != dq) x ^= (bp | bq);
                    if (pair_swap) {
                        uint32_t dmp = (x >> mp) & 1u, dmq = (x >> mq) & 1u;
                        if (dmp != dmq) x ^= (bmp | bmq);
                    }
                }
                auto sc = eval_sum(curO);
                if (sc < best) {
                    best = sc;
                    std::swap(inv[p], inv[q]);
                    if (pair_swap) std::swap(inv[mp], inv[mq]);
                    improved = true;
                    break;
                } else {
                    // Revert
                    for (uint32_t& x : curO) {
                        if (pair_swap) {
                            uint32_t dmp = (x >> mp) & 1u, dmq = (x >> mq) & 1u;
                            if (dmp != dmq) x ^= (bmp | bmq);
                        }
                        uint32_t dp = (x >> p) & 1u, dq = (x >> q) & 1u;
                        if (dp != dq) x ^= (bp | bq);
                    }
                }
            }
            if (improved) break;
        }
        if (!improved) break;
    }
    for (int p = 0; p < n; ++p) perm[inv[p]] = p;
    return perm;
}

class CnfBuilder {
public:
    int new_var() { return ++num_vars_; }
    int num_vars() const { return num_vars_; }
    size_t num_clauses() const { return num_clauses_; }

    void add_clause(const std::vector<int>& lits) {
        tmp_.clear();
        for (int lit : lits) {
            if (lit == LIT_TRUE) return;
            if (lit == LIT_FALSE) continue;
            tmp_.push_back(lit);
        }
        if (tmp_.size() <= 1) {
            if (tmp_.size() == 1) flat_.push_back(tmp_[0]);
            flat_.push_back(0);
            num_clauses_++;
            return;
        }
        std::sort(tmp_.begin(), tmp_.end());
        int prev = 0;
        size_t w = 0;
        for (int lit : tmp_) {
            if (lit == prev) continue;
            tmp_[w++] = lit;
            prev = lit;
        }
        tmp_.resize(w);
        for (size_t i = 0; i < w; ++i) {
            if (std::binary_search(tmp_.begin() + i + 1, tmp_.end(), -tmp_[i])) return;
        }
        for (int lit : tmp_) flat_.push_back(lit);
        flat_.push_back(0);
        num_clauses_++;
    }

    void add_bin(int a, int b) {
        if (a == LIT_TRUE || b == LIT_TRUE || a == -b) return;
        if (a == LIT_FALSE) {
            if (b != LIT_FALSE) flat_.push_back(b);
            flat_.push_back(0);
            num_clauses_++;
            return;
        }
        if (b == LIT_FALSE || a == b) {
            flat_.push_back(a);
            flat_.push_back(0);
            num_clauses_++;
            return;
        }
        flat_.push_back(a);
        flat_.push_back(b);
        flat_.push_back(0);
        num_clauses_++;
    }

    void add_tern(int a, int b, int c) {
        if (a == LIT_TRUE || b == LIT_TRUE || c == LIT_TRUE) return;
        if (a == LIT_FALSE) { add_bin(b, c); return; }
        if (b == LIT_FALSE) { add_bin(a, c); return; }
        if (c == LIT_FALSE) { add_bin(a, b); return; }
        if (a == -b || a == -c || b == -c) return;
        if (a == b) { add_bin(a, c); return; }
        if (a == c || b == c) { add_bin(a, b); return; }
        flat_.push_back(a);
        flat_.push_back(b);
        flat_.push_back(c);
        flat_.push_back(0);
        num_clauses_++;
    }

    void add_quad(int a, int b, int c, int d) {
        if (a == LIT_TRUE || b == LIT_TRUE || c == LIT_TRUE || d == LIT_TRUE) return;
        if (a == LIT_FALSE) { add_tern(b, c, d); return; }
        if (b == LIT_FALSE) { add_tern(a, c, d); return; }
        if (c == LIT_FALSE) { add_tern(a, b, d); return; }
        if (d == LIT_FALSE) { add_tern(a, b, c); return; }
        add_clause({a, b, c, d});
    }

    void encode_amo_pairwise(const std::vector<int>& lits) {
        for (size_t i = 0; i < lits.size(); ++i) {
            for (size_t j = i + 1; j < lits.size(); ++j) {
                add_bin(-lits[i], -lits[j]);
            }
        }
    }

    void encode_amo_sinz(const std::vector<int>& lits) {
        size_t k = lits.size();
        if (k <= 4) { encode_amo_pairwise(lits); return; }
        std::vector<int> s(k - 1);
        for (size_t i = 0; i + 1 < k; ++i) s[i] = new_var();
        add_bin(-lits[0], s[0]);
        for (size_t i = 1; i + 1 < k; ++i) {
            add_bin(-lits[i], s[i]);
            add_bin(-s[i - 1], s[i]);
            add_bin(-lits[i], -s[i - 1]);
        }
        add_bin(-lits[k - 1], -s[k - 2]);
    }

    void encode_amo(const std::vector<int>& lits, bool pairwise) {
        if (pairwise) encode_amo_pairwise(lits);
        else encode_amo_sinz(lits);
    }

    void encode_eo(const std::vector<int>& lits, bool pairwise) {
        add_clause(lits);
        encode_amo(lits, pairwise);
    }

    bool write_dimacs(const std::string& path, const std::vector<std::string>& comments) const {
        FILE* f = std::fopen(path.c_str(), "w");
        if (!f) return false;
        for (const auto& c : comments) std::fprintf(f, "c %s\n", c.c_str());
        std::fprintf(f, "p cnf %d %zu\n", num_vars_, num_clauses_);
        std::string buf;
        buf.reserve(1 << 20);
        char num_buf[32];
        for (int x : flat_) {
            if (x == 0) {
                buf.append("0\n");
                if (buf.size() >= (1 << 19)) {
                    std::fwrite(buf.data(), 1, buf.size(), f);
                    buf.clear();
                }
            } else {
                int len = std::snprintf(num_buf, sizeof(num_buf), "%d ", x);
                buf.append(num_buf, len);
            }
        }
        if (!buf.empty()) std::fwrite(buf.data(), 1, buf.size(), f);
        std::fclose(f);
        return true;
    }

private:
    int num_vars_ = 0;
    size_t num_clauses_ = 0;
    std::vector<int> flat_;
    std::vector<int> tmp_;
};

struct UvecProblem {
    int n = 0;
    std::string mode;
    std::vector<int> perm; // channel permutation applied to prefix_A outputs to form U
    std::vector<Comp> prefix_A;
    std::vector<Comp> suffix_D;
    std::vector<uint32_t> U;
    bool prefix_sym = false;
    bool suffix_sym = true;
    size_t total_oset = 0;
};

static bool write_uvec(const std::string& path, const UvecProblem& p) {
    std::ofstream f(path);
    if (!f) return false;
    f << "N " << p.n << "\n";
    f << "MODE " << p.mode << "\n";
    f << "PREFIX_SYM " << (p.prefix_sym ? 1 : 0) << "\n";
    f << "TOTAL_OSET " << p.total_oset << "\n";
    f << "PERM " << p.perm.size();
    for (int x : p.perm) f << " " << x;
    f << "\n";
    f << "A " << p.prefix_A.size() << "\n";
    for (auto c : p.prefix_A) f << c.i << " " << c.j << "\n";
    f << "D " << p.suffix_D.size() << "\n";
    for (auto c : p.suffix_D) f << c.i << " " << c.j << "\n";
    f << "U " << p.U.size() << "\n";
    for (uint32_t u : p.U) f << u << "\n";
    return true;
}

static bool read_uvec(const std::string& path, UvecProblem& p) {
    std::ifstream f(path);
    if (!f) return false;
    std::string tag;
    size_t cnt = 0;
    int sym_flag = 0;
    if (!(f >> tag >> p.n) || tag != "N") return false;
    if (!(f >> tag >> p.mode) || tag != "MODE") return false;
    if (!(f >> tag >> sym_flag) || tag != "PREFIX_SYM") return false;
    p.prefix_sym = (sym_flag != 0);
    if (!(f >> tag >> p.total_oset) || tag != "TOTAL_OSET") return false;
    if (!(f >> tag >> cnt) || tag != "PERM") return false;
    p.perm.resize(cnt);
    for (size_t k = 0; k < cnt; ++k) f >> p.perm[k];
    if (!(f >> tag >> cnt) || tag != "A") return false;
    p.prefix_A.resize(cnt);
    for (size_t k = 0; k < cnt; ++k) f >> p.prefix_A[k].i >> p.prefix_A[k].j;
    if (!(f >> tag >> cnt) || tag != "D") return false;
    p.suffix_D.resize(cnt);
    for (size_t k = 0; k < cnt; ++k) f >> p.suffix_D[k].i >> p.suffix_D[k].j;
    if (!(f >> tag >> cnt) || tag != "U") return false;
    p.U.resize(cnt);
    for (size_t k = 0; k < cnt; ++k) f >> p.U[k];
    p.suffix_sym = is_symmetric_net(p.n, p.suffix_D);
    return true;
}

struct MapEntry {
    int var = 0;
    int step = 0;
    std::vector<Comp> comps;
};

static bool write_map(const std::string& path, const std::string& mode, int budget, int sym_layers,
                      const std::vector<int>& perm, const std::vector<MapEntry>& entries) {
    std::ofstream f(path);
    if (!f) return false;
    f << "MODE " << mode << " BUDGET " << budget << " SYM_LAYERS " << sym_layers << " ENTRIES " << entries.size() << "\n";
    f << "PERM " << perm.size();
    for (int x : perm) f << " " << x;
    f << "\n";
    for (const auto& e : entries) {
        f << e.var << " " << e.step << " " << e.comps.size();
        for (auto c : e.comps) f << " " << c.i << " " << c.j;
        f << "\n";
    }
    return true;
}

static bool read_map(const std::string& path, std::string& mode, int& budget, int& sym_layers,
                     std::vector<int>& perm, std::vector<MapEntry>& entries) {
    std::ifstream f(path);
    if (!f) return false;
    std::string t1, t2, t3, t4, tp;
    size_t nent = 0, np = 0;
    if (!(f >> t1 >> mode >> t2 >> budget >> t3 >> sym_layers >> t4 >> nent)) return false;
    if (!(f >> tp >> np) || tp != "PERM") return false;
    perm.resize(np);
    for (size_t k = 0; k < np; ++k) f >> perm[k];
    entries.resize(nent);
    for (size_t k = 0; k < nent; ++k) {
        size_t m = 0;
        if (!(f >> entries[k].var >> entries[k].step >> m)) return false;
        entries[k].comps.resize(m);
        for (size_t j = 0; j < m; ++j) {
            if (!(f >> entries[k].comps[j].i >> entries[k].comps[j].j)) return false;
        }
    }
    return true;
}

struct DomainInfo {
    std::vector<bool> wire_active;
    std::vector<VecStats> stats;
    bool possible_10_at_0(int i, int j, const std::vector<uint32_t>& S) const {
        for (uint32_t u : S) {
            if (((u >> i) & 1u) && !((u >> j) & 1u)) return true;
        }
        return false;
    }
    bool pair_reachable(int i, int j) const {
        if (!wire_active[i] || !wire_active[j]) return false;
        for (const auto& st : stats) {
            if (st.first_one <= i && j <= st.last_zero) return true;
        }
        return false;
    }
};

static DomainInfo compute_domain(int n, const std::vector<uint32_t>& S) {
    DomainInfo d;
    d.wire_active.assign(n, false);
    d.stats.reserve(S.size());
    for (uint32_t u : S) d.stats.push_back(analyze_vec(u, n));
    for (int w = 0; w < n; ++w) {
        uint32_t lo_mask = (w == 31) ? 0xFFFFFFFFu : ((1u << (w + 1)) - 1u);
        uint32_t hi_mask = n_mask(n) ^ ((1u << w) - 1u);
        for (uint32_t u : S) {
            if ((u & lo_mask) != 0 && (u & hi_mask) != hi_mask) {
                d.wire_active[w] = true;
                break;
            }
        }
    }
    return d;
}

static std::vector<Op> build_ops(int n, const DomainInfo& dom, bool sym, const std::vector<uint32_t>& S,
                                 bool only_step0, int max_span, bool keep_all_wires = false) {
    std::vector<Op> ops;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (max_span >= 0 && (j - i) > max_span) continue;
            if (!sym) {
                if (!keep_all_wires) {
                    if (!dom.wire_active[i] || !dom.wire_active[j]) continue;
                    if (!dom.pair_reachable(i, j)) continue;
                    if (only_step0 && !dom.possible_10_at_0(i, j, S)) continue;
                }
                ops.push_back({{{i, j}}, 1, (1u << i) | (1u << j)});
            } else {
                int mi = n - 1 - j;
                int mj = n - 1 - i;
                if (mi == i && mj == j) {
                    if (!keep_all_wires) {
                        if (!dom.pair_reachable(i, j)) continue;
                        if (only_step0 && !dom.possible_10_at_0(i, j, S)) continue;
                    }
                    ops.push_back({{{i, j}}, 1, (1u << i) | (1u << j)});
                } else {
                    if (mi == i || mi == j || mj == i || mj == j) continue;
                    if (mi < i || (mi == i && mj < j)) continue;
                    if (!keep_all_wires) {
                        // Lossless for asymmetric/halved subsets S: keep iff EITHER (i,j) or mirror is reachable.
                        if (!dom.pair_reachable(i, j) && !dom.pair_reachable(mi, mj)) continue;
                        if (only_step0 &&
                            !dom.possible_10_at_0(i, j, S) &&
                            !dom.possible_10_at_0(mi, mj, S)) continue;
                    }
                    ops.push_back({{{i, j}, {mi, mj}}, 2,
                                   (1u << i) | (1u << j) | (1u << mi) | (1u << mj)});
                }
            }
        }
    }
    return ops;
}

static void encode_fixed_suffix_and_check(CnfBuilder& cnf, int n, int wt,
                                          const std::vector<Comp>& suffix_D,
                                          std::vector<int>& cur) {
    for (auto c : suffix_D) {
        int va = cur[c.i], vb = cur[c.j];
        if (va == LIT_FALSE || vb == LIT_TRUE || va == vb) continue;
        if (va == LIT_TRUE) { cur[c.i] = vb; cur[c.j] = LIT_TRUE; continue; }
        if (vb == LIT_FALSE) { cur[c.i] = LIT_FALSE; cur[c.j] = va; continue; }
        int na = cnf.new_var();
        int nb = cnf.new_var();
        cnf.add_bin(-na, va);
        cnf.add_bin(-na, vb);
        cnf.add_tern(na, -va, -vb);
        cnf.add_bin(nb, -va);
        cnf.add_bin(nb, -vb);
        cnf.add_tern(-nb, va, vb);
        cur[c.i] = na;
        cur[c.j] = nb;
    }
    for (int w = 0; w < n; ++w) {
        int tgt = (w >= n - wt) ? LIT_TRUE : LIT_FALSE;
        if (tgt == LIT_TRUE) cnf.add_clause({cur[w]});
        else cnf.add_clause({-cur[w]});
    }
}

struct ParOpts {
    int d_rem = 0;
    int sym_layers = 0;
    int max_ce = -1;
    int min_ce = -1;
    std::vector<int> max_span_seq;
    bool use_last2 = true;
    bool last_maximal = false; // only safe when suffix_D.empty() && max_ce < 0
    bool use_pullup = true;    // disabled at d-1 if last_maximal
    bool use_one_updown = true;
    bool amo_pairwise = true;
    bool mand_adj = true;
    bool fix_l0_matching = false; // only for lb-depth
    bool fix_l0_c01 = false;      // lossless for lb-size-par: (0,1) in layer 0
};

static void encode_parallel_layers_r06(CnfBuilder& cnf, int n, const std::vector<uint32_t>& S,
                                       const DomainInfo& dom, const std::vector<Comp>& suffix_D,
                                       const ParOpts& opt,
                                       std::vector<MapEntry>& out_map, int& out_cand_ops) {
    int d_rem = opt.d_rem;
    bool has_D = !suffix_D.empty();
    if (d_rem <= 0) {
        out_cand_ops = 0;
        if (!S.empty()) {
            if (!has_D) cnf.add_clause({});
            else {
                for (uint32_t u : S) {
                    int wt = popcount_u32(u);
                    std::vector<int> cur(n);
                    for (int w = 0; w < n; ++w) cur[w] = ((u >> w) & 1u) ? LIT_TRUE : LIT_FALSE;
                    encode_fixed_suffix_and_check(cnf, n, wt, suffix_D, cur);
                }
            }
        }
        return;
    }

    bool do_last2 = opt.use_last2 && !has_D;
    bool last_layer_sym = (d_rem - 1 < opt.sym_layers);
    bool do_last_max = do_last2 && opt.last_maximal && (opt.max_ce < 0) && opt.max_span_seq.empty()
                    && !(last_layer_sym && (n % 2 != 0));

    std::vector<std::vector<Op>> ops_by_layer(d_rem);
    out_cand_ops = 0;
    for (int l = 0; l < d_rem; ++l) {
        bool lsym = (l < opt.sym_layers);
        int lspan = opt.max_span_seq.empty() ? -1 : opt.max_span_seq[l];
        if (do_last2) {
            if (l == d_rem - 1) lspan = (lspan < 0) ? 1 : std::min(lspan, 1);
            else if (l == d_rem - 2) lspan = (lspan < 0) ? 3 : std::min(lspan, 3);
        }
        bool is_last_max_layer = do_last_max && (l == d_rem - 1);
        bool only_s0 = (l == 0 && opt.min_ce <= 0 && !is_last_max_layer && !opt.fix_l0_matching && !opt.fix_l0_c01);
        bool keep_all = is_last_max_layer && (opt.max_span_seq.empty());
        // Actually in is_last_max_layer, only keep reachable or active adjacent edges unless we enforce maximal cleanly.
        (void)keep_all;
        ops_by_layer[l] = build_ops(n, dom, lsym, S, only_s0, lspan, is_last_max_layer);
        out_cand_ops = std::max(out_cand_ops, static_cast<int>(ops_by_layer[l].size()));
    }

    // Direct lookup g[l][i][j] (i < j), and used[l][w].
    std::vector<std::vector<std::vector<int>>> g(
        d_rem, std::vector<std::vector<int>>(n, std::vector<int>(n, LIT_FALSE)));
    std::vector<std::vector<int>> g_vars(d_rem);
    std::vector<std::vector<int>> used(d_rem, std::vector<int>(n, LIT_FALSE));

    for (int l = 0; l < d_rem; ++l) {
        bool lsym = (l < opt.sym_layers);
        const auto& ops = ops_by_layer[l];
        g_vars[l].resize(ops.size());
        std::vector<std::vector<int>> wire_ops(n);
        for (size_t idx = 0; idx < ops.size(); ++idx) {
            int gv = cnf.new_var();
            g_vars[l][idx] = gv;
            out_map.push_back({gv, l, ops[idx].comps});
            for (auto c : ops[idx].comps) {
                g[l][c.i][c.j] = gv;
                wire_ops[c.i].push_back(gv);
                wire_ops[c.j].push_back(gv);
            }
        }
        // AMO per wire (avoid duplicating mirror wires when lsym).
        for (int w = 0; w < n; ++w) {
            if (wire_ops[w].empty()) continue;
            if (lsym && n - 1 - w < w) {
                used[l][w] = used[l][n - 1 - w];
                continue;
            }
            cnf.encode_amo(wire_ops[w], opt.amo_pairwise);
            // Only allocate used[l][w] if actually needed (pull-up or last_max or Lemma 9).
            bool need_used = opt.use_pullup || (do_last_max && l >= d_rem - 2);
            if (need_used) {
                int uv = cnf.new_var();
                used[l][w] = uv;
                for (int gv : wire_ops[w]) cnf.add_bin(-gv, uv);
                std::vector<int> cl = wire_ops[w];
                cl.push_back(-uv);
                cnf.add_clause(cl);
            }
        }
    }

    // Optional lossless lb-size-par: fix (0,1) in layer 0, and if (0,1) is in l=0, fix second comp of l=0 if any.
    if (opt.fix_l0_c01 && g[0][0][1] != LIT_FALSE) {
        cnf.add_clause({g[0][0][1]});
    }
    if (opt.fix_l0_matching) {
        for (int i = 0; i + 1 < n; i += 2) {
            if (g[0][i][i + 1] != LIT_FALSE) cnf.add_clause({g[0][i][i + 1]});
        }
    }

    // Exact Codish et al. (2019) last-two-layer clauses (lossless when suffix_D is empty).
    if (do_last2 && d_rem >= 2) {
        int l1 = d_rem - 2, l2 = d_rem - 1;
        for (int i = 0; i + 3 < n; ++i) {
            int g3 = g[l1][i][i + 3];
            if (g3 == LIT_FALSE) continue;
            // (i, i+3) in L_{d-2} => (i, i+1) in L_{d-1} AND (i+2, i+3) in L_{d-1}.
            cnf.add_bin(-g3, g[l2][i][i + 1]);
            cnf.add_bin(-g3, g[l2][i + 2][i + 3]);
        }
        for (int i = 0; i + 2 < n; ++i) {
            int g2 = g[l1][i][i + 2];
            if (g2 == LIT_FALSE) continue;
            // (i, i+2) in L_{d-2} => (i, i+1) in L_{d-1} OR (i+1, i+2) in L_{d-1}.
            cnf.add_tern(-g2, g[l2][i][i + 1], g[l2][i + 1][i + 2]);
        }
    }
    if (do_last_max) {
        int l2 = d_rem - 1;
        for (int i = 0; i + 1 < n; ++i) {
            cnf.add_bin(used[l2][i], used[l2][i + 1]);
        }
        if (d_rem >= 2) {
            int l1 = d_rem - 2;
            for (int i = 0; i + 2 < n; ++i) {
                cnf.add_quad(-g[l2][i][i + 1], used[l2][i + 2], used[l1][i], used[l1][i + 1]);
                cnf.add_quad(-g[l2][i + 1][i + 2], used[l2][i], used[l1][i + 1], used[l1][i + 2]);
            }
        }
    }

    // Consecutive-layer idempotence & greedy pull-up (skip pull-up into d-2 when do_last_max!).
    for (int l = 0; l + 1 < d_rem; ++l) {
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (g[l][i][j] != LIT_FALSE && g[l + 1][i][j] != LIT_FALSE) {
                    cnf.add_bin(-g[l][i][j], -g[l + 1][i][j]);
                }
            }
        }
        if (opt.use_pullup && !(do_last_max && l + 1 == d_rem - 1)) {
            int prev_span = opt.max_span_seq.empty() ? n : opt.max_span_seq[l];
            if (do_last2 && l == d_rem - 2) prev_span = std::min(prev_span, 3);
            bool prev_sym = (l < opt.sym_layers);
            const auto& opsB = ops_by_layer[l + 1];
            for (size_t b = 0; b < opsB.size(); ++b) {
                // Only valid to pull op into layer l if its comparator(s) are allowed in layer l
                // (in particular if layer l is symmetric and l+1 is asymmetric, op's mirror must also fit!).
                int op_span = opsB[b].comps[0].j - opsB[b].comps[0].i;
                if (op_span > prev_span) continue;
                bool ok_sym = true;
                if (prev_sym && (l + 1 >= opt.sym_layers)) {
                    auto c = opsB[b].comps[0];
                    if (c.i != n - 1 - c.j) ok_sym = false; // non-self-sym single CE cannot pull into sym layer!
                }
                if (!ok_sym) continue;
                // Ensure the comparator itself exists in layer l (e.g., not banned at l=0 by only_s0).
                bool all_exist = true;
                for (auto c : opsB[b].comps) {
                    if (g[l][c.i][c.j] == LIT_FALSE) { all_exist = false; break; }
                }
                if (!all_exist) {
                    // Wait: if (i,j) is banned at l=0 because no 10 exists in U, then (i,j) CAN appear at l=1
                    // only if some wire of (i,j) was touched at l=0 anyway! So pull-up is STILL lossless when
                    // min_ce <= 0! (Only skip if prev_sym mismatch or prev_span violated or last_max.)
                    if (l > 0 || opt.min_ce > 0) continue;
                }
                std::vector<int> cl = {-g_vars[l + 1][b]};
                for (auto c : opsB[b].comps) {
                    if (used[l][c.i] != LIT_FALSE) cl.push_back(used[l][c.i]);
                    if (used[l][c.j] != LIT_FALSE) cl.push_back(used[l][c.j]);
                }
                cnf.add_clause(cl);
            }
        }
    }

    // Mandatory adjacent comparators (Knuth TAOCP 5.3.4 Ex. 37):
    // If 0^k 1 0 1^{n-k-2} is in S and suffix_D is empty, some layer must contain (k, k+1).
    if (opt.mand_adj && !has_D) {
        std::vector<bool> need_adj(n - 1, false);
        for (size_t v = 0; v < S.size(); ++v) {
            if (dom.stats[v].last_zero == dom.stats[v].first_one + 1) {
                need_adj[dom.stats[v].first_one] = true;
            }
        }
        for (int k = 0; k < n - 1; ++k) {
            if (!need_adj[k]) continue;
            std::vector<int> cl;
            for (int l = 0; l < d_rem; ++l) {
                if (g[l][k][k + 1] != LIT_FALSE) cl.push_back(g[l][k][k + 1]);
            }
            cnf.add_clause(cl);
        }
    }

    // Incremental one_down[l][i][b] and one_up[l][a][i] (one-sided implication, exact for positive occurrence).
    // one_down[l][i][b] => OR_{m=i+1..b} g[l][i][m]
    // one_up[l][a][i]   => OR_{m=a..i-1} g[l][m][i]
    std::vector<std::vector<std::vector<int>>> one_dn, one_up;
    std::vector<std::vector<std::vector<int>>> g_dn_list, g_up_list;
    if (opt.use_one_updown) {
        one_dn.assign(d_rem, std::vector<std::vector<int>>(n, std::vector<int>(n, LIT_FALSE)));
        one_up.assign(d_rem, std::vector<std::vector<int>>(n, std::vector<int>(n, LIT_FALSE)));
        // Only compute for (a, b) window endpoints actually used in S (saves vars when |S| is small).
        std::vector<bool> active_a(n, false), active_b(n, false);
        for (const auto& st : dom.stats) {
            if (st.first_one < st.last_zero) {
                active_a[st.first_one] = true;
                active_b[st.last_zero] = true;
            }
        }
        for (int l = 0; l < d_rem; ++l) {
            bool lsym = (l < opt.sym_layers);
            for (int i = 0; i < n; ++i) {
                int cur = LIT_FALSE;
                for (int b = i + 1; b < n; ++b) {
                    int gv = g[l][i][b];
                    if (gv != LIT_FALSE) {
                        if (cur == LIT_FALSE) cur = gv;
                        else {
                            int nv = cnf.new_var();
                            cnf.add_tern(-nv, cur, gv);
                            cur = nv;
                        }
                    }
                    one_dn[l][i][b] = cur;
                    if (lsym) one_up[l][n - 1 - b][n - 1 - i] = cur;
                }
            }
            if (!lsym) {
                for (int i = 0; i < n; ++i) {
                    int cur = LIT_FALSE;
                    for (int a = i - 1; a >= 0; --a) {
                        int gv = g[l][a][i];
                        if (gv != LIT_FALSE) {
                            if (cur == LIT_FALSE) cur = gv;
                            else {
                                int nv = cnf.new_var();
                                cnf.add_tern(-nv, cur, gv);
                                cur = nv;
                            }
                        }
                        one_up[l][a][i] = cur;
                    }
                }
            }
        }
    } else {
        g_dn_list.assign(d_rem, std::vector<std::vector<int>>(n));
        g_up_list.assign(d_rem, std::vector<std::vector<int>>(n));
        for (int l = 0; l < d_rem; ++l) {
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (g[l][i][j] != LIT_FALSE) {
                        g_dn_list[l][i].push_back(g[l][i][j]);
                        g_up_list[l][j].push_back(g[l][i][j]);
                    }
                }
            }
        }
    }

    // Per-vector window-clamped Bundala-Zavodny / Codish-2019 transition encoding.
    for (size_t v = 0; v < S.size(); ++v) {
        uint32_t u = S[v];
        int wt = dom.stats[v].wt;
        int f1 = dom.stats[v].first_one;
        int lz = dom.stats[v].last_zero;
        if (f1 >= lz) continue; // already sorted

        std::vector<int> cur(n), nxt(n);
        for (int w = 0; w < n; ++w) {
            cur[w] = ((u >> w) & 1u) ? LIT_TRUE : LIT_FALSE;
        }

        for (int l = 0; l < d_rem; ++l) {
            for (int w = 0; w < f1; ++w) nxt[w] = LIT_FALSE;
            for (int w = lz + 1; w < n; ++w) nxt[w] = LIT_TRUE;
            for (int w = f1; w <= lz; ++w) {
                if (l == d_rem - 1 && !has_D) {
                    nxt[w] = (w >= n - wt) ? LIT_TRUE : LIT_FALSE;
                } else {
                    // Check if any comparator connects w to another wire inside [f1, lz].
                    bool has_in = false;
                    if (opt.use_one_updown) {
                        has_in = (one_dn[l][w][lz] != LIT_FALSE) || (one_up[l][f1][w] != LIT_FALSE);
                    } else {
                        for (int j = f1; j < w; ++j) if (g[l][j][w] != LIT_FALSE) { has_in = true; break; }
                        if (!has_in) for (int j = w + 1; j <= lz; ++j) if (g[l][w][j] != LIT_FALSE) { has_in = true; break; }
                    }
                    nxt[w] = has_in ? cnf.new_var() : cur[w];
                }
            }

            // Change-cause clauses (strictly inside [f1, lz]).
            for (int w = f1; w <= lz; ++w) {
                if (nxt[w] == cur[w]) continue;
                if (opt.use_one_updown) {
                    cnf.add_tern(-cur[w], nxt[w], one_dn[l][w][lz]);
                    cnf.add_tern(cur[w], -nxt[w], one_up[l][f1][w]);
                } else {
                    std::vector<int> cl_dn = {-cur[w], nxt[w]};
                    for (int j = w + 1; j <= lz; ++j) if (g[l][w][j] != LIT_FALSE) cl_dn.push_back(g[l][w][j]);
                    cnf.add_clause(cl_dn);
                    std::vector<int> cl_up = {cur[w], -nxt[w]};
                    for (int j = f1; j < w; ++j) if (g[l][j][w] != LIT_FALSE) cl_up.push_back(g[l][j][w]);
                    cnf.add_clause(cl_up);
                }
            }

            // Comparator clauses strictly for f1 <= i < j <= lz.
            for (int i = f1; i <= lz; ++i) {
                int xi = cur[i], yi = nxt[i];
                for (int j = i + 1; j <= lz; ++j) {
                    int gv = g[l][i][j];
                    if (gv == LIT_FALSE) continue;
                    int xj = cur[j], yj = nxt[j];
                    cnf.add_tern(-gv, -yi, xi);
                    cnf.add_tern(-gv, -yi, xj);
                    cnf.add_quad(-gv, yi, -xi, -xj);
                    cnf.add_tern(-gv, yj, -xi);
                    cnf.add_tern(-gv, yj, -xj);
                    cnf.add_quad(-gv, -yj, xi, xj);
                }
            }
            cur.swap(nxt);
        }

        if (has_D) {
            encode_fixed_suffix_and_check(cnf, n, wt, suffix_D, cur);
        }
    }

    // Optional weighted CE cardinality bounds (max_ce >= 0 and/or min_ce > 0).
    if (opt.max_ce >= 0 || opt.min_ce > 0) {
        struct WireGroup { int u1 = LIT_FALSE; int u2 = LIT_FALSE; };
        std::vector<WireGroup> groups;
        for (int l = 0; l < d_rem; ++l) {
            const auto& ops = ops_by_layer[l];
            std::vector<std::vector<int>> w1(n), w2(n);
            for (size_t idx = 0; idx < ops.size(); ++idx) {
                int p = ops[idx].comps[0].i;
                if (ops[idx].cost == 2) w2[p].push_back(g_vars[l][idx]);
                else w1[p].push_back(g_vars[l][idx]);
            }
            for (int p = 0; p < n; ++p) {
                if (w1[p].empty() && w2[p].empty()) continue;
                WireGroup grp;
                if (w1[p].size() == 1) grp.u1 = w1[p][0];
                else if (w1[p].size() > 1) {
                    grp.u1 = cnf.new_var();
                    for (int gv : w1[p]) cnf.add_bin(-gv, grp.u1);
                    if (opt.min_ce > 0) {
                        std::vector<int> cl = w1[p]; cl.push_back(-grp.u1); cnf.add_clause(cl);
                    }
                }
                if (w2[p].size() == 1) grp.u2 = w2[p][0];
                else if (w2[p].size() > 1) {
                    grp.u2 = cnf.new_var();
                    for (int gv : w2[p]) cnf.add_bin(-gv, grp.u2);
                    if (opt.min_ce > 0) {
                        std::vector<int> cl = w2[p]; cl.push_back(-grp.u2); cnf.add_clause(cl);
                    }
                }
                if (grp.u1 != LIT_FALSE && grp.u2 != LIT_FALSE) cnf.add_bin(-grp.u1, -grp.u2);
                groups.push_back(grp);
            }
        }
        if (opt.max_ce >= 0) {
            int K = opt.max_ce;
            std::vector<int> cur_ge(K + 1, LIT_FALSE);
            cur_ge[0] = LIT_TRUE;
            int max_reach = 0;
            for (const auto& grp : groups) {
                int step_w = (grp.u2 != LIT_FALSE) ? 2 : 1;
                int nxt_reach = std::min(K, max_reach + step_w);
                std::vector<int> nxt_ge(K + 1, LIT_FALSE);
                nxt_ge[0] = LIT_TRUE;
                for (int c = 1; c <= nxt_reach; ++c) nxt_ge[c] = cnf.new_var();
                for (int c = 1; c + 1 <= nxt_reach; ++c) cnf.add_bin(-nxt_ge[c + 1], nxt_ge[c]);
                for (int c = 0; c <= max_reach; ++c) {
                    int cv = cur_ge[c];
                    if (cv == LIT_FALSE) continue;
                    if (c > 0) cnf.add_bin(-cv, nxt_ge[c]);
                    if (grp.u1 != LIT_FALSE) {
                        if (c + 1 <= K) cnf.add_tern(-cv, -grp.u1, nxt_ge[c + 1]);
                        else cnf.add_bin(-cv, -grp.u1);
                    }
                    if (grp.u2 != LIT_FALSE) {
                        if (c + 2 <= K) cnf.add_tern(-cv, -grp.u2, nxt_ge[c + 2]);
                        else cnf.add_bin(-cv, -grp.u2);
                    }
                }
                cur_ge.swap(nxt_ge);
                max_reach = nxt_reach;
            }
        }
        if (opt.min_ce > 0) {
            int M = opt.min_ce;
            std::vector<int> cur_le(M, LIT_TRUE);
            for (const auto& grp : groups) {
                std::vector<int> nxt_le(M);
                for (int c = 0; c < M; ++c) nxt_le[c] = cnf.new_var();
                for (int c = 0; c < M; ++c) {
                    std::vector<int> cl = {-cur_le[c], nxt_le[c]};
                    if (grp.u1 != LIT_FALSE) cl.push_back(grp.u1);
                    if (grp.u2 != LIT_FALSE) cl.push_back(grp.u2);
                    cnf.add_clause(cl);
                    if (grp.u1 != LIT_FALSE && c >= 1) cnf.add_tern(-grp.u1, -cur_le[c - 1], nxt_le[c]);
                    if (grp.u2 != LIT_FALSE && c >= 2) cnf.add_tern(-grp.u2, -cur_le[c - 2], nxt_le[c]);
                }
                cur_le.swap(nxt_le);
            }
            cnf.add_clause({-cur_le[M - 1]});
        }
    }
}

static bool parse_solver_model(const std::string& sol_path, int max_var, std::vector<bool>& model) {
    std::ifstream f(sol_path);
    if (!f) return false;
    model.assign(max_var + 1, false);
    std::string line;
    bool got_v = false;
    while (std::getline(f, line)) {
        if (line.empty()) continue;
        if (line == "SAT") {
            // MiniSat file format: line 2 has literals without 'v' prefix.
            if (std::getline(f, line)) {
                got_v = true;
                std::istringstream ss(line);
                int lit = 0;
                while (ss >> lit) {
                    if (lit == 0) break;
                    int v = std::abs(lit);
                    if (v <= max_var) model[v] = (lit > 0);
                }
            }
            break;
        }
        if (line.size() >= 2 && line[0] == 'v' && (line[1] == ' ' || line[1] == '\t')) {
            got_v = true;
            std::istringstream ss(line.substr(1));
            int lit = 0;
            while (ss >> lit) {
                if (lit == 0) break;
                int v = std::abs(lit);
                if (v <= max_var) model[v] = (lit > 0);
            }
        }
    }
    return got_v;
}

static bool read_idx_file(const std::string& path, std::vector<size_t>& idxs) {
    std::ifstream f(path);
    if (!f) return false;
    idxs.clear();
    size_t x;
    while (f >> x) idxs.push_back(x);
    return !idxs.empty();
}

static bool write_idx_file(const std::string& path, const std::vector<size_t>& idxs) {
    std::ofstream f(path);
    if (!f) return false;
    for (size_t x : idxs) f << x << "\n";
    return true;
}

// Remove any redundant comparators (those that never swap on exact output set) to compact witnesses.
static std::vector<Comp> prune_redundant(int n, const std::vector<Comp>& prefix, const std::vector<Comp>& suffix) {
    std::vector<uint32_t> oset;
    if (!compute_exact_prefix_oset(n, prefix, oset, 4000000)) return suffix;
    std::vector<Comp> kept;
    kept.reserve(suffix.size());
    for (auto c : suffix) {
        uint32_t mi = 1u << c.i, mj = 1u << c.j, m = mi | mj;
        bool fired = false;
        for (uint32_t& x : oset) {
            if ((x & mi) && !(x & mj)) { x ^= m; fired = true; }
        }
        if (fired) {
            kept.push_back(c);
            std::sort(oset.begin(), oset.end());
            oset.erase(std::unique(oset.begin(), oset.end()), oset.end());
        }
    }
    return kept;
}

static void print_usage() {
    std::cerr <<
        "Usage: sn_sat_tool_r06 <subcommand> [options]\n"
        "  verify-oset <net.json> ...\n"
        "  prep --mode <suffix-depth|suffix-depth-card|window-depth-card|lb-depth|lb-size-par> --out-uvec <f>\n"
        "       [--net <json> | --n <n>] [--drop-layers <d>] [--prefix-layers <L>]\n"
        "       [--win-start-layer <a0> --win-layers <dl>]\n"
        "       [--opt-window] [--opt-sym] [--seed <S>]\n"
        "  gen  --mode <...> --uvec <f> --budget <d_rem> --cnf <cnf> --map <map>\n"
        "       [--sym <0|1>] [--sym-layers <K>] [--sym-halve-u] [--no-sym-halve-u]\n"
        "       [--max-ce <K>] [--min-ce <M>] [--max-span-seq s0,...] [--subnet-channels <W>]\n"
        "       [--last-maximal] [--no-last2] [--no-pullup] [--no-one-updown] [--no-mand-adj]\n"
        "       [--amo <pairwise|sinz>] [--fix-l0-matching] [--fix-l0-c01]\n"
        "       [--idx-file <idx>] [--init-hard <H>] [--init-rand <R>] [--seed <S>]\n"
        "  check --uvec <f> --map <map> --sol <sol> [--out-net <json>] [--prune-redundant]\n"
        "       [--idx-file <idx>] [--add-batch <K>] [--seed <S>]\n";
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) { print_usage(); return 2; }
    std::string sub = argv[1];
    if (sub == "--help" || sub == "-h") { print_usage(); return 0; }

    auto get_arg = [&](const std::string& key, const std::string& def = "") -> std::string {
        for (int i = 2; i + 1 < argc; ++i) if (key == argv[i]) return argv[i + 1];
        return def;
    };
    auto has_arg = [&](const std::string& key) -> bool {
        for (int i = 2; i < argc; ++i) if (key == argv[i]) return true;
        return false;
    };

    if (sub == "verify-oset") {
        bool all_ok = true;
        for (int a = 2; a < argc; ++a) {
            int n = 0; std::vector<Comp> cs;
            if (!load_net_json(argv[a], n, cs)) {
                std::printf("FAIL load %s\n", argv[a]); all_ok = false; continue;
            }
            auto t0 = std::chrono::steady_clock::now();
            bool ok = verify_network_oset(n, cs);
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            std::printf("%s n=%d s=%zu d=%d %s (%.2f ms)\n",
                        argv[a], n, cs.size(), network_depth(n, cs), ok ? "PASS" : "FAIL", ms);
            if (!ok) all_ok = false;
        }
        return all_ok ? 0 : 1;
    }

    if (sub == "prep") {
        std::string mode = get_arg("--mode");
        std::string net_path = get_arg("--net");
        std::string out_uvec = get_arg("--out-uvec");
        bool do_opt_win = has_arg("--opt-window");
        bool opt_sym = has_arg("--opt-sym");
        uint32_t seed = static_cast<uint32_t>(std::strtoul(get_arg("--seed", "42").c_str(), nullptr, 10));
        if (mode.empty() || out_uvec.empty()) { print_usage(); return 2; }

        UvecProblem prob;
        prob.mode = mode;
        size_t orig_comps = 0;
        if (!net_path.empty()) {
            int n = 0; std::vector<Comp> cs;
            if (!load_net_json(net_path, n, cs)) { std::cerr << "Failed to load net\n"; return 1; }
            prob.n = n;
            orig_comps = cs.size();
            auto layers = group_layers(n, cs);
            int d = (int)layers.size();
            if (mode == "suffix-depth" || mode == "suffix-depth-card") {
                int pl = has_arg("--prefix-layers") ? std::atoi(get_arg("--prefix-layers").c_str())
                       : (has_arg("--drop-layers") ? d - std::atoi(get_arg("--drop-layers").c_str()) : -1);
                if (pl < 0 || pl > d) { std::cerr << "Invalid prefix layers\n"; return 2; }
                for (int l = 0; l < pl; ++l)
                    for (auto c : layers[l]) prob.prefix_A.push_back(c);
            } else if (mode == "window-depth-card") {
                int a0 = std::atoi(get_arg("--win-start-layer", "-1").c_str());
                int dl = std::atoi(get_arg("--win-layers", "-1").c_str());
                if (a0 < 0 || dl <= 0 || a0 + dl > d) { std::cerr << "Invalid window bounds\n"; return 2; }
                for (int l = 0; l < a0; ++l)
                    for (auto c : layers[l]) prob.prefix_A.push_back(c);
                for (int l = a0 + dl; l < d; ++l)
                    for (auto c : layers[l]) prob.suffix_D.push_back(c);
            } else {
                std::cerr << "Unknown mode with --net: " << mode << "\n"; return 2;
            }
        } else {
            int n = std::atoi(get_arg("--n", "0").c_str());
            if (n < 2 || n > 20) { std::cerr << "Invalid --n\n"; return 2; }
            prob.n = n;
        }

        auto t0 = std::chrono::steady_clock::now();
        std::vector<uint32_t> oset;
        if (!compute_exact_prefix_oset(prob.n, prob.prefix_A, oset)) {
            std::cerr << "compute_exact_prefix_oset exceeded limit\n"; return 1;
        }
        int64_t win_before = 0, win_after = 0;
        for (uint32_t u : oset) if (!is_sorted_u32(u, prob.n)) {
            auto st = analyze_vec(u, prob.n); win_before += (st.last_zero - st.first_one + 1);
        }
        win_after = win_before;

        prob.perm.resize(prob.n);
        std::iota(prob.perm.begin(), prob.perm.end(), 0);
        if (do_opt_win && prob.suffix_D.empty() && !prob.prefix_A.empty()) {
            // Check mirror-symmetry of oset directly so opt_sym works on any symmetric output set.
            bool o_sym = (prob.n % 2 == 0);
            if (o_sym && opt_sym) {
                std::unordered_set<uint32_t> oh(oset.begin(), oset.end());
                for (uint32_t u : oset) {
                    if (oh.find(mirror_vec_u32(u, prob.n)) == oh.end()) { o_sym = false; break; }
                }
            }
            bool use_sym = opt_sym && o_sym;
            auto perm = optimize_window_perm(prob.n, oset, use_sym, seed);
            std::vector<uint32_t> oset_new(oset.size());
            for (size_t k = 0; k < oset.size(); ++k) oset_new[k] = permute_vec_u32(oset[k], prob.n, perm);
            std::sort(oset_new.begin(), oset_new.end());
            int64_t wa = 0;
            for (uint32_t u : oset_new) if (!is_sorted_u32(u, prob.n)) {
                auto st = analyze_vec(u, prob.n); wa += (st.last_zero - st.first_one + 1);
            }
            if (wa < win_before) {
                prob.perm.swap(perm);
                oset.swap(oset_new);
                win_after = wa;
            }
        }

        prob.prefix_sym = is_symmetric_net(prob.n, prob.prefix_A);
        prob.suffix_sym = is_symmetric_net(prob.n, prob.suffix_D);
        prob.total_oset = oset.size();
        // Verify U symmetry if prefix_sym is false (e.g. after standardization, output set might still be mirror-sym!).
        bool u_sym = (prob.n % 2 == 0);
        if (u_sym) {
            std::unordered_set<uint32_t> oset_h(oset.begin(), oset.end());
            for (uint32_t u : oset) {
                if (oset_h.find(mirror_vec_u32(u, prob.n)) == oset_h.end()) { u_sym = false; break; }
            }
        }

        std::vector<std::pair<int64_t, uint32_t>> scored;
        for (uint32_t u : oset) {
            if (!is_sorted_u32(u, prob.n)) scored.push_back({analyze_vec(u, prob.n).score, u});
        }
        std::sort(scored.begin(), scored.end(), [](const auto& a, const auto& b) {
            return a.first != b.first ? a.first > b.first : a.second < b.second;
        });
        prob.U.reserve(scored.size());
        for (const auto& kv : scored) prob.U.push_back(kv.second);

        if (!write_uvec(out_uvec, prob)) { std::cerr << "Failed to write uvec\n"; return 1; }
        double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        size_t dropped = (orig_comps >= prob.prefix_A.size() + prob.suffix_D.size())
                       ? (orig_comps - prob.prefix_A.size() - prob.suffix_D.size()) : 0;
        std::printf("{\"n\": %d, \"mode\": \"%s\", \"orig_comps\": %zu, \"prefix_comps\": %zu, "
                    "\"dropped_comps\": %zu, \"suffix_d_comps\": %zu, \"prefix_sym\": %s, "
                    "\"oset_sym\": %s, \"suffix_sym\": %s, \"total_oset\": %zu, \"unsorted_count\": %zu, "
                    "\"win_before\": %lld, \"win_after\": %lld, \"prep_ms\": %.2f}\n",
                    prob.n, mode.c_str(), orig_comps, prob.prefix_A.size(), dropped, prob.suffix_D.size(),
                    prob.prefix_sym ? "true" : "false", u_sym ? "true" : "false",
                    prob.suffix_sym ? "true" : "false", prob.total_oset, prob.U.size(),
                    (long long)win_before, (long long)win_after, ms);
        return 0;
    }

    if (sub == "gen") {
        std::string mode = get_arg("--mode");
        std::string uvec_path = get_arg("--uvec");
        int budget = std::atoi(get_arg("--budget", "-1").c_str());
        int sym = std::atoi(get_arg("--sym", "0").c_str());
        int sym_layers = has_arg("--sym-layers") ? std::atoi(get_arg("--sym-layers").c_str())
                       : (sym ? budget : 0);
        bool halve_u = !has_arg("--no-sym-halve-u");
        int max_ce = std::atoi(get_arg("--max-ce", "-1").c_str());
        int min_ce = std::atoi(get_arg("--min-ce", "-1").c_str());
        int subnet_w = std::atoi(get_arg("--subnet-channels", "-1").c_str());
        std::string max_span_str = get_arg("--max-span-seq");
        std::string amo_str = get_arg("--amo", "pairwise");
        std::string cnf_path = get_arg("--cnf");
        std::string map_path = get_arg("--map");
        std::string idx_path = get_arg("--idx-file");
        int init_hard = std::atoi(get_arg("--init-hard", "0").c_str());
        int init_rand = std::atoi(get_arg("--init-rand", "0").c_str());
        uint32_t seed = static_cast<uint32_t>(std::strtoul(get_arg("--seed", "42").c_str(), nullptr, 10));

        if (mode.empty() || uvec_path.empty() || budget < 0 || cnf_path.empty() || map_path.empty()) {
            print_usage(); return 2;
        }
        sym_layers = std::max(0, std::min(budget, sym_layers));

        std::vector<int> max_span_seq;
        if (!max_span_str.empty()) {
            if (!parse_int_csv(max_span_str, max_span_seq) || (int)max_span_seq.size() != budget) {
                std::cerr << "Invalid --max-span-seq\n"; return 2;
            }
        }

        UvecProblem prob;
        if (!read_uvec(uvec_path, prob)) { std::cerr << "Failed to read uvec\n"; return 1; }
        if (sym_layers > 0 && (prob.n % 2 != 0)) {
            std::cerr << "Warning: sym_layers > 0 on odd n; using center-preserving disjoint mirror pairs\n";
        }

        std::vector<size_t> active_idxs;
        if (!idx_path.empty() && read_idx_file(idx_path, active_idxs)) {
            // reuse
        } else {
            size_t total = prob.U.size();
            if (subnet_w >= 0) {
                for (size_t i = 0; i < total; ++i) {
                    auto st = analyze_vec(prob.U[i], prob.n);
                    if (st.last_zero - st.first_one + 1 <= subnet_w) active_idxs.push_back(i);
                }
            } else if ((init_hard <= 0 && init_rand <= 0) || (size_t)(init_hard + init_rand) >= total) {
                active_idxs.resize(total);
                std::iota(active_idxs.begin(), active_idxs.end(), 0);
            } else {
                std::vector<bool> picked(total, false);
                for (int i = 0; i < init_hard && (size_t)i < total; ++i) {
                    picked[i] = true; active_idxs.push_back(i);
                }
                std::vector<size_t> rest;
                for (size_t i = 0; i < total; ++i) if (!picked[i]) rest.push_back(i);
                std::mt19937 rng(seed);
                std::shuffle(rest.begin(), rest.end(), rng);
                for (int i = 0; i < init_rand && (size_t)i < rest.size(); ++i) {
                    active_idxs.push_back(rest[i]);
                }
            }
            if (!idx_path.empty()) write_idx_file(idx_path, active_idxs);
        }

        std::vector<uint32_t> S;
        S.reserve(active_idxs.size());
        for (size_t idx : active_idxs) if (idx < prob.U.size()) S.push_back(prob.U[idx]);

        // Lossless mirror-complement halving when ALL remaining layers & suffix_D are symmetric!
        // Since any symmetric S' sorts u iff S' sorts mirror(u), keeping only canonical min(u, mirror(u))
        // strictly cuts redundant transition constraints in half with zero soundness loss!
        bool did_halve = false;
        size_t s_before_halve = S.size();
        if (halve_u && sym_layers == budget && prob.suffix_sym && !S.empty()) {
            std::unordered_set<uint32_t> canon;
            canon.reserve(S.size());
            std::vector<uint32_t> S_new;
            S_new.reserve(S.size());
            for (uint32_t u : S) {
                uint32_t mu = mirror_vec_u32(u, prob.n);
                uint32_t c = (u <= mu) ? u : mu;
                if (canon.insert(c).second) S_new.push_back(c);
            }
            S.swap(S_new);
            did_halve = true;
        }

        std::vector<int> id_perm(prob.n);
        std::iota(id_perm.begin(), id_perm.end(), 0);
        if (S.empty()) {
            CnfBuilder triv;
            int v = triv.new_var();
            triv.add_clause({v});
            triv.write_dimacs(cnf_path, {"trivially sorted"});
            write_map(map_path, mode, budget, sym_layers, id_perm, {});
            std::printf("{\"vars\": 1, \"clauses\": 1, \"active_vecs\": 0, \"halved_vecs\": 0, \"total_u\": %zu, \"cand_ops\": 0, \"gen_ms\": 0.0}\n", prob.U.size());
            return 0;
        }

        auto t0 = std::chrono::steady_clock::now();
        DomainInfo dom = compute_domain(prob.n, S);
        CnfBuilder cnf;
        std::vector<MapEntry> map_entries;
        int cand_ops = 0;

        ParOpts opt;
        opt.d_rem = budget;
        opt.sym_layers = sym_layers;
        opt.max_ce = max_ce;
        opt.min_ce = min_ce;
        opt.max_span_seq = max_span_seq;
        opt.use_last2 = !has_arg("--no-last2");
        opt.last_maximal = has_arg("--last-maximal");
        opt.use_pullup = !has_arg("--no-pullup");
        opt.use_one_updown = !has_arg("--no-one-updown");
        opt.amo_pairwise = (amo_str != "sinz");
        opt.mand_adj = !has_arg("--no-mand-adj");
        opt.fix_l0_matching = has_arg("--fix-l0-matching");
        opt.fix_l0_c01 = has_arg("--fix-l0-c01");

        encode_parallel_layers_r06(cnf, prob.n, S, dom, prob.suffix_D, opt, map_entries, cand_ops);

        std::vector<std::string> comments = {
            "sn_sat_tool_r06 mode=" + mode + " n=" + std::to_string(prob.n) +
            " d_rem=" + std::to_string(budget) + " sym_layers=" + std::to_string(sym_layers) +
            " max_ce=" + std::to_string(max_ce) + " last2=" + (opt.use_last2 ? "1" : "0") +
            " last_max=" + (opt.last_maximal ? "1" : "0") + " one_ud=" + (opt.use_one_updown ? "1" : "0") +
            " amo=" + (opt.amo_pairwise ? "pairwise" : "sinz") +
            " mand_adj=" + (opt.mand_adj ? "1" : "0") +
            " halved_u=" + (did_halve ? "1" : "0") +
            " vecs=" + std::to_string(S.size()) + "/" + std::to_string(s_before_halve) + "/" + std::to_string(prob.U.size())
        };
        if (!cnf.write_dimacs(cnf_path, comments)) { std::cerr << "Failed write CNF\n"; return 1; }
        if (!write_map(map_path, mode, budget, sym_layers, id_perm, map_entries)) { std::cerr << "Failed write map\n"; return 1; }
        double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        std::printf("{\"vars\": %d, \"clauses\": %zu, \"active_vecs\": %zu, \"encoded_vecs\": %zu, "
                    "\"halved\": %s, \"total_u\": %zu, \"cand_ops\": %d, \"gen_ms\": %.2f}\n",
                    cnf.num_vars(), cnf.num_clauses(), s_before_halve, S.size(),
                    did_halve ? "true" : "false", prob.U.size(), cand_ops, ms);
        return 0;
    }

    if (sub == "check") {
        std::string uvec_path = get_arg("--uvec");
        std::string map_path = get_arg("--map");
        std::string sol_path = get_arg("--sol");
        std::string idx_path = get_arg("--idx-file");
        std::string out_net = get_arg("--out-net");
        bool do_prune = has_arg("--prune-redundant");
        int add_batch = std::atoi(get_arg("--add-batch", "32").c_str());
        uint32_t seed = static_cast<uint32_t>(std::strtoul(get_arg("--seed", "42").c_str(), nullptr, 10));
        if (uvec_path.empty() || map_path.empty() || sol_path.empty()) { print_usage(); return 2; }

        UvecProblem prob;
        if (!read_uvec(uvec_path, prob)) { std::cerr << "Failed read uvec\n"; return 1; }
        std::string mode; int budget = 0, sym_layers = 0;
        std::vector<int> perm; std::vector<MapEntry> entries;
        if (!read_map(map_path, mode, budget, sym_layers, perm, entries)) { std::cerr << "Failed read map\n"; return 1; }
        int max_var = 0;
        for (const auto& e : entries) max_var = std::max(max_var, e.var);
        std::vector<bool> model;
        if (!parse_solver_model(sol_path, max_var, model)) { std::cerr << "Failed parse model\n"; return 2; }

        std::vector<MapEntry> chosen;
        for (const auto& e : entries) if (model[e.var]) chosen.push_back(e);
        std::sort(chosen.begin(), chosen.end(), [](const MapEntry& a, const MapEntry& b) {
            return a.step != b.step ? a.step < b.step : a.comps[0] < b.comps[0];
        });
        std::vector<Comp> cand_comps;
        for (const auto& e : chosen) for (auto c : e.comps) cand_comps.push_back(c);

        std::vector<size_t> cex_idxs;
        for (size_t idx = 0; idx < prob.U.size(); ++idx) {
            uint32_t x = prob.U[idx];
            for (auto c : cand_comps) x = apply_comp_u32(x, c.i, c.j);
            for (auto c : prob.suffix_D) x = apply_comp_u32(x, c.i, c.j);
            if (!is_sorted_u32(x, prob.n)) cex_idxs.push_back(idx);
        }

        if (cex_idxs.empty()) {
            bool is_id_perm = true;
            if ((int)prob.perm.size() == prob.n) {
                for (int w = 0; w < prob.n; ++w) if (prob.perm[w] != w) { is_id_perm = false; break; }
            }
            std::vector<Comp> full;
            if (is_id_perm) {
                if (do_prune && prob.suffix_D.empty()) {
                    cand_comps = prune_redundant(prob.n, prob.prefix_A, cand_comps);
                }
                full = prob.prefix_A;
                full.insert(full.end(), cand_comps.begin(), cand_comps.end());
                full.insert(full.end(), prob.suffix_D.begin(), prob.suffix_D.end());
            } else {
                // Permute prefix_A wires by prob.perm (general network), append standard suffix, then Knuth-standardize!
                std::vector<Comp> gen_full;
                gen_full.reserve(prob.prefix_A.size() + cand_comps.size());
                for (auto c : prob.prefix_A) gen_full.push_back({prob.perm[c.i], prob.perm[c.j]});
                gen_full.insert(gen_full.end(), cand_comps.begin(), cand_comps.end());
                full = standardize_ltr(gen_full);
                if (do_prune && prob.suffix_D.empty()) {
                    // Prune redundant comparators in the suffix portion using prefix oset.
                    std::vector<Comp> sp(full.begin(), full.begin() + prob.prefix_A.size());
                    std::vector<Comp> ss(full.begin() + prob.prefix_A.size(), full.end());
                    ss = prune_redundant(prob.n, sp, ss);
                    full = std::move(sp);
                    full.insert(full.end(), ss.begin(), ss.end());
                }
            }
            bool exact_ok = verify_network_oset(prob.n, full);
            int d = network_depth(prob.n, full);
            if (!exact_ok) {
                std::printf("{\"status\": \"VERIFY_FAIL\", \"size\": %zu, \"depth\": %d}\n", full.size(), d);
                return 2;
            }
            if (!out_net.empty()) save_net_json(out_net, prob.n, full, "sn_sat_tool_r06:" + prob.mode);
            std::printf("{\"status\": \"VERIFIED_ALL_SORTED\", \"n\": %d, \"size\": %zu, \"depth\": %d, \"cand_size\": %zu, \"cex_count\": 0}\n",
                        prob.n, full.size(), d, cand_comps.size());
            return 0;
        }

        size_t added = 0, active_total = cex_idxs.size();
        if (!idx_path.empty()) {
            std::vector<size_t> active;
            read_idx_file(idx_path, active);
            std::vector<bool> in_active(prob.U.size(), false);
            for (size_t idx : active) if (idx < prob.U.size()) in_active[idx] = true;
            std::vector<size_t> fresh;
            for (size_t idx : cex_idxs) if (!in_active[idx]) fresh.push_back(idx);
            int half = std::max(1, add_batch / 2);
            for (size_t k = 0; k < fresh.size() && (int)added < half; ++k) {
                active.push_back(fresh[k]); in_active[fresh[k]] = true; added++;
            }
            std::vector<size_t> tail;
            for (size_t idx : fresh) if (!in_active[idx]) tail.push_back(idx);
            std::mt19937 rng(seed + (uint32_t)active.size());
            std::shuffle(tail.begin(), tail.end(), rng);
            for (size_t k = 0; k < tail.size() && (int)added < add_batch; ++k) {
                active.push_back(tail[k]); added++;
            }
            write_idx_file(idx_path, active);
            active_total = active.size();
        }
        std::printf("{\"status\": \"CEX_FOUND\", \"cex_count\": %zu, \"added\": %zu, \"active_total\": %zu}\n",
                    cex_idxs.size(), added, active_total);
        return 1;
    }

    print_usage();
    return 2;
}
