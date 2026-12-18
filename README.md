# Pure-Kernel Lean 4.36.0 Certification Library & SAT/DRAT Tooling for Sorting Networks

**Author:** Zining Li (`kingsgold`, Independent Researcher)  
**Repository:** <https://github.com/kingsgold/sorting-networks-lean4-sat>

A standalone, zero-Mathlib **Lean `v4.36.0`** formal certification library (`953` total / `728` public theorems, `0 sorry`, `0 native_decide`, `12/12` `leanchecker -v`, `621/621` audited theorems strictly on `{propext, Classical.choice, Quot.sound}`) paired with a high-speed C++20 SAT/DRAT encoder and exact output-set verifier (`sat/sn_sat_tool_r06.cpp`) and five cold-verified $n=28, d=13$ sorting-network witnesses (`witnesses/`).

> **Honest Scope & Negative Records Statement:**  
> Across 8 audited campaign rounds (`r01`–`r08`), **0 new strict $S(n)$/$D(n)$ world records** and **0 new Pareto $(S, D)$ records** beating 2026-12 literature (`daniel-munro/leaps-in-bounds` commit `0663039f52`, Bert Dobbelaere's `SorterHunter` table, and Tomar 2026 v7) were found. All claims in this release concern **formal Lean 4 certification**, **SAT/DRAT solver engineering & closures**, and **record-tying $n=28, d=13$ witnesses**.

---

## Highlights

### 1. Zero-Mathlib Lean `v4.36.0` Library (`lean/SortNet/`)
- **Exact Definition Parity:** Directly matches `LeapsInBounds.SortingNetwork` (`IsNetwork`, `Sorts`, `depth`, `SizeLowerBound`, `SizeUpperBound`, `DepthLowerBound`, `DepthUpperBound`).
- **Pure-Kernel Upper Bounds for $n = 1..20$:** `grand_upper_bounds_1_to_20` certifies all current literature size and depth upper bounds for $n = 1..20$ (including $(18,77,11)$, $(19,85,11)$, $(20,91,11)$ via disjoint-component Cartesian output-set factorization `sorts_disjoint_append_iff` and `decide +kernel`, with zero `native_decide`).
- **Classical & Unconditional Lower Bounds:** Formalizes Knuth's 0-1 principle, leading-layer $3^p 2^{n-2p}$ reduction, Knuth's standardization theorem, `pruneMinMax` simultaneous trace deletion, Van Voorhis/Knuth 1-value inequality, exact $S(1..6)$ and $D(1..6)$, `decide`-free dependency-cone doubling $D(n) \ge \lceil \log_2 n \rceil$, unconditional lower bounds through $n = 32, 33$ ($S(32) \ge 130, S(33) \ge 136, D(33) \ge 9$), and conditional lifting from $S(12)\ge 39$, $S(16)\ge 60$, and $S(20)\ge 81$ through $n = 32$.
- **SAT & Search Soundness (`CodishSoundness`, `InterleavedSym`, `R08ExactDepth`):** Proves correctness of Codish–Cruz-Filipe–Schneider-Kamp (2019) / Wang (2025) `oneDown`/`oneUp` extension chains, active-window `[f1, lz]` clamping, exact-$U$ Knuth Ex. 37 mandatory adjacent comparators, last-layer maximality, channel-permutation + Knuth standardization, `interleavedSym` parity-decoupled stacking, exact prefix-wire-step depth (`total_depth_toks`), and soft-depth-tunneling Pareto energy.

### 2. High-Speed SAT/DRAT Tooling (`sat/sn_sat_tool_r06.cpp`)
- Implements Codish (2019) + Wang (2025) SAT optimizations, controllable partial symmetry breaking (`--sym-layers`), and channel-permutation window minimization (`--opt-window --opt-sym`).
- **~3× Benchmark Speedup:** Recovers $n=28, s=165, d=13$ unbanded from `Wang28 L6` (`rem=7`) in **11.06–11.80 s** (and `Wang28 L7` `rem=6` in **2.25 s**) on 1 CPU core with Kissat.
- **42 DRAT-Verified UNSAT Proofs:** Produced via `CaDiCaL` + `drat_check` across `r01`–`r08` (see `certificates/campaign_summary_r01_r08.json`), including classical $S(4..6)$, $D(4..8)$, and **all 3/3 previously open Round-2 `B1` cardinality-depth closures** on $n=28, 30$ totaling ~1.78M added clauses/RUP steps.

### 3. Cold-Verified $n=28, d=13$ Witnesses (`witnesses/`)
- **4 pairwise non-isomorphic $(n=28, s=159, d=13)$ networks** (`n28_dl6_sd{5,7,8,17}_s159_d13.json`), distinguished by their exact layer-by-layer output-set cardinalities $|O(L_1 \cdots L_k)|$ at layers $9$–$11$: `(263, 118, 67)`, `(259, 118, 69)`, `(259, 114, 63)`, and `(246, 120, 63)`.
- **1 distinct-$L_6$ rediscovery (`BENCH_f5_b_dp_bench_d28_from_L5_L6_rem7_u0899_010_n28_s165_d13.json`)**: independent end-to-end $L_5 \to L_6 \to L_{12}$ SAT recovery of a valid $(n=28, s=165, d=13)$ network diverging from `Wang28` at $L_6$ (`|O(L_7)| = 704` vs. `692`).

---

## Cold Verification

```bash
# 1. Pure-Python exact output-set + C++20 SAT tool + Lean metadata + campaign summary check
OMP_NUM_THREADS=1 python3 -B verify_all.py

# 2. Single-core Lean 4.36.0 build + 12/12 leanchecker -v + 621/621 axiom audit
bash lean/verify_lean.sh
```
