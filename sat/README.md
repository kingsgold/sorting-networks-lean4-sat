# `sn_sat_tool_r06` — Sorting Network SAT Encoder, Decoder & Exact Output-Set Verifier

`sn_sat_tool_r06.cpp` is a standalone C++17/C++20 SAT encoder, model decoder, and exact component-product output-set verifier for sorting networks. It implements lossless optimizations from Codish et al. (2019, *J. Comput. Syst. Sci.* 104:184–201) and Wang (2025, arXiv:2511.04107) together with controllable partial symmetry breaking, channel-permutation window minimization, and exact cardinality / span-banded sequential counters.

## Compilation

```bash
g++ -O2 -std=c++20 -Wall -Wextra sat/sn_sat_tool_r06.cpp -o sn_sat_tool_r06
```

## Subcommands

1. **`verify-oset <net.json> ...`**  
   Exact output-set verification via incremental component-product evaluation (`compute_exact_prefix_oset`, supporting up to $n \le 32$). Example:
   ```bash
   ./sn_sat_tool_r06 verify-oset witnesses/*.json
   ```

2. **`prep`** (`suffix-depth`, `suffix-depth-card`, `window-depth-card`, `lb-depth`, `lb-size-par`)  
   Computes the exact prefix output set $O(P)$ (and unsorted residual $U(P)$), optionally optimizing wire permutation (`--opt-window`, `--opt-sym`) and writing a compact `.uvec` problem file.

3. **`gen`**  
   Generates DIMACS CNF using:
   - Exact last-two-layer constraints (`--last-maximal` with pull-up guard),
   - Incremental mirror-shared `one_up`/`one_down` auxiliary chains,
   - Active-window `[first_one, last_zero]` clamping per vector,
   - Pairwise or Sinz AMO (`--amo pairwise|sinz`),
   - Lossless mirror-complement $U$-halving (`--sym-halve-u`),
   - Mandatory adjacent comparator clauses (`--mand-adj`, Knuth TAOCP 5.3.4 Ex. 37),
   - Partial symmetry breaking (`--sym-layers K`) and exact cardinality / span bounds (`--max-ce`, `--max-span-seq`).

4. **`check`**  
   Decodes a SAT model (`--sol`), verifies full $U(P)$ coverage (or emits CEGAR counterexamples via `--idx-file`), applies left-to-right Knuth standardization (`standardize_ltr`) + redundant-comparator pruning (`--prune-redundant`), and certifies the final network with `verify_network_oset`.

## Benchmark Recovery (`Wang28`, $n=28, d=13$)

Using Kissat on 1 CPU core (`OMP_NUM_THREADS=1`), `sn_sat_tool_r06` recovers a valid $(n=28, s=165, d=13)$ sorting network unbanded from:
- `Wang28 L7` (`rem=6`, `|U|=663`): **2.25 s** (vs. `TIMEOUT` unbanded in earlier rounds),
- `Wang28 L6` (`rem=7`, `|U|=899`): **11.06–11.80 s** (~3× faster than Wang 2025's MiniSat benchmark),
- Plus an independent distinct-`L6` rediscovery `witnesses/BENCH_f5_b_dp_bench_d28_from_L5_L6_rem7_u0899_010_n28_s165_d13.json` in **12.35 s**.

## DRAT Integration (`CaDiCaL` + `drat_check`)

Any `UNSAT` CNF emitted by `sn_sat_tool_r06 gen` can be passed to `cadical <problem.cnf> <proof.drat>` and independently checked with a standard DRAT verifier (`drat-trim` / `drat_check`). Across Rounds `r01`–`r08`, this workflow produced **42 `drat_check`-verified UNSAT proofs** (including classical $S(4..6)$, $D(4..8)$, and all 3 previously open Round-2 `B1` cardinality-depth closures on $n=28, 30$ totaling ~1.78M RUP steps).
