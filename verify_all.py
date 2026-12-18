#!/usr/bin/env python3
"""Zero-dependency pure-Python cold verifier for sorting-networks-lean4-sat (v1.0.0)."""

from __future__ import annotations

import argparse
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
WITNESSES_DIR = ROOT / "witnesses"
CERTS_DIR = ROOT / "certificates"
LEAN_DIR = ROOT / "lean"
SAT_CPP = ROOT / "sat" / "sn_sat_tool_r06.cpp"

SORTING_BATCH_BITS = 1 << 16


def network_depth(n: int, comparators: list[tuple[int, int]]) -> int:
    step = [0] * n
    for i, j in comparators:
        s = max(step[i], step[j]) + 1
        step[i] = step[j] = s
    return max(step, default=0)


def group_layers(n: int, comparators: list[tuple[int, int]]) -> list[list[tuple[int, int]]]:
    step = [0] * n
    layers: list[list[tuple[int, int]]] = []
    for i, j in comparators:
        s = max(step[i], step[j]) + 1
        step[i] = step[j] = s
        while len(layers) < s:
            layers.append([])
        layers[s - 1].append((i, j))
    return layers


def verify_bitsliced_small(n: int, comparators: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Exact bit-sliced 0-1 principle check with 3^p 2^(n-2p) leading-layer reduction."""
    for idx, (i, j) in enumerate(comparators):
        if not (0 <= i < j < n):
            raise ValueError(f"Comparator[{idx}]={(i, j)} invalid/unoriented for n={n}")

    used: set[int] = set()
    first: list[tuple[int, int]] = []
    rest: list[tuple[int, int]] = []
    for i, j in comparators:
        if i not in used and j not in used:
            first.append((i, j))
        else:
            rest.append((i, j))
        used.add(i)
        used.add(j)

    paired = {w for c in first for w in c}
    digits: list[tuple[int, list[tuple[int, list[int]]]]] = [
        (3, [(i, [0, 0, 1]), (j, [0, 1, 1])]) for i, j in first
    ] + [(2, [(k, [0, 1])]) for k in range(n) if k not in paired]

    inner_size = 1
    split = len(digits)
    while split > 0 and inner_size * digits[split - 1][0] <= SORTING_BATCH_BITS:
        split -= 1
        inner_size *= digits[split][0]

    inner_wires = [0] * n
    stride = 1
    for _, wire_vals in digits[split:]:
        base = len(wire_vals[0][1])
        block_ones = [0] * base
        for b in range(inner_size):
            d = (b // stride) % base
            block_ones[d] |= 1 << b
        for w, vals in wire_vals:
            mask = 0
            for d, val in enumerate(vals):
                if val:
                    mask |= block_ones[d]
            inner_wires[w] |= mask
        stride *= base

    all_ones = (1 << inner_size) - 1
    outer_radices = [r for r, _ in digits[:split]]
    checked_cases = inner_size
    for r in outer_radices:
        checked_cases *= r

    for outer_combo in itertools.product(*(range(r) for r in outer_radices)):
        wires = list(inner_wires)
        for d_idx, choice in enumerate(outer_combo):
            for w, vals in digits[d_idx][1]:
                wires[w] = all_ones if vals[choice] else 0
        for i, j in rest:
            wi = wires[i]
            wj = wires[j]
            wires[i] = wi & wj
            wires[j] = wi | wj
        bad = 0
        for k in range(n - 1):
            bad |= wires[k] & (~wires[k + 1] & all_ones)
        if bad:
            lsb = (bad & -bad).bit_length() - 1
            out_bits = "".join("1" if (wires[k] >> lsb) & 1 else "0" for k in range(n))
            raise ValueError(f"Unsorted output counterexample: {out_bits}")

    return len(comparators), network_depth(n, comparators), checked_cases


def _is_sorted_int(x: int, n: int) -> bool:
    mask = (1 << n) - 1
    return ((x & ~(x >> 1)) & (mask >> 1)) == 0


def verify_exact_component_product(n: int, comparators: list[tuple[int, int]]) -> dict[str, Any]:
    """Exact 2^n verification via incremental component-product output-set computation."""
    if n < 2 or n > 32:
        raise ValueError(f"Unsupported n={n}")
    for idx, (i, j) in enumerate(comparators):
        if not (0 <= i < j < n):
            raise ValueError(f"Comparator[{idx}]={(i, j)} invalid/unoriented for n={n}")

    layers = group_layers(n, comparators)
    comp_id = list(range(n))
    comp_sets = [[0, 1 << w] for w in range(n)]
    oset_trajectory: list[int] = []

    for lay in layers:
        rem = list(lay)
        while rem:
            cross: list[tuple[int, int]] = []
            for i, j in rem:
                ca, cb = comp_id[i], comp_id[j]
                if ca == cb:
                    mi, mj = 1 << i, 1 << j
                    m = mi | mj
                    comp_sets[ca] = sorted({(x ^ m) if ((x & mi) and not (x & mj)) else x for x in comp_sets[ca]})
                else:
                    cross.append((i, j))
            if not cross:
                break
            best = min(cross, key=lambda c: len(comp_sets[comp_id[c[0]]]) * len(comp_sets[comp_id[c[1]]]))
            ca, cb = comp_id[best[0]], comp_id[best[1]]
            keep, drop = (ca, cb) if ca < cb else (cb, ca)
            comp_sets[keep] = [a | b for a in comp_sets[keep] for b in comp_sets[drop]]
            comp_sets[drop] = []
            for w in range(n):
                if comp_id[w] == drop:
                    comp_id[w] = keep
            rem = cross
        prod = 1
        for s in comp_sets:
            if s:
                prod *= len(s)
        oset_trajectory.append(prod)

    # Combine remaining independent components and verify every output vector is sorted
    active = [s for s in comp_sets if s]
    out_set = [0]
    for s in sorted(active, key=len):
        out_set = [a | b for a in out_set for b in s]
    out_set = sorted(set(out_set))

    for x in out_set:
        if not _is_sorted_int(x, n):
            bits = "".join("1" if (x >> k) & 1 else "0" for k in range(n))
            raise ValueError(f"Unsorted output vector in final output set: {bits}")

    if len(out_set) != n + 1:
        raise AssertionError(f"Expected {n + 1} sorted outputs, got {len(out_set)}")

    return {
        "n": n,
        "size": len(comparators),
        "depth": len(layers),
        "final_oset_size": len(out_set),
        "oset_trajectory": oset_trajectory,
        "layer_sizes": [len(L) for L in layers],
    }


def _batcher_odd_even_merge(lo: int, n: int) -> list[tuple[int, int]]:
    if n <= 1:
        return []
    m = n // 2
    comps = _batcher_odd_even_merge(lo, m) + _batcher_odd_even_merge(lo + m, m)

    def merge(start: int, length: int, r: int) -> list[tuple[int, int]]:
        step = r * 2
        if step < length:
            res = merge(start, length, step) + merge(start + r, length, step)
            for i in range(start + r, start + length - r, step):
                res.append((i, i + r))
            return res
        return [(start, start + r)]

    return comps + merge(lo, n, 1)


def run_verifier_self_tests() -> dict[str, Any]:
    n4 = [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]
    assert verify_bitsliced_small(4, n4) == (5, 3, 9)
    assert verify_exact_component_product(4, n4)["final_oset_size"] == 5

    n8 = _batcher_odd_even_merge(0, 8)
    assert verify_bitsliced_small(8, n8)[:2] == (19, 6)
    assert verify_exact_component_product(8, n8)["final_oset_size"] == 9

    n9 = [
        (0, 3), (1, 7), (2, 5), (4, 8),
        (0, 7), (2, 4), (3, 8), (5, 6),
        (0, 2), (1, 3), (4, 5), (7, 8),
        (1, 4), (3, 6), (5, 7),
        (0, 1), (2, 4), (3, 5), (6, 8),
        (2, 3), (4, 5), (6, 7),
        (1, 2), (3, 4), (5, 6),
    ]
    assert verify_bitsliced_small(9, n9)[:2] == (25, 7)
    assert verify_exact_component_product(9, n9)["final_oset_size"] == 10

    rejected = False
    try:
        verify_bitsliced_small(4, n4[:-1])
    except ValueError:
        rejected = True
    assert rejected, "Negative test n4[:-1] was not rejected"

    return {"status": "PASS", "cases": ["n4=(5,3)", "n8=(19,6)", "n9=(25,7)", "neg_n4=REJECTED"]}


def verify_witnesses() -> dict[str, Any]:
    expected_159 = [
        "n28_dl6_sd5_s159_d13.json",
        "n28_dl6_sd7_s159_d13.json",
        "n28_dl6_sd8_s159_d13.json",
        "n28_dl6_sd17_s159_d13.json",
    ]
    expected_b0 = "BENCH_f5_b_dp_bench_d28_from_L5_L6_rem7_u0899_010_n28_s165_d13.json"

    results: dict[str, Any] = {}
    trajs_159: dict[str, tuple[int, ...]] = {}

    for fname in expected_159 + [expected_b0]:
        p = WITNESSES_DIR / fname
        if not p.exists():
            raise FileNotFoundError(f"Missing witness: {p}")
        obj = json.loads(p.read_text())
        n = int(obj["n"])
        size = int(obj["size"])
        depth = int(obj["depth"])
        comps = [(int(a), int(b)) for a, b in obj["comparators"]]
        if n != 28:
            raise AssertionError(f"{fname}: expected n=28, got {n}")
        if len(comps) != size:
            raise AssertionError(f"{fname}: comparator count {len(comps)} != declared size {size}")
        res = verify_exact_component_product(n, comps)
        if res["size"] != size or res["depth"] != depth:
            raise AssertionError(f"{fname}: computed ({res['size']}, {res['depth']}) != declared ({size}, {depth})")
        if fname in expected_159:
            assert size == 159 and depth == 13
            trajs_159[fname] = tuple(res["oset_trajectory"])
        else:
            assert size == 165 and depth == 13
        results[fname] = res

    unique_trajs = set(trajs_159.values())
    if len(unique_trajs) != 4:
        raise AssertionError(f"Expected 4 distinct |O| trajectories across n=28 (159, 13) pool, got {len(unique_trajs)}")

    # Also verify b0 differs from the (159, 13) pool already at L6 (index 5/6)
    b0_traj = results[expected_b0]["oset_trajectory"]
    assert b0_traj[6] != results[expected_159[0]]["oset_trajectory"][6], "Expected b0 L7 |O| divergence"

    return {
        "status": "PASS",
        "witness_count": len(results),
        "n28_159_13_pairwise_non_isomorphic": True,
        "distinct_oset_trajectories_159": len(unique_trajs),
        "details": results,
    }


def verify_sat_tool() -> dict[str, Any]:
    if not SAT_CPP.exists():
        raise FileNotFoundError(f"Missing C++ source: {SAT_CPP}")
    witness_files = sorted(WITNESSES_DIR.glob("*.json"))
    assert len(witness_files) == 5

    with tempfile.TemporaryDirectory(prefix="sn_sat_verify_") as td:
        bin_path = Path(td) / "sn_sat_tool_r06"
        comp_cmd = ["g++", "-O2", "-std=c++20", "-Wall", "-Wextra", str(SAT_CPP), "-o", str(bin_path)]
        cp = subprocess.run(comp_cmd, capture_output=True, text=True, timeout=120)
        if cp.returncode != 0:
            raise RuntimeError(f"g++ compile failed (rc={cp.returncode}):\n{cp.stderr}")

        hp = subprocess.run([str(bin_path), "--help"], capture_output=True, text=True, timeout=30)
        if hp.returncode != 0 or "Usage: sn_sat_tool_r06" not in (hp.stdout + hp.stderr):
            raise RuntimeError(f"--help smoke check failed (rc={hp.returncode}):\n{hp.stderr}")

        vp = subprocess.run(
            [str(bin_path), "verify-oset"] + [str(w) for w in witness_files],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if vp.returncode != 0:
            raise RuntimeError(f"sn_sat_tool_r06 verify-oset failed (rc={vp.returncode}):\n{vp.stdout}\n{vp.stderr}")
        pass_lines = [ln.strip() for ln in vp.stdout.splitlines() if "PASS" in ln]
        if len(pass_lines) != len(witness_files):
            raise RuntimeError(f"Expected {len(witness_files)} PASS lines, got {len(pass_lines)}:\n{vp.stdout}")

    return {
        "status": "PASS",
        "compiler": "g++ -O2 -std=c++20",
        "help_smoke_ok": True,
        "verify_oset_passed": len(witness_files),
        "verify_oset_lines": pass_lines,
        "binary_cleaned": True,
    }


def verify_lean_metadata() -> dict[str, Any]:
    summary_path = CERTS_DIR / "summary_lean_r08.json"
    if not summary_path.exists():
        raise FileNotFoundError(f"Missing {summary_path}")
    summ = json.loads(summary_path.read_text())

    toolchain = (LEAN_DIR / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.36.0":
        raise AssertionError(f"Unexpected lean-toolchain: {toolchain!r}")
    lakefile = (LEAN_DIR / "lakefile.lean").read_text()
    if "mathlib" in lakefile.lower():
        raise AssertionError("Unexpected Mathlib reference in lakefile.lean")

    lean_files = sorted((LEAN_DIR / "SortNet").glob("*.lean")) + [LEAN_DIR / "SortNet.lean"]
    pat = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
    tpat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+)?(theorem|lemma)\s+")

    forbidden: list[str] = []
    total_thm = 0
    pub_thm = 0
    for lf in lean_files:
        for lineno, ln in enumerate(lf.read_text().splitlines(), 1):
            if "#print axioms" not in ln and pat.search(ln):
                forbidden.append(f"{lf.name}:{lineno}:{ln.strip()}")
            m = tpat.match(ln)
            if m:
                total_thm += 1
                if not m.group(1):
                    pub_thm += 1

    if forbidden:
        raise AssertionError(f"Forbidden Lean tokens found: {forbidden[:10]}")

    if total_thm != int(summ["total_theorems"]) or pub_thm != int(summ["public_theorems"]):
        raise AssertionError(
            f"Theorem count mismatch: scanned ({total_thm}, {pub_thm}) vs "
            f"summary_lean_r08.json ({summ['total_theorems']}, {summ['public_theorems']})"
        )

    audit_lines = [
        ln.strip()
        for ln in (LEAN_DIR / "SortNet" / "Audit.lean").read_text().splitlines()
        if ln.strip().startswith("#print axioms ")
    ]
    if len(audit_lines) != int(summ["axioms_theorems_checked"]):
        raise AssertionError(
            f"Audit.lean #print axioms count {len(audit_lines)} != {summ['axioms_theorems_checked']}"
        )

    modules = list(summ["leanchecker_modules"].keys())
    if len(modules) != 12 or not all(v.get("ok") is True for v in summ["leanchecker_modules"].values()):
        raise AssertionError("summary_lean_r08.json leanchecker_modules invalid")
    if not all(summ["gates"].values()):
        raise AssertionError("summary_lean_r08.json gates not all true")

    return {
        "status": "PASS",
        "toolchain": toolchain,
        "mathlib_dependency": False,
        "lean_file_count": len(lean_files),
        "total_theorems": total_thm,
        "public_theorems": pub_thm,
        "audited_axioms_count": len(audit_lines),
        "leanchecker_modules_count": len(modules),
        "forbidden_hits": 0,
    }


def verify_campaign_summary() -> dict[str, Any]:
    camp_path = CERTS_DIR / "campaign_summary_r01_r08.json"
    if not camp_path.exists():
        raise FileNotFoundError(f"Missing {camp_path}")
    camp = json.loads(camp_path.read_text())

    honest = camp["honest_records_summary"]
    assert honest["strict_Sn_Dn_world_records"] == 0
    assert honest["new_pareto_size_depth_records"] == 0

    audits = camp["round_audits"]
    assert audits["total_rounds"] == 8 and audits["all_passed_count"] == 8
    for r in range(1, 9):
        row = audits["rounds"][f"r0{r}"]
        assert row["all_passed"] is True
        assert row["strict_world_records"] == 0
        assert row["new_pareto_records"] == 0

    drat = camp["sat_drat_summary"]
    assert drat["drat_verified_unsat_proofs_total"] == 42
    assert sum(drat["drat_verified_by_round"].values()) == 42
    assert len(drat["r02_b1_closures_verified_in_r08"]) == 3
    assert all(x["drat_verified"] is True for x in drat["r02_b1_closures_verified_in_r08"])

    gpu = camp["gpu_colab_t4_summary"]
    assert gpu["exact_2048_input_mode_b_evals_r02_to_r08"] == 70830000000
    assert gpu["concurrent_on_colab_sat_jobs"]["total"] == 3447

    for group_list in camp["bundled_witnesses"].values():
        for rel in group_list:
            if not (ROOT / rel).exists():
                raise FileNotFoundError(f"Missing bundled witness referenced in campaign summary: {rel}")

    return {
        "status": "PASS",
        "rounds_audited": 8,
        "drat_verified_proofs": 42,
        "strict_world_records": 0,
        "new_pareto_records": 0,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Cold-verify sorting-networks-lean4-sat release bundle.")
    parser.add_argument("--report", action="store_true", help="Write verification_report.json")
    args = parser.parse_args()

    t0 = time.monotonic()
    os.environ.setdefault("OMP_NUM_THREADS", "1")

    self_test_res = run_verifier_self_tests()
    print(f"[1/5] Verifier self-tests: {self_test_res['status']} ({', '.join(self_test_res['cases'])})")

    witness_res = verify_witnesses()
    print(
        f"[2/5] Bundled n=28, d=13 witnesses: {witness_res['status']} "
        f"({witness_res['witness_count']} exact-verified, "
        f"{witness_res['distinct_oset_trajectories_159']}/4 pairwise non-isomorphic (159,13))"
    )

    sat_res = verify_sat_tool()
    print(
        f"[3/5] C++20 SAT tool compile + --help + verify-oset: {sat_res['status']} "
        f"({sat_res['verify_oset_passed']}/5 passed, temp binary cleaned)"
    )

    lean_res = verify_lean_metadata()
    print(
        f"[4/5] Lean 4.36.0 static scan & metadata parity: {lean_res['status']} "
        f"({lean_res['total_theorems']} total / {lean_res['public_theorems']} public theorems, "
        f"{lean_res['audited_axioms_count']} audited axioms, {lean_res['leanchecker_modules_count']} modules, 0 forbidden)"
    )

    camp_res = verify_campaign_summary()
    print(
        f"[5/5] Campaign summary validation: {camp_res['status']} "
        f"({camp_res['rounds_audited']}/8 audits passed, {camp_res['drat_verified_proofs']} DRAT proofs, "
        f"{camp_res['strict_world_records']} strict WR, {camp_res['new_pareto_records']} Pareto WR)"
    )

    elapsed = round(time.monotonic() - t0, 3)
    report = {
        "repository": "kingsgold/sorting-networks-lean4-sat",
        "version": "1.0.0",
        "all_passed": True,
        "elapsed_sec": elapsed,
        "self_tests": self_test_res,
        "witnesses": witness_res,
        "sat_tool": sat_res,
        "lean_metadata": lean_res,
        "campaign_summary": camp_res,
    }
    if args.report:
        (ROOT / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"ALL_VERIFICATIONS_PASSED in {elapsed:.3f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
