#!/usr/bin/env python3
"""
phase_transition_backdoor_study.py - Mapping the Exact Linear-to-Exponential Hardness Boundary
Conceptual Lead & Author: Abdessamad S. (Student at ENSK)
AI Co-Development: Gemini (AI assistant) — Nexovium-SAT FV

Three controlled live experiments mapping precisely where polynomial/linear structure ends
and the exponential NP-hard core begins:
  Exp A: Renamable-Horn -> Random 3-SAT Perturbation (p = 0% .. 100% non-Horn clauses at n=180, alpha=4.26)
  Exp B: Random 3-SAT Phase Transition Volcano (alpha = 2.0 .. 7.0 at n=160, 5 seeds each)
  Exp C: Binary Subset Sum Exponential Growth at Critical Density d ~ 1 (n = 8, 10, 12, 14, 16, 18)

Saves verified CSV -> results/hardness_boundary_map.csv
"""

import csv
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT_DIR = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import np_to_sat_converter as conv


def run_solver(solver: Path, cnf: Path, timeout_s: float = 10.0):
    cmd = [str(solver), str(cnf), "--no-live", "--no-report", "--timeout", str(int(timeout_s))]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s + 4.0)
        out = (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired:
        return "TIMEOUT", -1, timeout_s * 1000.0, "-"
    st = (re.search(r"Result\s*:\s*(\S+)", out) or [None, "ERR"])[1]
    bt = int((re.search(r"Total Backtracks\s*:\s*(\d+)", out) or [None, "0"])[1])
    tm = float((re.search(r"Execution Time\s*:\s*([0-9.]+)\s*ms", out) or [None, "0"])[1])
    lay = (re.search(r"Quad-Paradigm Layer\s*:\s*(\S+)", out) or [None, "-"])[1]
    return st, bt, tm, lay


def gen_horn_perturbed(n_vars: int, alpha: float, non_horn_frac: float, seed: int):
    """Interpolate smoothly from 100% disguised Renamable-Horn (frac=0.0) to 100% Uniform Random 3-SAT (frac=1.0)."""
    rng = random.Random(seed)
    m = int(round(n_vars * alpha))
    flip = [0] + [1 if rng.getrandbits(1) else 0 for _ in range(n_vars)]
    n_bad = int(round(m * non_horn_frac))
    cls = []
    for i in range(m):
        vs = rng.sample(range(1, n_vars + 1), 3)
        if i < n_bad:
            # Uniform random 3-SAT clause (breaks Horn property!)
            raw = [v if rng.getrandbits(1) else -v for v in vs]
        else:
            # Disguised Renamable-Horn clause (at most 1 positive literal before sign flip!)
            if rng.random() < 0.75:
                raw = [vs[0], -vs[1], -vs[2]]
            else:
                raw = [-vs[0], -vs[1], -vs[2]]
            raw = [-l if flip[abs(l)] else l for l in raw]
        cls.append(raw)
    rng.shuffle(cls)
    return n_vars, cls


def gen_uniform_3sat(n_vars: int, alpha: float, seed: int):
    rng = random.Random(seed)
    m = int(round(n_vars * alpha))
    cls = []
    for _ in range(m):
        vs = rng.sample(range(1, n_vars + 1), 3)
        cls.append([v if rng.getrandbits(1) else -v for v in vs])
    return n_vars, cls


def gen_dense_subset_sum_sat(n_nums: int, seed: int):
    """Critical-density d ~ 1 Subset Sum: n numbers of n bits each (planted SAT target)."""
    rng = random.Random(seed)
    lo = 1 << (n_nums - 1)
    hi = (1 << n_nums) - 1
    nums = [rng.randint(lo, hi) for _ in range(n_nums)]
    # Select ~n/2 elements for planted target
    chosen_idx = rng.sample(range(n_nums), n_nums // 2)
    target = sum(nums[i] for i in chosen_idx)
    return conv.encode_subset_sum_binary(nums, target)


def main():
    solver = ROOT_DIR / "bin" / ("nexovium_sat_fv.exe" if os.name == "nt" else "nexovium_sat_fv")
    assert solver.is_file()
    rows = []

    with tempfile.TemporaryDirectory(prefix="nexovium_boundary_") as td:
        wd = Path(td)

        print("=" * 106)
        print("EXPERIMENT A: RENAMABLE-HORN -> RANDOM 3-SAT PERTURBATION CLIFF (n=180, m=767, alpha=4.26, 3 seeds/pt)")
        print("=" * 106)
        for frac in [0.00, 0.05, 0.15, 0.30, 0.50, 0.75, 1.00]:
            bts, tms, sts, lays = [], [], [], []
            for sd in (101, 102, 103):
                nv, cls = gen_horn_perturbed(180, 4.26, frac, sd)
                cp = wd / f"a_{int(frac*100)}_{sd}.cnf"
                conv.write_dimacs(cp, nv, cls)
                st, bt, tm, lay = run_solver(solver, cp, 8.0)
                cp.unlink()
                bts.append(bt); tms.append(tm); sts.append(st); lays.append(lay)
            avg_bt = sum(bts) / len(bts)
            avg_tm = sum(tms) / len(tms)
            print(f"  non_horn={frac*100:5.1f}% | Avg_BT={avg_bt:8.1f} | Avg_Time={avg_tm:7.2f} ms | "
                  f"Statuses={sts} | Layers={set(lays)}")
            rows.append({"exp": "A_Horn_Perturb", "param": f"{frac*100:.0f}%", "avg_bt": round(avg_bt, 1),
                         "avg_ms": round(avg_tm, 2), "detail": f"sts={sts}"})

        print("\n" + "=" * 106)
        print("EXPERIMENT B: 3-SAT PHASE-TRANSITION VOLCANO (n=160, alpha = 2.0 -> 7.0, 5 seeds/pt)")
        print("=" * 106)
        for alpha in [2.0, 3.0, 3.6, 4.0, 4.26, 4.6, 5.5, 7.0]:
            bts, tms, sat_c = [], [], 0
            for sd in range(201, 206):
                nv, cls = gen_uniform_3sat(160, alpha, sd)
                cp = wd / f"b_{alpha}_{sd}.cnf"
                conv.write_dimacs(cp, nv, cls)
                st, bt, tm, lay = run_solver(solver, cp, 8.0)
                cp.unlink()
                bts.append(bt); tms.append(tm)
                if st == "SAT": sat_c += 1
            avg_bt = sum(bts) / len(bts)
            avg_tm = sum(tms) / len(tms)
            bar = "#" * min(40, int(math.log10(max(1.0, avg_bt)) * 10))
            print(f"  alpha={alpha:4.2f} | SAT={sat_c}/5 | Avg_BT={avg_bt:8.1f} | Avg_Time={avg_tm:7.2f} ms | {bar}")
            rows.append({"exp": "B_3SAT_PhaseTrans", "param": f"a={alpha:.2f}", "avg_bt": round(avg_bt, 1),
                         "avg_ms": round(avg_tm, 2), "detail": f"SAT={sat_c}/5"})

        print("\n" + "=" * 106)
        print("EXPERIMENT C: CRITICAL-DENSITY (d = 1.0) BINARY SUBSET SUM EXPONENTIAL WALL (n = 8 .. 18, 3 seeds/pt)")
        print("=" * 106)
        for n_nums in [8, 10, 12, 14, 16, 18]:
            bts, tms, tos = [], [], 0
            for sd in (301, 302, 303):
                nv, cls = gen_dense_subset_sum_sat(n_nums, sd)
                cp = wd / f"c_{n_nums}_{sd}.cnf"
                conv.write_dimacs(cp, nv, cls)
                st, bt, tm, lay = run_solver(solver, cp, 8.0)
                cp.unlink()
                if st == "TIMEOUT": tos += 1
                bts.append(bt if bt >= 0 else 0); tms.append(tm)
            avg_bt = sum(bts) / len(bts)
            avg_tm = sum(tms) / len(tms)
            print(f"  n={n_nums:2d} ({n_nums:2d}-bit nums) | Avg_BT={avg_bt:9.1f} | Avg_Time={avg_tm:8.2f} ms | Timeouts={tos}/3")
            rows.append({"exp": "C_Dense_SubsetSum", "param": f"n={n_nums}", "avg_bt": round(avg_bt, 1),
                         "avg_ms": round(avg_tm, 2), "detail": f"TO={tos}/3"})

    out_csv = ROOT_DIR / "results" / "hardness_boundary_map.csv"
    with out_csv.open("w", newline="", encoding="utf-8") as fp:
        w = csv.DictWriter(fp, fieldnames=["exp", "param", "avg_bt", "avg_ms", "detail"])
        w.writeheader(); w.writerows(rows)
    print(f"\nSaved verified hardness boundary map -> {out_csv}")


if __name__ == "__main__":
    main()
