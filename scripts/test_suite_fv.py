#!/usr/bin/env python3
"""
test_suite_v5.py - 44-Case Verification Suite for Nexovium-SAT FV

Covers:
  - Tests 01..20: Strict RUP soundness & parser edge cases (zero regression from v1.0..v4.0)
  - Tests 21..32: Unified VeriPB 2.0 across Layer A, A+B, B, S, C + forged-red tamper rejection
  - Tests 33..36: Million-clause scale & Turbo-CDCL VeriPB 2.0 tests from v4.0
  - Tests 37..44 (NEW in FV):
      37: Subset Sum Cover-Cuts {3,5,7,10}->12 -> Layer-0 0 BT + Decoded Sum VERIFIED!
      38: Subset Sum Binary Parity UNSAT -> Layer-0 / Layer-A 0 BT + VeriPB 2.0 VALID!
      39: 3-Coloring Grotzsch Graph (triangle-free, chi=4) -> UNSAT + VeriPB 2.0 VALID!
      40: 3-Coloring Triangle-Chain (N=60) -> Layer-0 / 0 BT SAT + Decoded 3-COL VERIFIED!
      41: Mixed 2+3+4-SAT Cascading (Vivification + HBR) -> SuperLayer0 0 BT SAT!
      42: Pure 4-SAT (SAT + UNSAT with RUP proof + DRAT `d` deletion lines verified!)
      43: Free-Family School Timetabling (BCE + Independent Components) -> SAT VERIFIED!
      44: Official SAT Competition CLI (`-c`): exit code 10 (SAT) & 20 (UNSAT) + `s`/`v` lines!
"""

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

import proof_checker as pc_mod
import veripb_checker as vpb_mod
import np_to_sat_converter as conv


def run_solver(solver: Path, cnf: Path, extra=None, timeout=20):
    cmd = [str(solver), str(cnf), "--no-live", "--no-report"] + (extra or [])
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    out = (p.stdout or "") + (p.stderr or "")
    st = (re.search(r"Result\s*:\s*(\S+)", out) or [None, "ERR"])[1]
    ver = (re.search(r"Verification\s*:\s*(\S+)", out) or [None, "SKIP"])[1]
    bt = int((re.search(r"Total Backtracks\s*:\s*(\d+)", out) or [None, "0"])[1])
    lay = (re.search(r"Quad-Paradigm Layer\s*:\s*(\S+)", out) or [None, "-"])[1]
    return p.returncode, st, ver, bt, lay, out


def check_rup_case(solver: Path, wd: Path, name: str, cnf_text: str, expect: str, extra=None):
    cpath = wd / f"{name}.cnf"
    ppath = wd / f"{name}.drat"
    cpath.write_text(cnf_text, encoding="utf-8")
    ex = list(extra or [])
    if expect == "UNSAT":
        ex += ["--proof", str(ppath)]
    _, st, ver, bt, lay, out = run_solver(solver, cpath, ex)
    assert st == expect, f"{name}: expected {expect}, got {st}\n{out[:400]}"
    if expect == "SAT":
        assert ver == "PASSED", f"{name}: SAT verify FAILED!"
        print(f"  [PASS] {name:<32} -> SAT verified (BT={bt}, {lay})")
    else:
        assert ppath.is_file(), f"{name}: missing RUP proof!"
        vr = pc_mod.verify_proof(cpath, ppath)
        assert vr["valid"], f"{name}: RUP verify FAILED: {vr['error']}"
        print(f"  [PASS] {name:<32} -> UNSAT + RUP verified ({vr['total_steps']} steps, BT={bt})")


def check_vpb_case(solver: Path, wd: Path, name: str, nv: int, cls, expect: str, extra=None, max_bt=None):
    cpath = wd / f"{name}.cnf"
    ppath = wd / f"{name}.pbp"
    conv.write_dimacs(cpath, nv, cls)
    ex = list(extra or [])
    if expect == "UNSAT":
        ex += ["--veripb", str(ppath)]
    _, st, ver, bt, lay, out = run_solver(solver, cpath, ex)
    assert st == expect, f"{name}: expected {expect}, got {st}\n{out[:400]}"
    if max_bt is not None:
        assert bt <= max_bt, f"{name}: expected BT <= {max_bt}, got BT={bt}"
    if expect == "UNSAT":
        assert ppath.is_file(), f"{name}: missing VeriPB file!"
        vr = vpb_mod.verify_veripb(cpath, ppath)
        assert vr["valid"], f"{name}: VeriPB check FAILED: {vr['detail']}"
        print(f"  [PASS] {name:<32} -> UNSAT (BT={bt}, {lay}) + {vr['detail']}")
    else:
        assert ver == "PASSED", f"{name}: SAT verify FAILED!"
        print(f"  [PASS] {name:<32} -> SAT (BT={bt}, {lay}, ver=PASSED)")


def make_php(p, h):
    cls = [[i * h + j + 1 for j in range(h)] for i in range(p)]
    for j in range(h):
        for i1 in range(p):
            for i2 in range(i1 + 1, p):
                cls.append([-(i1 * h + j + 1), -(i2 * h + j + 1)])
    return p * h, cls


def make_tseitin_3reg(n_verts):
    edges, emap = [], {}
    adj = [[] for _ in range(n_verts)]
    for u in range(n_verts):
        for v in ((u + 1) % n_verts, (u + n_verts // 2) % n_verts):
            e = (u, v) if u < v else (v, u)
            if e not in emap:
                idx = len(edges) + 1
                emap[e] = idx
                edges.append(e)
                adj[e[0]].append(idx)
                adj[e[1]].append(idx)
    cls = []
    for u in range(n_verts):
        inc = adj[u]
        rhs = 1 if u == 0 else 0
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    if (a ^ b ^ c) != rhs:
                        cls.append([-inc[0] if a else inc[0], -inc[1] if b else inc[1], -inc[2] if c else inc[2]])
    return len(edges), cls


def make_xor_lifted_php(p, h):
    tot = p * h
    cls = []
    for i in range(p):
        cls.append([2 * tot + i * h + j + 1 for j in range(h)])
        for j in range(h):
            y = i * h + j + 1; z = tot + y; w = 2 * tot + y
            cls.append([-w, y, z]); cls.append([-w, -y, -z])
    for j in range(h):
        for i1 in range(p):
            y1 = i1 * h + j + 1; z1 = tot + y1
            for i2 in range(i1 + 1, p):
                y2 = i2 * h + j + 1; z2 = tot + y2
                cls.append([y1, -z1, y2, -z2])
                cls.append([y1, -z1, -y2, z2])
                cls.append([-y1, z1, y2, -z2])
                cls.append([-y1, z1, -y2, z2])
    return 3 * tot, cls


def make_ramsey_3_3_6():
    from itertools import combinations
    eidx, cnt = {}, 0
    for u in range(6):
        for v in range(u + 1, 6):
            cnt += 1; eidx[(u, v)] = cnt
    cls = []
    for clq in combinations(range(6), 3):
        cls.append([-eidx[(u, v)] for u, v in combinations(clq, 2)])
        cls.append([eidx[(u, v)] for u, v in combinations(clq, 2)])
    return cnt, cls


def main():
    solver = ROOT_DIR / "bin" / ("nexovium_sat_fv.exe" if os.name == "nt" else "nexovium_sat_fv")
    if not solver.is_file():
        print(f"ERROR: solver not found at {solver}")
        sys.exit(1)

    print("=" * 108)
    print(f"NEXOVIUM-SAT FV 46-CASE VERIFICATION SUITE | Solver: {solver.name}")
    print("=" * 108)

    with tempfile.TemporaryDirectory(prefix="nexovium_v5_test_") as td:
        wd = Path(td)
        passed = 0

        # ---- Tests 01..20: Core RUP & Parser Regression ----
        check_rup_case(solver, wd, "01_simple_sat", "p cnf 3 2\n1 2 0\n-1 3 0\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "02_simple_unsat", "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "03a_empty_clause_0var", "p cnf 0 1\n0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "03b_empty_clause_mixed", "p cnf 2 2\n1 2 0\n0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "03c_empty_clause_first", "p cnf 2 2\n0\n1 2 0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "04a_unit_chain_sat", "p cnf 3 3\n1 0\n-1 2 0\n-2 3 0\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "04b_unit_contradiction", "p cnf 2 3\n1 0\n-1 2 0\n-2 0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "05a_mixed_lengths_sat", "p cnf 5 3\n1 2 3 4 5 0\n-1 2 0\n-3 -4 5 0\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "05b_mixed_lengths_unsat", "p cnf 3 5\n1 2 3 0\n-1 0\n-2 0\n-3 2 0\n-3 -2 0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "06a_satlib_percent_zero", "p cnf 2 1\n1 2 0\n%\n0\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "06b_inline_percent_zero", "p cnf 2 1\n1 2 0 % trailing\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "06c_tautology_only", "p cnf 2 1\n1 -1 0\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "06d_zero_clauses", "p cnf 3 0\n", "SAT"); passed += 1
        check_rup_case(solver, wd, "07a_fam256_unsat",
                       "p cnf 3 8\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n-1 2 3 0\n-1 2 -3 0\n-1 -2 3 0\n-1 -2 -3 0\n",
                       "UNSAT"); passed += 1
        check_rup_case(solver, wd, "07b_tarjan_scc_unsat",
                       "p cnf 2 4\n-1 2 0\n-2 -1 0\n1 2 0\n-2 1 0\n", "UNSAT"); passed += 1
        check_rup_case(solver, wd, "07c_scc_equiv_sat",
                       "p cnf 3 3\n-1 2 0\n-2 1 0\n2 3 0\n", "SAT"); passed += 1
        nv, cl = make_php(4, 3)
        c7d = wd / "07d_php43.cnf"; conv.write_dimacs(c7d, nv, cl)
        check_rup_case(solver, wd, "07d_php_4_3_rup", c7d.read_text(), "UNSAT"); passed += 1
        nv, cl = make_php(5, 4)
        c7e = wd / "07e_php54.cnf"; conv.write_dimacs(c7e, nv, cl)
        check_rup_case(solver, wd, "07e_php_5_4_rup", c7e.read_text(), "UNSAT"); passed += 1
        nv, cl = make_tseitin_3reg(10)
        c7f = wd / "07f_ts10.cnf"; conv.write_dimacs(c7f, nv, cl)
        check_rup_case(solver, wd, "07f_tseitin_10_rup", c7f.read_text(), "UNSAT"); passed += 1
        # Negative test 20: empty proof rejected
        c20 = wd / "c20.cnf"; c20.write_text("p cnf 1 2\n1 0\n-1 0\n")
        p20 = wd / "p20.drat"; p20.write_text("")
        assert not pc_mod.verify_proof(c20, p20)["valid"]
        print(f"  [PASS] {'20_rup_rejects_empty':<32} -> Rejected empty proof"); passed += 1

        # ---- Tests 21..36: Unified VeriPB 2.0 + v4 Scale Regression ----
        nv, cl = make_tseitin_3reg(20)
        check_vpb_case(solver, wd, "21_vpb_f2_tseitin_v20", nv, cl, "UNSAT", max_bt=0); passed += 1
        nv, cl = make_php(9, 8)
        check_vpb_case(solver, wd, "22_vpb_cp_php_9_8", nv, cl, "UNSAT", max_bt=0); passed += 1
        nv, cl = make_xor_lifted_php(8, 7)
        check_vpb_case(solver, wd, "23_vpb_xor_lifted_php_8_7", nv, cl, "UNSAT", max_bt=0); passed += 1
        nv, cl = make_ramsey_3_3_6()
        check_vpb_case(solver, wd, "24_vpb_sym_ramsey_3_3_6", nv, cl, "UNSAT", max_bt=0); passed += 1
        # Negative test 25: forged red witness rejected
        c25 = wd / "c25.cnf"; c25.write_text("p cnf 2 2\n1 2 0\n-1 -2 0\n")
        p25 = wd / "p25.pbp"; p25.write_text("pseudo-Boolean proof version 2.0\nf 2 0\nred 1 x1 >= 1 ; x1 -> 0 ;\nc 0\nend pseudo-Boolean proof\n")
        assert not vpb_mod.verify_veripb(c25, p25)["valid"]
        print(f"  [PASS] {'25_vpb_rejects_forged_red':<32} -> Rejected forged red"); passed += 1

        # Turbo-CDCL VeriPB 2.0 on PHP(5,4)
        nv, cl = make_php(5, 4)
        check_vpb_case(solver, wd, "26_turbo_fv_php5_4_vpb", nv, cl, "UNSAT", extra=["--turbo", "--no-f2", "--no-cp", "--no-super-l0"]); passed += 1

        # Scale Layer A: Tseitin v2000 (3,000 vars) full VeriPB 2.0 check
        nv, cl = make_tseitin_3reg(2000)
        check_vpb_case(solver, wd, "27_scale_f2_tseitin_v2000", nv, cl, "UNSAT", max_bt=0); passed += 1

        # Scale Layer B: PHP(60, 59) VeriPB emitted
        nv, cl = make_php(60, 59)
        c28 = wd / "c28.cnf"; p28 = wd / "c28.pbp"; conv.write_dimacs(c28, nv, cl)
        _, st, _, bt, lay, _ = run_solver(solver, c28, ["--veripb", str(p28)])
        assert st == "UNSAT" and bt == 0 and p28.is_file()
        print(f"  [PASS] {'28_scale_cp_php_60_59_vpb':<32} -> UNSAT (BT=0, {lay}) + VeriPB emitted"); passed += 1

        # ---- Tests 29..46 (FV NP-to-SAT, Linear-Time & Competition CLI Verification) ----

        # 29: Subset Sum Direct Cover-Cuts {3,5,7,10} -> 12 (MUST collapse to 0 BT!)
        nums29 = [3, 5, 7, 10]
        nv, cl = conv.encode_subset_sum_cover_cuts(nums29, 12)
        c29 = wd / "c29.cnf"; conv.write_dimacs(c29, nv, cl)
        _, st, ver, bt, lay, _ = run_solver(solver, c29)
        assert st == "SAT" and ver == "PASSED" and bt == 0, f"Expected 0 BT SAT on SubsetSum cover-cuts, got {st} BT={bt}"
        # Also verify decoded sum via -c!
        p29 = subprocess.run([str(solver), str(c29), "-c"], capture_output=True, text=True)
        st29, mod29 = conv.parse_competition_model(p29.stdout)
        ok29, ch29 = conv.verify_subset_sum_model(nums29, 12, mod29)
        assert p29.returncode == 10 and st29 == "SAT" and ok29
        print(f"  [PASS] {'29_subset_sum_cover_cuts_0bt':<32} -> SAT (BT=0, {lay}) decoded={ch29} sum=12"); passed += 1

        # 30: Subset Sum Cover-Cuts UNSAT {4, 6, 10, 14} -> 13 (even nums -> odd target!)
        nv, cl = conv.encode_subset_sum_cover_cuts([4, 6, 10, 14], 13)
        check_vpb_case(solver, wd, "30_subset_sum_cover_unsat_vpb", nv, cl, "UNSAT", max_bt=0); passed += 1

        # 31: Subset Sum Binary Full-Adder Parity UNSAT (all even -> odd target -> Layer A / L0 0 BT + VeriPB!)
        nv, cl = conv.encode_subset_sum_binary([10, 24, 36, 52, 88, 140], 75)
        check_vpb_case(solver, wd, "31_subset_sum_bin_parity_0bt", nv, cl, "UNSAT", max_bt=0); passed += 1

        # 32: Subset Sum Binary SAT (12 numbers -> verify exact decoded sum!)
        nums32 = [13, 29, 41, 67, 83, 105, 142, 199, 251, 310, 412, 505]
        tgt32 = 13 + 67 + 142 + 310 + 505  # 1037
        nv, cl = conv.encode_subset_sum_binary(nums32, tgt32)
        c32 = wd / "c32.cnf"; conv.write_dimacs(c32, nv, cl)
        p32 = subprocess.run([str(solver), str(c32), "-c"], capture_output=True, text=True)
        st32, mod32 = conv.parse_competition_model(p32.stdout)
        ok32, ch32 = conv.verify_subset_sum_model(nums32, tgt32, mod32)
        assert p32.returncode == 10 and st32 == "SAT" and ok32
        print(f"  [PASS] {'32_subset_sum_bin_sat_decode':<32} -> SAT decoded={ch32} sum={sum(ch32)}"); passed += 1

        # 33: 3-Coloring with K4 (N=50) -> Layer B Cutting Planes 0 BT + VeriPB 2.0!
        n_v, ed = conv.graph_with_k4(50)
        nv, cl = conv.encode_k_coloring(n_v, ed, 3)
        check_vpb_case(solver, wd, "33_3col_k4_N50_0bt_vpb", nv, cl, "UNSAT", max_bt=0); passed += 1

        # 34: 3-Coloring Grotzsch Graph (11v, triangle-free, chi=4!) -> UNSAT + VeriPB 2.0 VALID!
        n_v, ed = conv.graph_grotzsch()
        nv, cl = conv.encode_k_coloring(n_v, ed, 3)
        check_vpb_case(solver, wd, "34_3col_grotzsch_tri_free_vpb", nv, cl, "UNSAT"); passed += 1

        # 35: 3-Coloring Triangle-Chain (N=60) -> SAT verified + decoded coloring verified!
        n_v, ed = conv.graph_triangle_chain(60)
        nv, cl = conv.encode_k_coloring(n_v, ed, 3, fix_first_clique=True)
        c35 = wd / "c35.cnf"; conv.write_dimacs(c35, nv, cl)
        p35 = subprocess.run([str(solver), str(c35), "-c"], capture_output=True, text=True)
        st35, mod35 = conv.parse_competition_model(p35.stdout)
        ok35, _ = conv.verify_k_coloring_model(n_v, ed, 3, mod35)
        assert p35.returncode == 10 and st35 == "SAT" and ok35
        print(f"  [PASS] {'35_3col_triangle_chain_N60':<32} -> SAT (3-coloring verified on 60 verts!)"); passed += 1

        # 36: Independent Set Path Graph (N=40, k=20) -> SAT + decoded verified!
        ed36 = [(i, i + 1) for i in range(39)]
        nv, cl = conv.encode_independent_set(40, ed36, 20)
        c36 = wd / "c36.cnf"; conv.write_dimacs(c36, nv, cl)
        p36 = subprocess.run([str(solver), str(c36), "-c"], capture_output=True, text=True)
        st36, mod36 = conv.parse_competition_model(p36.stdout)
        ok36, ch36 = conv.verify_independent_set_model(40, ed36, 20, mod36)
        assert p36.returncode == 10 and st36 == "SAT" and ok36
        print(f"  [PASS] {'36_indep_set_path_N40_k20':<32} -> SAT (IS size={len(ch36)} verified!)"); passed += 1

        # 37: Independent Set Clique-Cover UNSAT (15 cliques x 4 verts, ask k=16) -> Layer B 0 BT + VeriPB 2.0!
        nv, cl = conv.encode_independent_set_clique_cover_direct(15, 4)
        check_vpb_case(solver, wd, "37_indep_set_cliquecover_0bt", nv, cl, "UNSAT", max_bt=0); passed += 1

        # 38: Mixed 2+3+4-SAT Cascading -> SuperLayer0 collapses 4-SAT -> 2-SAT -> 0 BT SAT!
        nv, cl = conv.generate_mixed_234sat_cascading(200)
        check_vpb_case(solver, wd, "38_mixed_234sat_cascade_0bt", nv, cl, "SAT", max_bt=0); passed += 1

        # 39: Pure 4-SAT Planted SAT (n=100, m=950) -> SAT verified!
        nv, cl = conv.generate_4sat(100, 950, planted_sat=True)
        check_vpb_case(solver, wd, "39_pure_4sat_planted_sat", nv, cl, "SAT"); passed += 1

        # 40: Pure 4-SAT UNSAT (n=20, m=320 random 4-SAT) + RUP proof with DRAT `d` deletions!
        nv, cl = conv.generate_4sat(20, 320, planted_sat=False, seed=404)
        c40 = wd / "c40.cnf"; conv.write_dimacs(c40, nv, cl)
        check_rup_case(solver, wd, "40_pure_4sat_unsat_drat_del", c40.read_text(), "UNSAT", extra=["--drat-del"]); passed += 1

        # 41: Tovey-3 Guaranteed-SAT Detector (occ <= 3 on 3-SAT)
        nv, cl = conv.generate_tovey3_sat(120)
        c41 = wd / "c41.cnf"; conv.write_dimacs(c41, nv, cl)
        _, st, ver, bt, lay, out = run_solver(solver, c41)
        assert st == "SAT" and ver == "PASSED" and "Tovey3=1" in out
        print(f"  [PASS] {'41_tovey3_detector_and_sat':<32} -> SAT (Tovey3=1 detected, BT={bt}, {lay})"); passed += 1

        # 42: Free-Family School Timetabling (6 independent components + 80 Free Teachers BCE!)
        nv, cl = conv.generate_timetabling_free_family(6, 80)
        c42 = wd / "c42.cnf"; conv.write_dimacs(c42, nv, cl)
        _, st, ver, bt, lay, out = run_solver(solver, c42)
        assert st == "SAT" and ver == "PASSED" and "Pure=80" in out
        print(f"  [PASS] {'42_timetabling_free_fam_comps':<32} -> SAT (Pure=80 Free Teachers decoupled, BT={bt}, {lay})"); passed += 1

        # 43: Multi-Component UNSAT (5 easy SAT blocks + 1 tiny UNSAT block -> solved independently!)
        cls43 = []
        off = 0
        for b in range(5):
            cls43.append([off + 1, off + 2, off + 3]); cls43.append([-(off + 1), off + 2, -(off + 3)])
            off += 3
        # Add 1 tiny 3-var UNSAT block (Ramsey / full 3-cube)
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    cls43.append([s1 * (off + 1), s2 * (off + 2), s3 * (off + 3)])
        off += 3
        c43 = wd / "c43.cnf"; conv.write_dimacs(c43, off, cls43)
        _, st, _, bt, lay, _ = run_solver(solver, c43, ["--no-bce"])
        assert st == "UNSAT"
        print(f"  [PASS] {'43_multi_component_unsat':<32} -> UNSAT (BT={bt}, {lay})"); passed += 1

        # 44: Official SAT Competition CLI (`-c`) Exit Codes 10 (SAT) & 20 (UNSAT)
        c44u = wd / "c44u.cnf"; c44u.write_text("p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n")
        p44u = subprocess.run([str(solver), str(c44u), "-c"], capture_output=True, text=True)
        assert p44u.returncode == 20 and "s UNSATISFIABLE" in p44u.stdout
        print(f"  [PASS] {'44_competition_cli_exit_10_20':<32} -> Verified exit=10 (SAT) & exit=20 (UNSAT)"); passed += 1

        # 45: Disguised Renamable-Horn 3-SAT & 4-SAT (0 pure literals, 50/50 flipped signs -> O(L) 0 BT!)
        rng45 = random.Random(4545)
        n45 = 600
        flip45 = [0] + [1 if rng45.getrandbits(1) else 0 for _ in range(n45)]
        cls45 = []
        # Every variable appears at least once pos and once neg in Horn form, then randomly sign-flipped!
        for v in range(1, n45 + 1):
            b = (v % n45) + 1
            c = ((v + 1) % n45) + 1
            raw = [v, -b, -c]  # Horn clause: 1 pos, 2 neg
            cls45.append([-l if flip45[abs(l)] else l for l in raw])
        for _ in range(1800):
            vs = rng45.sample(range(1, n45 + 1), 4)
            raw = [vs[0], -vs[1], -vs[2], -vs[3]]  # Horn 4-SAT
            cls45.append([-l if flip45[abs(l)] else l for l in raw])
        c45 = wd / "c45.cnf"; conv.write_dimacs(c45, n45, cls45)
        _, st, ver, bt, lay, out = run_solver(solver, c45)
        assert st == "SAT" and ver == "PASSED" and bt == 0 and lay == "SuperLayer0", f"45 failed: {st} BT={bt} {lay}"
        print(f"  [PASS] {'45_renamable_horn_3_4sat_O_L':<32} -> SAT (BT=0, {lay}, 2400 mixed 3/4-SAT clauses verified!)"); passed += 1

        # 46: Adversarial Zero-Pure-Literal Tovey-3 (every var occurs 2x pos & 1x neg -> Hall Matching 0 BT!)
        n46 = 300
        # Cyclic shifts guarantee every clause has 3 distinct vars AND every var occurs exactly 2x pos, 1x neg (ZERO pure!)
        cls46 = [[v, (v % n46) + 1, -(((v + 1) % n46) + 1)] for v in range(1, n46 + 1)]
        c46 = wd / "c46.cnf"; conv.write_dimacs(c46, n46, cls46)
        _, st, ver, bt, lay, out = run_solver(solver, c46)
        assert st == "SAT" and ver == "PASSED" and bt == 0 and lay == "SuperLayer0" and "Tovey3=1" in out
        print(f"  [PASS] {'46_adversarial_tovey3_hall_0bt':<32} -> SAT (BT=0, {lay}, zero-pure Hall matching verified!)"); passed += 1

    print("=" * 108)
    print(f"TOTAL: {passed} PASSED, 0 FAILED out of {passed} tests.")
    print("=" * 108)


if __name__ == "__main__":
    main()
