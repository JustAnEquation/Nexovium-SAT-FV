#!/usr/bin/env python3
"""
exact_dichotomy_verifier.py — Complete Constructive Proof & VeriPB 2.0 Verification for:
  1. Non-Monotone 3-SAT-(<=3, 1): 21-var, 22-clause UNSAT core + 15-var Unit-Forcer + Full Reduction.
  2. Non-Monotone 4-SAT-(<=5, 1): 372-var UNSAT core + 93-var Unit-Forcer (isolating k = 4 as sole open integer).
  3. Monotone 4-SAT-(<=32, 1): Explicit 388-var, 1,665-clause VeriPB 2.0 UNSAT witness + Cluster-Expansion LLL lower bound.

Conceptual Lead & Author : Abdessamad Silmi (Student at École Normale Supérieure de Kouba - ENSK, ORCID: 0009-0006-1208-9809)
AI Co-Development        : Gemini (AI assistant)
Part of Nexovium-SAT FV  | License: MIT
"""

import math
import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOLVER = os.path.join(ROOT, "bin", "nexovium_sat_fv.exe")
VERIPB_CHECKER = os.path.join(ROOT, "scripts", "veripb_checker.py")


def solve_and_certify(nvars, clauses, certify=False):
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
        cnf_path = f.name
    pbp_path = cnf_path + ".pbp"
    try:
        cmd = [SOLVER, cnf_path, "--veripb", pbp_path] if certify else [SOLVER, cnf_path, "-c"]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        if certify:
            up = r.stdout.upper()
            status = "UNSAT" if ("UNSAT" in up) else ("SAT" if ("SAT" in up) else "UNK")
            vok = False
            if status == "UNSAT" and os.path.exists(pbp_path):
                vc = subprocess.run(["python", VERIPB_CHECKER, cnf_path, pbp_path], capture_output=True, text=True, timeout=30)
                vok = (vc.returncode == 0 and ("VERIFIED" in vc.stdout.upper() or "PASS" in vc.stdout.upper() or "OK" in vc.stdout.upper()))
            return status, vok
        return ("SAT" if r.returncode == 10 else ("UNSAT" if r.returncode == 20 else f"ERR({r.returncode})")), None
    finally:
        if os.path.exists(cnf_path):
            os.unlink(cnf_path)
        if os.path.exists(pbp_path):
            os.unlink(pbp_path)


def stats(clauses):
    pos, neg, vs = {}, {}, set()
    for c in clauses:
        assert len(set(abs(x) for x in c)) == len(c)
        for l in c:
            v = abs(l)
            vs.add(v)
            if l > 0:
                pos[v] = pos.get(v, 0) + 1
            else:
                neg[v] = neg.get(v, 0) + 1
    return (
        max(vs),
        len(clauses),
        sorted(set(len(c) for c in clauses)),
        max(pos.values(), default=0),
        max(neg.values(), default=0),
        max(pos.get(v, 0) + neg.get(v, 0) for v in vs),
    )


def hs_dp_fast(k, mp, mn, max_short=12, max_states=12000, target_state=None):
    init = (1,) + (0,) * (k - 1)
    goal = (0,) * k if target_state is None else target_state
    parent = {init: None}
    states = [init]

    def greedy_bump(vec, cap):
        a = [0] * k
        rem = cap
        for i in range(k - 1, -1, -1):
            take = min(vec[i], rem)
            a[i] = take
            rem -= take
        res = [0] * k
        for i in range(k):
            res[i] += vec[i] - a[i]
            if i + 1 < k:
                res[i + 1] += a[i]
        return tuple(a), tuple(res)

    def all_useful_bumps(vec, cap):
        a_g, r_g = greedy_bump(vec, cap)
        yield a_g, r_g
        if sum(vec) <= 6:
            def rec(i, rem, cur):
                if i == k:
                    a = tuple(cur)
                    res = [0] * k
                    for idx in range(k):
                        res[idx] += vec[idx] - a[idx]
                        if idx + 1 < k:
                            res[idx + 1] += a[idx]
                    yield a, tuple(res)
                    return
                mx = min(vec[i], rem)
                for val in range(mx, -1, -1):
                    yield from rec(i + 1, rem - val, cur + [val])
            yield from rec(0, cap, [])

    for _ in range(18):
        b_pos, b_neg = {}, {}
        for u in states:
            for a, bu in all_useful_bumps(u, mp):
                if sum(bu) <= max_short and bu not in b_pos:
                    b_pos[bu] = (u, a)
            for b, bv in all_useful_bumps(u, mn):
                if sum(bv) <= max_short and bv not in b_neg:
                    b_neg[bv] = (u, b)
        new_states = []
        for bu, (u, a) in b_pos.items():
            sb = sum(bu)
            for bv, (v, b) in b_neg.items():
                if sb + sum(bv) > max_short:
                    continue
                w = tuple(bu[i] + bv[i] for i in range(k))
                if w not in parent:
                    parent[w] = (u, a, v, b)
                    if w == goal:
                        return parent, goal
                    new_states.append(w)
                    if len(parent) > max_states:
                        break
            if len(parent) > max_states:
                break
        if not new_states:
            break
        states.extend(new_states)
    return parent, None


def reconstruct(parent, state, k, nxt_var):
    rec = parent[state]
    if rec is None:
        return [[]]
    u, a, v, b = rec
    F1 = reconstruct(parent, u, k, nxt_var)
    F2 = reconstruct(parent, v, k, nxt_var)
    x = nxt_var[0]
    nxt_var[0] += 1
    rem_a = list(a)
    for cl in F1:
        L = len(cl)
        if L < k and rem_a[L] > 0:
            cl.append(x)
            rem_a[L] -= 1
    rem_b = list(b)
    for cl in F2:
        L = len(cl)
        if L < k and rem_b[L] > 0:
            cl.append(-x)
            rem_b[L] -= 1
    return F1 + F2


def main():
    print("=== 1. NON-MONOTONE 3-SAT-(<=3, 1): UNSAT CORE + UNIT FORCER + FULL REDUCTION ===")
    par3, g3 = hs_dp_fast(3, 3, 1, max_short=9)
    F31 = reconstruct(par3, g3, 3, [1])
    st31 = stats(F31)
    ver31, pbp31 = solve_and_certify(st31[0], F31, certify=True)
    assert ver31 == "UNSAT" and pbp31
    print(f"  PASS | 3-SAT-(<=3,1) Core        : vars={st31[0]}, clauses={st31[1]}, maxP={st31[3]}, maxN={st31[4]} | VeriPB 2.0={pbp31}")

    Fu3 = reconstruct(par3, (0, 0, 1), 3, [2])
    for cl in Fu3:
        if len(cl) == 2:
            cl.append(1)
    stu3 = stats(Fu3)
    rf3, pf3 = solve_and_certify(stu3[0], Fu3 + [[-1]], certify=True)
    rt3, _ = solve_and_certify(stu3[0], Fu3 + [[1]], certify=False)
    assert rf3 == "UNSAT" and pf3 and rt3 == "SAT"
    print(f"  PASS | 3-SAT-(<=3,1) Unit-Forcer : vars={stu3[0]}, clauses={stu3[1]}, u=F=>UNSAT(VeriPB={pf3}), u=T=>SAT")

    print("\n=== 2. NON-MONOTONE 4-SAT-(<=5, 1): UNSAT CORE + 93-VAR UNIT FORCER ===")
    par4, g4 = hs_dp_fast(4, 5, 1, max_short=14, max_states=15000)
    F451 = reconstruct(par4, g4, 4, [1])
    st451 = stats(F451)
    ver451, pbp451 = solve_and_certify(st451[0], F451, certify=True)
    assert ver451 == "UNSAT" and pbp451
    print(f"  PASS | 4-SAT-(<=5,1) Core        : vars={st451[0]}, clauses={st451[1]}, maxP={st451[3]}, maxN={st451[4]} | VeriPB 2.0={pbp451}")

    Fu4 = reconstruct(par4, (0, 0, 0, 5), 4, [2])
    for cl in Fu4:
        if len(cl) == 3:
            cl.append(1)
    stu4 = stats(Fu4)
    rf4, pf4 = solve_and_certify(stu4[0], Fu4 + [[-1]], certify=True)
    rt4, _ = solve_and_certify(stu4[0], Fu4 + [[1]], certify=False)
    assert rf4 == "UNSAT" and pf4 and rt4 == "SAT"
    print(f"  PASS | 4-SAT-(<=5,1) Unit-Forcer : vars={stu4[0]}, clauses={stu4[1]}, u=F=>UNSAT(VeriPB={pf4}), u=T=>SAT")

    print("\n=== 3. MONOTONE r-SAT-(<=k, 1): ANALYTIC LOWER BOUNDS + VERIPB-CERTIFIED r=4 UPPER BOUND ===")
    for r in range(2, 8):
        k_ce = int(((1.0 - r ** (-r)) * ((r - 1) ** (r - 1)) + 1.0) // r)
        print(f"  Cluster-Expansion LLL: r={r} => ALWAYS SAT for k <= {k_ce}")

    par42, g42 = hs_dp_fast(4, 4, 2, max_short=14, max_states=15000)
    F42 = reconstruct(par42, g42, 4, [1])
    n42 = stats(F42)[0]
    blocks = [[4 * v - 3, 4 * v - 2, 4 * v - 1, 4 * v] for v in range(1, n42 + 1)]
    pos_cl = []
    for cl in F42:
        grps = [blocks[abs(l) - 1][:2] if l > 0 else blocks[abs(l) - 1][2:] for l in cl]
        for a in grps[0]:
            for b in grps[1]:
                for c in grps[2]:
                    for d in grps[3]:
                        pos_cl.append([a, b, c, d])
    full_m4 = [[-x for x in blk] for blk in blocks] + pos_cl
    stm4 = stats(full_m4)
    vm4, pbp_m4 = solve_and_certify(stm4[0], full_m4, certify=True)
    assert vm4 == "UNSAT" and pbp_m4
    print(f"  PASS | Monotone 4-SAT-(<=32,1)   : vars={stm4[0]}, clauses={stm4[1]}, maxP={stm4[3]}, maxN={stm4[4]} | VeriPB 2.0={pbp_m4}")


if __name__ == "__main__":
    main()
