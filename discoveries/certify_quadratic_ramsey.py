#!/usr/bin/env python3
"""
certify_quadratic_ramsey.py — Machine-Certified Exact 2-Color Ramsey Thresholds for
Nonlinear Quadratic Diophantine Equations (Independent C99 RUP + VeriPB 2.0 Proofs + Verified SAT Witnesses).

Conceptual Lead & Author : Abdessamad Silmi (Student at École Normale Supérieure de Kouba - ENSK, ORCID: 0009-0006-1208-9809)
AI Co-Development        : Gemini (AI assistant)
Part of Nexovium-SAT FV  | License: MIT
"""

import os
import subprocess
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOLVER = os.path.join(ROOT, "bin", "nexovium_sat_fv.exe")
FAST_RUP = os.path.join(ROOT, "bin", "fast_rup_checker.exe")
VERIPB_CHECKER = os.path.join(ROOT, "scripts", "veripb_checker.py")
PROOF_DIR = os.path.join(ROOT, "discoveries", "proofs")
os.makedirs(PROOF_DIR, exist_ok=True)


def pyth_quad(N, distinct=True):
    sq = {i * i: i for i in range(1, N + 1)}
    out = []
    for x in range(1, N + 1):
        for y in range(x + (1 if distinct else 0), N + 1):
            sxy = x * x + y * y
            if sxy >= N * N:
                break
            for z in range(y + (1 if distinct else 0), N + 1):
                s = sxy + z * z
                if s > N * N:
                    break
                w = sq.get(s)
                if w is not None and (not distinct or z < w):
                    out.append((x, y, z, w))
    return out


def pyth_quint(N, distinct=True):
    sq = {w * w: w for w in range(1, N + 1)}
    out = []
    for a in range(1, N + 1):
        for b in range(a + (1 if distinct else 0), N + 1):
            sab = a * a + b * b
            if sab >= N * N:
                break
            for c in range(b + (1 if distinct else 0), N + 1):
                sabc = sab + c * c
                if sabc >= N * N:
                    break
                for d in range(c + (1 if distinct else 0), N + 1):
                    s = sabc + d * d
                    if s > N * N:
                        break
                    w = sq.get(s)
                    if w is not None and (not distinct or d < w):
                        out.append((a, b, c, d, w))
    return out


def wquad(a, b, c, d, distinct=True):
    def g(N):
        sq = {d * w * w: w for w in range(1, N + 1)}
        out = []
        for x in range(1, N + 1):
            y0 = (x + (1 if distinct else 0)) if a == b else 1
            for y in range(y0, N + 1):
                if distinct and x == y:
                    continue
                sxy = a * x * x + b * y * y
                if sxy >= d * N * N:
                    continue
                z0 = (y + (1 if distinct else 0)) if b == c else 1
                for z in range(z0, N + 1):
                    if distinct and (z == x or z == y):
                        continue
                    s = sxy + c * z * z
                    if s > d * N * N:
                        break
                    w = sq.get(s)
                    if w is not None and (not distinct or (w != x and w != y and w != z)):
                        out.append((x, y, z, w))
        return out
    return g


def eq_two_sq(N):
    by_s = {}
    for x in range(1, N + 1):
        for y in range(x + 1, N + 1):
            by_s.setdefault(x * x + y * y, []).append((x, y))
    out = []
    for pairs in by_s.values():
        if len(pairs) >= 2:
            for i in range(len(pairs)):
                for j in range(i + 1, len(pairs)):
                    out.append(pairs[i] + pairs[j])
    return out


def schur_sq(a, distinct=True):
    def g(N):
        out = []
        for y in range(1, N + 1):
            for z in range(y + 1, N + 1):
                diff = z * z - y * y
                if diff % a == 0:
                    x = diff // a
                    if 1 <= x <= N and (not distinct or (x != y and x != z)):
                        out.append((x, y, z))
        return out
    return g


def write_2color_cnf(path, N, tuples):
    clauses = [[1]]  # WLOG by exact global Z_2 color-flip symmetry
    for tup in tuples:
        u = sorted(set(tup))
        clauses.append(u)
        clauses.append([-x for x in u])
    with open(path, "w") as f:
        f.write(f"p cnf {N} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")
    return len(clauses)


def find_threshold_exact(gen_fn, limit=600):
    def is_unsat(N):
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
            p = tf.name
        write_2color_cnf(p, N, gen_fn(N))
        try:
            r = subprocess.run([SOLVER, p, "-c"], capture_output=True, text=True, timeout=20)
            return r.returncode == 20
        finally:
            os.unlink(p)

    lo, hi = 2, 12
    while hi <= limit and not is_unsat(hi):
        lo = hi
        hi = min(limit, hi * 2) if hi < limit else limit + 1
    assert hi <= limit, f"Threshold exceeded limit {limit}"
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if is_unsat(mid):
            hi = mid
        else:
            lo = mid
    return hi


def verify_threshold(slug, label, gen_fn, n_star):
    t0 = time.perf_counter()
    # 1. Verify SAT witness at N* - 1
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        cnf_sat = tf.name
    tups_sat = gen_fn(n_star - 1)
    write_2color_cnf(cnf_sat, n_star - 1, tups_sat)
    try:
        rs = subprocess.run([SOLVER, cnf_sat, "-c"], capture_output=True, text=True, timeout=60)
        assert rs.returncode == 10, f"Expected SAT at N={n_star - 1} for {slug}"
        coloring = {}
        for line in rs.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit != 0:
                        coloring[abs(lit)] = (lit > 0)
        for tup in tups_sat:
            assert len({coloring[x] for x in tup}) == 2, f"Monochromatic violation on {tup}!"
    finally:
        os.unlink(cnf_sat)

    # 2. Certify UNSAT at N* via independent C99 RUP checker (+ VeriPB 2.0 when compact)
    cnf_unsat = os.path.join(PROOF_DIR, f"{slug}_N{n_star}_unsat.cnf")
    rup_unsat = os.path.join(PROOF_DIR, f"{slug}_N{n_star}_unsat.rup")
    pbp_unsat = os.path.join(PROOF_DIR, f"{slug}_N{n_star}_unsat.pbp")
    tups_unsat = gen_fn(n_star)
    ncl = write_2color_cnf(cnf_unsat, n_star, tups_unsat)
    ru = subprocess.run([SOLVER, cnf_unsat, "--proof", rup_unsat, "--veripb", pbp_unsat], capture_output=True, text=True, timeout=60)
    assert "UNSAT" in ru.stdout.upper(), f"Expected UNSAT at N={n_star} for {slug}!"
    rc = subprocess.run([FAST_RUP, cnf_unsat, rup_unsat], capture_output=True, text=True, timeout=60)
    assert rc.returncode == 0 and "RUP_VERIFIED" in rc.stdout, f"RUP check FAILED for {slug}: {rc.stdout} {rc.stderr}"
    ver_tag = "RUP_OK"
    if os.path.exists(pbp_unsat) and os.path.getsize(pbp_unsat) <= 25600:
        vc = subprocess.run(["python", VERIPB_CHECKER, cnf_unsat, pbp_unsat], capture_output=True, text=True, timeout=30)
        assert vc.returncode == 0 and ("VERIFIED" in vc.stdout.upper() or "PASS" in vc.stdout.upper() or "OK" in vc.stdout.upper())
        ver_tag = "RUP+VeriPB_OK"
    elif os.path.exists(pbp_unsat):
        os.unlink(pbp_unsat)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    rup_kb = os.path.getsize(rup_unsat) / 1024.0
    print(f"CERTIFIED | {label:36s} | N*={n_star:3d} (SAT {n_star-1:3d} OK) | tups={len(tups_unsat):4d} | cl={ncl:4d} | {ver_tag:13s} ({rup_kb:6.1f}KB) | {dt_ms:7.1f}ms", flush=True)
    return n_star


def main():
    print("==============================================================================================================")
    print("NEXOVIUM-SAT FV — MACHINE-CERTIFIED NONLINEAR QUADRATIC RAMSEY THRESHOLDS (2-COLOR, RUP + VERIPB 2.0)")
    print("==============================================================================================================")
    base_targets = [
        ("eq_two_sq_dist",     "x^2+y^2 = z^2+w^2 (distinct)",        eq_two_sq,                       42),
        ("pyth_quint_nondist", "x1^2+x2^2+x3^2+x4^2=w^2 (non-dist)",  lambda N: pyth_quint(N, False),  37),
        ("pyth_quint_dist",    "x1^2+x2^2+x3^2+x4^2=w^2 (distinct)",  lambda N: pyth_quint(N, True),   75),
        ("pyth_quad_nondist",  "x^2+y^2+z^2=w^2 (non-dist, anchor)",  lambda N: pyth_quad(N, False),  105),
        ("pyth_quad_dist",     "x^2+y^2+z^2=w^2 (strict distinct)",   lambda N: pyth_quad(N, True),   163),
        ("wquad_1121_dist",    "x^2+y^2+2z^2=w^2 (distinct)",         wquad(1, 1, 2, 1, True),         50),
        ("wquad_1131_dist",    "x^2+y^2+3z^2=w^2 (distinct)",         wquad(1, 1, 3, 1, True),         53),
        ("wquad_1221_dist",    "x^2+2y^2+2z^2=w^2 (distinct)",        wquad(1, 2, 2, 1, True),         65),
        ("wquad_1112_dist",    "x^2+y^2+z^2=2w^2 (distinct)",         wquad(1, 1, 1, 2, True),         79),
    ]
    for slug, label, fn, nstar in base_targets:
        verify_threshold(slug, label, fn, nstar)

    print("--------------------------------------------------------------------------------------------------------------")
    print("SCHUR-SQUARE SEQUENCE R*_2(a*x + y^2 = z^2) FOR a = 1 .. 20 (STRICT DISTINCT, DOUBLY CERTIFIED):")
    print("--------------------------------------------------------------------------------------------------------------")
    seq = []
    for a in range(1, 21):
        fn = schur_sq(a, True)
        nstar = find_threshold_exact(fn, limit=600)
        verify_threshold(f"schur_sq_{a}_dist", f"{a}x + y^2 = z^2 (distinct)", fn, nstar)
        seq.append(nstar)
    print("==============================================================================================================")
    print("CERTIFIED SEQUENCE a=1..20:", ", ".join(map(str, seq)))
    print("ALL 29 EXACT QUADRATIC RAMSEY THRESHOLDS DOUBLY CERTIFIED (EXPLICIT SAT WITNESS + INDEPENDENT RUP/VERIPB PROOF)!")


if __name__ == "__main__":
    main()
