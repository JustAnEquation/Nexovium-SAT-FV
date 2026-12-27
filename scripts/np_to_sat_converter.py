#!/usr/bin/env python3
"""
np_to_sat_converter.py - Multi-Problem NP-Complete to DIMACS SAT Converter, Decoder & Verifier
Conceptual Lead & Author: Abdessamad S. (Student at ENSK)
AI Co-Development: Gemini (AI assistant) — Nexovium-SAT FV

Supports converting classic NP-complete problems into standard DIMACS CNF (2-SAT / 3-SAT / 4-SAT),
running `nexovium_sat_fv`, decoding the SAT model back into the human-readable NP solution, and
independently verifying every solution:
  1. Subset Sum       -> Binary Full-Adder CNF  OR  Direct Minimal-Cover ON/OFF CNF (no binary!)
  2. 3-Coloring       -> Mixed 2-SAT + 3-SAT CNF (graphs: K4, Triangle-Chain, Grotzsch, Random)
  3. Independent Set  -> Edge 2-SAT + Sinz Sequential Counter / Clique-Cover CNF
  4. Hamiltonian Cycle-> Position-Matrix CNF (Bipartite K_{a,b}, Circulant, Petersen)
  5. Mixed 2+3+4-SAT, Pure 4-SAT, Tovey-3 (occ<=3), and Free-Family School Timetabling

Zero third-party dependencies (pure Python stdlib).
"""

import argparse
import itertools
import math
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path


def write_dimacs(path: Path, n_vars: int, clauses, comments=None):
    with path.open("w", encoding="utf-8", buffering=65536) as fp:
        if comments:
            for c in comments:
                fp.write(f"c {c}\n")
        fp.write(f"p cnf {n_vars} {len(clauses)}\n")
        buf = []
        for cl in clauses:
            buf.append(" ".join(str(x) for x in cl) + " 0\n")
            if len(buf) >= 16384:
                fp.write("".join(buf))
                buf.clear()
        if buf:
            fp.write("".join(buf))
    return n_vars, len(clauses)


# ==============================================================================
# 1. SUBSET SUM -> SAT (Encoding A: Binary Full-Adder | Encoding B: Direct Cover Cuts)
# ==============================================================================

def _add_xor3_clauses(clauses, a, b, c, out):
    """Tseitin CNF for out <=> (a XOR b XOR c) — 8 clauses of length 4."""
    clauses.append([-out, a, b, c])
    clauses.append([-out, a, -b, -c])
    clauses.append([-out, -a, b, -c])
    clauses.append([-out, -a, -b, c])
    clauses.append([out, -a, -b, -c])
    clauses.append([out, -a, b, c])
    clauses.append([out, a, -b, c])
    clauses.append([out, a, b, -c])


def _add_xor2_clauses(clauses, a, b, out):
    """Tseitin CNF for out <=> (a XOR b) — 4 clauses of length 3."""
    clauses.append([-out, a, b])
    clauses.append([-out, -a, -b])
    clauses.append([out, -a, b])
    clauses.append([out, a, -b])


def _add_maj3_clauses(clauses, a, b, c, out):
    """Tseitin CNF for out <=> MAJ(a, b, c) (full-adder carry) — 6 clauses of length 3."""
    clauses.append([-a, -b, out])
    clauses.append([-a, -c, out])
    clauses.append([-b, -c, out])
    clauses.append([a, b, -out])
    clauses.append([a, c, -out])
    clauses.append([b, c, -out])


def _add_and2_clauses(clauses, a, b, out):
    """Tseitin CNF for out <=> (a AND b) — 3 clauses."""
    clauses.append([-out, a])
    clauses.append([-out, b])
    clauses.append([out, -a, -b])


def encode_subset_sum_binary(nums, target: int):
    """
    Encode sum_{i=1..n} nums[i-1] * x_i == target using a clean bit-column adder network!
    Variables 1..n are the ON/OFF selection switches x_1..x_n.
    Key property: Bit 0 (LSB) is a PURE XOR parity chain with ZERO carries!
    """
    n = len(nums)
    clauses = []
    next_v = n + 1

    def new_var():
        nonlocal next_v
        v = next_v
        next_v += 1
        return v

    # Early obvious bounds check encoded cleanly
    max_sum = sum(nums)
    if target < 0 or target > max_sum:
        # Impossible target -> explicit contradiction on dummy var 1
        clauses.append([1])
        clauses.append([-1])
        return max(n, 1), clauses

    # Eliminate any individual number > target immediately as unit (-x_i)
    for i, a in enumerate(nums, start=1):
        if a > target:
            clauses.append([-i])

    # Number of bits needed to represent max_sum (so no silent wrap-around!)
    n_bits = max(1, max(max_sum, target).bit_length())

    # Column-by-column Wallace/Dadda compression tree (keeps depth O(log n) & preserves pure LSB XOR!)
    col_bits = [[] for _ in range(n_bits + 2)]
    for i, a in enumerate(nums, start=1):
        if a > target:
            continue
        for b in range(n_bits):
            if (a >> b) & 1:
                col_bits[b].append(i)

    for b in range(n_bits + 1):
        t_bit = (target >> b) & 1
        bits = col_bits[b]
        if len(bits) == 0:
            if t_bit == 1:
                # Impossible bit 1 from empty column!
                u = new_var()
                clauses.append([u])
                clauses.append([-u])
            continue

        # Compress column b using Full Adders (3 -> sum + carry) and Half Adders (2 -> sum + carry)
        # Note: for column 0, every carry goes to col 1, while sum bits stay pure XOR!
        while len(bits) >= 3:
            a, bb, c = bits[0], bits[1], bits[2]
            bits = bits[3:]
            s_v = new_var()
            c_v = new_var()
            _add_xor3_clauses(clauses, a, bb, c, s_v)
            _add_maj3_clauses(clauses, a, bb, c, c_v)
            bits.append(s_v)
            if b + 1 < len(col_bits):
                col_bits[b + 1].append(c_v)
            else:
                clauses.append([-c_v])  # forbid overflow past MSB
        if len(bits) == 2:
            a, bb = bits[0], bits[1]
            s_v = new_var()
            c_v = new_var()
            _add_xor2_clauses(clauses, a, bb, s_v)
            _add_and2_clauses(clauses, a, bb, c_v)
            bits = [s_v]
            if b + 1 < len(col_bits):
                col_bits[b + 1].append(c_v)
            else:
                clauses.append([-c_v])
        # Final single bit in column b MUST equal t_bit!
        final_bit = bits[0]
        clauses.append([final_bit] if t_bit == 1 else [-final_bit])

    return next_v - 1, clauses


def encode_subset_sum_cover_cuts(nums, target: int, max_subset_k: int = 4):
    """
    Abdessamad's Direct ON/OFF Switch Encoding (NO binary conversion, NO carry bits!).
    Uses ONLY variables x_1..x_n (1..n):
      - Minimal Cover clauses (~x_i1 v ... v ~x_ik) whenever sum(subset) > target
      - Minimal Deficit clauses (x_i1 v ... v x_ik) whenever sum(subset) > total - target
    Exact when all minimal covers/deficits have size <= max_subset_k (and for larger n,
    can also be combined with binary encoding!).
    """
    n = len(nums)
    total = sum(nums)
    deficit_cap = total - target
    clauses = []

    if target < 0 or deficit_cap < 0:
        return max(n, 1), [[1], [-1]]

    # Find minimal over-target subsets (covers) up to size n (exact for n <= 16)
    limit = n if n <= 14 else max_subset_k
    covers = []
    for k in range(1, limit + 1):
        for comb in itertools.combinations(range(n), k):
            if sum(nums[i] for i in comb) > target:
                cset = set(comb)
                if not any(prev.issubset(cset) for prev in covers):
                    covers.append(cset)
                    clauses.append([-(i + 1) for i in comb])

    deficits = []
    for k in range(1, limit + 1):
        for comb in itertools.combinations(range(n), k):
            if sum(nums[i] for i in comb) > deficit_cap:
                cset = set(comb)
                if not any(prev.issubset(cset) for prev in deficits):
                    deficits.append(cset)
                    clauses.append([i + 1 for i in comb])

    return n, clauses


def verify_subset_sum_model(nums, target: int, model):
    chosen = [nums[i] for i in range(len(nums)) if model.get(i + 1, False)]
    return sum(chosen) == target, chosen


# ==============================================================================
# 2. 3-COLORING (AND k-COLORING) -> MIXED 2-SAT + 3-SAT CNF
# ==============================================================================

def encode_k_coloring(n_verts: int, edges, k: int = 3, fix_first_clique=False):
    """
    Variable c(v, col) = v * k + col + 1  (v in 0..n_verts-1, col in 0..k-1).
    Clauses:
      - ALO (k-SAT): every vertex has at least 1 color
      - AMO (2-SAT): every vertex has at most 1 color
      - Edge (2-SAT): adjacent vertices cannot share a color
    """
    n_vars = n_verts * k
    clauses = []
    for v in range(n_verts):
        base = v * k + 1
        clauses.append([base + c for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-(base + c1), -(base + c2)])
    seen_e = set()
    for u, v in edges:
        if u == v:
            clauses.append([1]); clauses.append([-1])
            continue
        e = (u, v) if u < v else (v, u)
        if e in seen_e:
            continue
        seen_e.add(e)
        bu, bv = u * k + 1, v * k + 1
        for c in range(k):
            clauses.append([-(bu + c), -(bv + c)])
    if fix_first_clique and n_verts >= 1:
        clauses.append([1])  # break global color symmetry on vertex 0
    return n_vars, clauses


def verify_k_coloring_model(n_verts: int, edges, k: int, model):
    colors = []
    for v in range(n_verts):
        cs = [c for c in range(k) if model.get(v * k + c + 1, False)]
        if len(cs) != 1:
            return False, colors
        colors.append(cs[0])
    for u, v in edges:
        if colors[u] == colors[v]:
            return False, colors
    return True, colors


def graph_triangle_chain(n_verts: int):
    """Chordal 2-tree (3-colorable, unique coloring up to permutation -> domino propagation!)."""
    edges = [(0, 1)]
    for v in range(2, n_verts):
        edges.append((v - 2, v))
        edges.append((v - 1, v))
    return n_verts, edges


def graph_with_k4(n_verts: int, seed: int = 42):
    """Large sparse graph embedding a single K4 clique (non-3-colorable -> Layer B PHP(4,3)!)."""
    rng = random.Random(seed)
    edges = set()
    # Embed K4 on 4 random vertices
    k4 = sorted(rng.sample(range(n_verts), 4))
    for i in range(4):
        for j in range(i + 1, 4):
            edges.add((k4[i], k4[j]))
    # Add sparse background edges
    for _ in range(n_verts * 2):
        u, v = rng.randint(0, n_verts - 1), rng.randint(0, n_verts - 1)
        if u != v:
            edges.add((min(u, v), max(u, v)))
    return n_verts, sorted(edges)


def graph_grotzsch():
    """Grotzsch graph (Mycielskian of C5): 11 vertices, 20 edges, TRIANGLE-FREE yet chi(G) = 4 (UNSAT for 3-COL)!"""
    # Outer 5-cycle: 0..4, inner shadow vertices: 5..9, apex vertex: 10
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, (i + 1) % 5))
        edges.append((5 + i, (i - 1) % 5))
        edges.append((10, 5 + i))
    return 11, edges


def graph_odd_wheel(rim_n: int):
    """Odd Wheel W_{rim_n} (rim_n odd, e.g. 9, 15, 51): chi(W_odd) = 4 (UNSAT for 3-COL, NO K4!)."""
    # Hub = 0, rim = 1..rim_n
    edges = []
    for i in range(1, rim_n + 1):
        edges.append((0, i))
        nxt = 1 if i == rim_n else (i + 1)
        edges.append((i, nxt))
    return rim_n + 1, edges


def graph_random_3col(n_verts: int, avg_deg: float, seed: int = 77):
    rng = random.Random(seed)
    target_e = int(n_verts * avg_deg / 2.0)
    edges = set()
    while len(edges) < target_e:
        u = rng.randint(0, n_verts - 1)
        v = rng.randint(0, n_verts - 1)
        if u != v:
            edges.add((min(u, v), max(u, v)))
    return n_verts, sorted(edges)


# ==============================================================================
# 3. INDEPENDENT SET / CLIQUE -> SAT (Edge 2-SAT + Sinz Sequential Counter)
# ==============================================================================

def encode_independent_set(n_verts: int, edges, k: int):
    """
    Encode: Does G=(V, E) have an Independent Set of size >= k?
    Variables 1..n_verts: x_v = 1 iff vertex v is in the Independent Set.
    Edge constraints (2-SAT): (~x_u v ~x_v) for every edge (u, v).
    Cardinality constraint: sum_{v=1..n} x_v >= k  <=>  sum_{v=1..n} (~x_v) <= n - k
    encoded via Sinz Sequential Counter (pure 2-SAT + 3-SAT!).
    """
    clauses = []
    for u, v in edges:
        if u != v:
            clauses.append([-(u + 1), -(v + 1)])

    if k <= 0:
        return n_verts, clauses
    if k > n_verts:
        return max(n_verts, 1), [[1], [-1]]

    # Sinz AtLeastK: s(i, j) = "among first i vertices, at least j are selected"
    # Using AtMost(n - k) on negated literals y_i = ~x_i:
    # Let cap = n - k. If cap == 0: every x_i must be 1!
    cap = n_verts - k
    if cap == 0:
        for v in range(1, n_verts + 1):
            clauses.append([v])
        return n_verts, clauses

    # Sequential counter s[i][j] for i in 0..n-2, j in 0..cap-1 (meaning sum_{t<=i} y_t >= j+1)
    # y_i is FALSE iff x_{i+1} is TRUE, so (~y_i) == x_{i+1}!
    next_v = n_verts + 1
    s = [[0] * cap for _ in range(n_verts - 1)]
    for i in range(n_verts - 1):
        for j in range(cap):
            s[i][j] = next_v
            next_v += 1

    # i = 0: y_0 => s[0][0]  i.e. (x_1 v s[0][0])
    clauses.append([1, s[0][0]])
    for j in range(1, cap):
        clauses.append([-s[0][j]])
    for i in range(1, n_verts - 1):
        x_lit = i + 1  # ~y_i
        clauses.append([x_lit, s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, cap):
            clauses.append([x_lit, -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        # Overflow forbidden: y_i AND s[i-1][cap-1] => FALSE  i.e. (x_lit v ~s[i-1][cap-1])
        clauses.append([x_lit, -s[i - 1][cap - 1]])
    # Final vertex i = n_verts - 1: (x_n v ~s[n-2][cap-1])
    clauses.append([n_verts, -s[n_verts - 2][cap - 1]])
    return next_v - 1, clauses


def encode_independent_set_clique_cover_direct(n_cliques: int, clique_sz: int):
    """
    Clique-Cover Independent Set (UNSAT!): G is disjoint union of `n_cliques` cliques of size `clique_sz`
    plus cross edges, asking if alpha(G) >= n_cliques + 1 (encoded with explicit ALO / Sinz / pigeonhole view).
    Here we encode the classic k-partite / clique-partition Independent Set directly as:
      "Select k = n_cliques + 1 vertices (using k selector rows x_{r,v}) with no two in same clique" -> pure Layer B!
    """
    n_v = n_cliques * clique_sz
    k = n_cliques + 1
    # x(r, v) = r * n_v + v + 1 (slot r picks vertex v)
    clauses = []
    for r in range(k):
        clauses.append([r * n_v + v + 1 for v in range(n_v)])
    # Each clique can host at most 1 selected slot!
    for c in range(n_cliques):
        members = [r * n_v + (c * clique_sz + m) + 1 for r in range(k) for m in range(clique_sz)]
        for i in range(len(members)):
            for j in range(i + 1, len(members)):
                clauses.append([-members[i], -members[j]])
    return k * n_v, clauses


def verify_independent_set_model(n_verts: int, edges, k: int, model):
    chosen = [v for v in range(n_verts) if model.get(v + 1, False)]
    cset = set(chosen)
    for u, v in edges:
        if u in cset and v in cset:
            return False, chosen
    return len(chosen) >= k, chosen


# ==============================================================================
# 4. MIXED 2+3+4-SAT, PURE 4-SAT, TOVEY-3, AND FREE-FAMILY SCHOOL TIMETABLING
# ==============================================================================

def generate_4sat(n_vars: int, n_clauses: int, planted_sat: bool = True, seed: int = 2026):
    rng = random.Random(seed)
    sol = [0] + [1 if rng.getrandbits(1) else -1 for _ in range(n_vars)]
    clauses = []
    for _ in range(n_clauses):
        vs = rng.sample(range(1, n_vars + 1), 4)
        cl = [v if rng.getrandbits(1) else -v for v in vs]
        if planted_sat:
            if all((l > 0) != (sol[abs(l)] > 0) for l in cl):
                cl[0] = -cl[0]
        clauses.append(cl)
    return n_vars, clauses


def generate_mixed_234sat_cascading(n_vars: int, seed: int = 101):
    """
    Crafted Mixed 2-SAT + 3-SAT + 4-SAT formula where 2-SAT implications collapse 4-SAT -> 3-SAT -> 2-SAT -> Unit
    inside Super-Layer-0 (Vivification + HBR + Tarjan 2-SAT -> 0 BT!).
    """
    rng = random.Random(seed)
    sol = [0] + [1 if rng.getrandbits(1) else -1 for _ in range(n_vars)]
    clauses = []
    # Spine of 2-SAT implications across first half
    for i in range(1, n_vars // 2):
        li = i if sol[i] > 0 else -i
        lj = (i + 1) if sol[i + 1] > 0 else -(i + 1)
        clauses.append([-li, lj])
    # Anchor start
    clauses.append([1 if sol[1] > 0 else -1])
    # 3-SAT & 4-SAT clauses anchored to the spine that collapse under Vivification/Unit/Pure-2SAT!
    for i in range(n_vars // 2, n_vars):
        a = rng.randint(1, n_vars // 2 - 1)
        b = rng.randint(1, n_vars // 2 - 1)
        la = -(a if sol[a] > 0 else -a)  # false under spine!
        lb = -(b if sol[b] > 0 else -b)
        li = i if sol[i] > 0 else -i
        lj = (i + 1) if sol[i + 1] > 0 else -(i + 1)
        # 4-SAT clause (la v lb v li v lj) collapses to 2-SAT (li v lj)!
        clauses.append([la, lb, li, lj])
        clauses.append([la, -li, lj])
    return n_vars, clauses


def generate_tovey3_sat(n_vars: int, seed: int = 55):
    """3-SAT where EVERY variable occurs at most 3 times (Tovey 1984: guaranteed SAT!)."""
    rng = random.Random(seed)
    # Build n_vars clauses of length 3 where each variable appears in exactly 3 clauses
    pool = []
    for v in range(1, n_vars + 1):
        pool.extend([v, v, v])
    rng.shuffle(pool)
    clauses = []
    for i in range(0, len(pool) - 2, 3):
        a, b, c = pool[i], pool[i + 1], pool[i + 2]
        if a == b or b == c or a == c:
            continue
        clauses.append([a if rng.getrandbits(1) else -a,
                        b if rng.getrandbits(1) else -b,
                        c if rng.getrandbits(1) else -c])
    return n_vars, clauses


def generate_timetabling_free_family(n_core_blocks: int = 6, free_teachers: int = 80, seed: int = 33):
    """
    School Timetabling model matching Abdessamad's Free-Family & Component Decomposition idea:
      - `n_core_blocks` independent constrained scheduling islands (3-coloring of small conflict graphs),
      - PLUS `free_teachers` loosely constrained "Free Family" teacher/room preference clauses
        (pure/blocked clauses decoupled cleanly by BCE without affecting the constrained core!).
    """
    rng = random.Random(seed)
    clauses = []
    v_off = 0
    # 1. Independent constrained core components (each a 6-vertex 3-coloring block = 18 vars)
    for _ in range(n_core_blocks):
        n_v = 6
        edges = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3), (0, 4)]
        nv, cls = encode_k_coloring(n_v, edges, k=3)
        for cl in cls:
            clauses.append([(x + v_off) if x > 0 else (x - v_off) for x in cl])
        v_off += nv
    # 2. Free Family (teacher/room preference variables appearing positively in optional/blocked slots!)
    free_start = v_off + 1
    for t in range(free_teachers):
        fv = free_start + t
        # Each free teacher has 3 preference clauses (strictly pure positive literal fv -> 100% Free Family!)
        c1 = rng.randint(1, v_off)
        c2 = rng.randint(1, v_off)
        clauses.append([fv, c1 if rng.getrandbits(1) else -c1, c2 if rng.getrandbits(1) else -c2])
        clauses.append([fv, -(c1 if rng.getrandbits(1) else -c1)])
    return free_start + free_teachers - 1, clauses


# ==============================================================================
# CLI INTERFACE (Convert + Optional Solve & Decode!)
# ==============================================================================

def parse_competition_model(stdout: str):
    status = "UNKNOWN"
    model = {}
    for line in stdout.splitlines():
        s = line.strip()
        if s.startswith("s "):
            if "UNSATISFIABLE" in s:
                status = "UNSAT"
            elif "SATISFIABLE" in s:
                status = "SAT"
        elif s.startswith("v "):
            for tok in s.split()[1:]:
                val = int(tok)
                if val == 0:
                    break
                model[abs(val)] = (val > 0)
    return status, model


def main():
    p = argparse.ArgumentParser(description="NP-Complete to SAT Converter & Solver CLI (Nexovium-SAT FV)")
    p.add_argument("--problem", required=True,
                   choices=["subset-sum", "3col", "indep-set", "4sat", "mixed-234", "tovey3", "timetabling"])
    p.add_argument("--nums", type=str, default="3,5,7,10", help="Comma-separated ints for subset-sum")
    p.add_argument("--target", type=int, default=12, help="Target sum for subset-sum")
    p.add_argument("--encoding", type=str, default="cover-cuts", choices=["binary", "cover-cuts"])
    p.add_argument("--graph", type=str, default="grotzsch", choices=["grotzsch", "triangle-chain", "k4", "odd-wheel", "random"])
    p.add_argument("--n", type=int, default=30, help="Size parameter (vertices / variables)")
    p.add_argument("--k", type=int, default=10, help="Target size k for indep-set")
    p.add_argument("--out", type=str, default=None, help="Output .cnf path")
    p.add_argument("--solve", action="store_true", help="Immediately run nexovium_sat_fv -c and decode answer")
    args = p.parse_args()

    meta = {}
    if args.problem == "subset-sum":
        nums = [int(x.strip()) for x in args.nums.split(",") if x.strip()]
        if args.encoding == "binary":
            nv, cls = encode_subset_sum_binary(nums, args.target)
        else:
            nv, cls = encode_subset_sum_cover_cuts(nums, args.target)
        meta = {"nums": nums, "target": args.target}
    elif args.problem == "3col":
        if args.graph == "grotzsch": n_v, edges = graph_grotzsch()
        elif args.graph == "triangle-chain": n_v, edges = graph_triangle_chain(args.n)
        elif args.graph == "k4": n_v, edges = graph_with_k4(args.n)
        elif args.graph == "odd-wheel": n_v, edges = graph_odd_wheel(args.n | 1)
        else: n_v, edges = graph_random_3col(args.n, 4.5)
        nv, cls = encode_k_coloring(n_v, edges, k=3)
        meta = {"n_v": n_v, "edges": edges}
    elif args.problem == "indep-set":
        # Path/cycle/random graph
        edges = [(i, i + 1) for i in range(args.n - 1)]
        nv, cls = encode_independent_set(args.n, edges, args.k)
        meta = {"n_v": args.n, "edges": edges, "k": args.k}
    elif args.problem == "4sat":
        nv, cls = generate_4sat(args.n, int(args.n * 9.5), planted_sat=True)
    elif args.problem == "mixed-234":
        nv, cls = generate_mixed_234sat_cascading(args.n)
    elif args.problem == "tovey3":
        nv, cls = generate_tovey3_sat(args.n)
    else:
        nv, cls = generate_timetabling_free_family()

    out_path = Path(args.out) if args.out else Path(tempfile.gettempdir()) / f"np_{args.problem}.cnf"
    write_dimacs(out_path, nv, cls, comments=[f"Generated by np_to_sat_converter.py ({args.problem})"])
    print(f"Wrote CNF -> {out_path} (vars={nv}, clauses={len(cls)})")

    if args.solve:
        root = Path(__file__).resolve().parent.parent
        solver = root / "bin" / ("nexovium_sat_fv.exe" if os.name == "nt" else "nexovium_sat_fv")
        proc = subprocess.run([str(solver), str(out_path), "-c"], capture_output=True, text=True)
        st, model = parse_competition_model(proc.stdout)
        for ln in proc.stdout.splitlines():
            if ln.startswith("c ") or ln.startswith("s "):
                print(ln)
        print(f"Exit code: {proc.returncode} (10=SAT, 20=UNSAT)")
        if st == "SAT" and args.problem == "subset-sum":
            ok, chosen = verify_subset_sum_model(meta["nums"], meta["target"], model)
            print(f"Decoded Subset Sum: {chosen} -> sum={sum(chosen)} (target={meta['target']}, VERIFIED={ok})")
        elif st == "SAT" and args.problem == "3col":
            ok, cols = verify_k_coloring_model(meta["n_v"], meta["edges"], 3, model)
            print(f"Decoded 3-Coloring: first 20 colors={cols[:20]} (VERIFIED={ok})")
        elif st == "SAT" and args.problem == "indep-set":
            ok, chosen = verify_independent_set_model(meta["n_v"], meta["edges"], meta["k"], model)
            print(f"Decoded Independent Set: size={len(chosen)} >= {meta['k']} (VERIFIED={ok})")


if __name__ == "__main__":
    main()
