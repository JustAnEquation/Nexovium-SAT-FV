#!/usr/bin/env python3
"""
veripb_checker.py - Independent Pure-Python VeriPB 2.0 Proof Kernel Verifier

Strictly verifies pseudo-Boolean proofs in official VeriPB 2.0 syntax (.pbp)
against an original DIMACS CNF formula:
  - Header: `pseudo-Boolean proof version 2.0` and `f <num_orig_clauses>`
  - `pol <RPN>` : Cutting-Planes derivations (+, *, d, s, literal axioms, ID refs)
  - `rup <PB> ;`: Reverse Unit Propagation (general PB bounds propagation!)
  - `red <PB> ; <witness>`: Redundance-Based Strengthening (full witness substitution
                            verification across F U DB U {C}, covering BOTH
                            Extended Resolution AND Automorphism Symmetry Breaking!)
  - Footer: `output NONE`, `conclusion UNSAT : <id>` (verified 0 >= k, k >= 1),
            `end pseudo-Boolean proof`.

Zero external dependencies (100% Python 3 stdlib).
"""

import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# Normalized PB constraint: sum_{lit -> coeff > 0} coeff * lit >= rhs
# Literal representation: signed int (+v for x_v, -v for ~x_v), v >= 1.
class PBConstraint:
    __slots__ = ("terms", "rhs", "sig")

    def __init__(self, terms: Dict[int, int], rhs: int):
        self.terms = terms
        self.rhs = rhs
        self.sig: Optional[Tuple] = None

    def signature(self) -> Tuple:
        if self.sig is None:
            self.sig = (self.rhs, tuple(sorted(self.terms.items())))
        return self.sig

    def is_trivial(self) -> bool:
        return self.rhs <= 0

    def is_contradiction(self) -> bool:
        return self.rhs > 0 and sum(self.terms.values()) < self.rhs

    def negate(self) -> "PBConstraint":
        # ~(sum c_i * l_i >= rhs)  <=>  sum c_i * ~l_i >= sum(c_i) - rhs + 1
        total = sum(self.terms.values())
        nterms = {-l: c for l, c in self.terms.items()}
        nrhs = total - self.rhs + 1
        return normalize_pb(nterms, nrhs)


def normalize_pb(raw_terms: Dict[int, int], rhs: int) -> PBConstraint:
    """Normalize a PB constraint so all coefficients are strictly positive and no var & ~var coexist."""
    by_var: Dict[int, int] = {}
    adj_rhs = rhs
    for lit, coeff in raw_terms.items():
        if coeff == 0:
            continue
        v = abs(lit)
        if coeff < 0:
            # -c * lit = c * (~lit) - c => rhs += c
            lit = -lit
            coeff = -coeff
            adj_rhs += coeff
        # Accumulate signed weight on variable v: positive => +v, negative => -v
        if lit > 0:
            by_var[v] = by_var.get(v, 0) + coeff
        else:
            # coeff * ~v = coeff * (1 - v) = -coeff * v + coeff
            by_var[v] = by_var.get(v, 0) - coeff
            adj_rhs -= coeff

    # Convert back from signed-x_v form (sum w_v * x_v >= adj_rhs) to positive-literal form
    terms: Dict[int, int] = {}
    final_rhs = adj_rhs
    for v, w in by_var.items():
        if w > 0:
            terms[v] = w
        elif w < 0:
            # -c * x_v = c * (~x_v) - c => final_rhs += c
            c = -w
            terms[-v] = c
            final_rhs += c

    if final_rhs <= 0:
        return PBConstraint({}, 0)
    return PBConstraint(terms, final_rhs)


def pb_add(a: PBConstraint, b: PBConstraint) -> PBConstraint:
    # Fast direct normalized addition canceling opposite literals
    terms = dict(a.terms)
    rhs = a.rhs + b.rhs
    for l, c in b.terms.items():
        if -l in terms:
            oc = terms[-l]
            if oc > c:
                terms[-l] = oc - c
                rhs -= c
            elif oc < c:
                del terms[-l]
                terms[l] = c - oc
                rhs -= oc
            else:
                del terms[-l]
                rhs -= c
        else:
            terms[l] = terms.get(l, 0) + c
    if rhs <= 0:
        return PBConstraint({}, 0)
    return PBConstraint(terms, rhs)


def pb_mul(a: PBConstraint, k: int) -> PBConstraint:
    if k <= 0:
        raise ValueError(f"Non-positive multiplier in pol: {k}")
    if a.rhs <= 0 and not a.terms:
        return PBConstraint({}, 0)
    return PBConstraint({l: c * k for l, c in a.terms.items()}, a.rhs * k)


def pb_div(a: PBConstraint, d: int) -> PBConstraint:
    if d <= 0:
        raise ValueError(f"Non-positive divisor in pol: {d}")
    if a.rhs <= 0:
        return PBConstraint({}, 0)
    nterms = {l: (c + d - 1) // d for l, c in a.terms.items()}
    nrhs = (a.rhs + d - 1) // d
    return PBConstraint(nterms, nrhs)


def pb_sat(a: PBConstraint) -> PBConstraint:
    if a.rhs <= 0:
        return PBConstraint({}, 0)
    rhs = a.rhs
    nterms = {l: (c if c < rhs else rhs) for l, c in a.terms.items()}
    return PBConstraint(nterms, rhs)


def parse_lit_token(tok: str) -> int:
    if tok.startswith("~x"):
        return -int(tok[2:])
    if tok.startswith("x"):
        return int(tok[1:])
    raise ValueError(f"Invalid PB literal token: {tok!r}")


def parse_pb_constraint(tokens: List[str]) -> PBConstraint:
    """Parse `<c1> <l1> <c2> <l2> ... >= <rhs>` (with optional trailing `;` stripped)."""
    if ">=" not in tokens:
        raise ValueError(f"Missing '>=' in PB constraint: {' '.join(tokens)}")
    ge_idx = tokens.index(">=")
    if ge_idx + 1 >= len(tokens):
        raise ValueError(f"Missing RHS in PB constraint: {' '.join(tokens)}")
    rhs = int(tokens[ge_idx + 1])
    lhs = tokens[:ge_idx]
    if len(lhs) % 2 != 0:
        raise ValueError(f"Odd number of LHS tokens in PB constraint: {' '.join(tokens)}")
    raw: Dict[int, int] = {}
    for i in range(0, len(lhs), 2):
        c = int(lhs[i])
        lit = parse_lit_token(lhs[i + 1])
        raw[lit] = raw.get(lit, 0) + c
    return normalize_pb(raw, rhs)


def parse_witness(tokens: List[str]) -> Dict[int, Tuple[str, int]]:
    """
    Parse VeriPB witness substitution:
      `x1 -> 0`, `x1 -> 1`, `x1 -> x2`, `x1 -> ~x2`, or space-separated `x1 0` pairs.
    Returns dict: var_int -> ('const', 0|1) or ('lit', signed_lit).
    """
    w: Dict[int, Tuple[str, int]] = {}
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok == ";":
            i += 1
            continue
        lhs_lit = parse_lit_token(tok)
        v = abs(lhs_lit)
        lhs_neg = lhs_lit < 0
        if i + 1 < n and tokens[i + 1] == "->":
            if i + 2 >= n:
                raise ValueError("Truncated witness after '->'")
            rhs_tok = tokens[i + 2]
            i += 3
        else:
            if i + 1 >= n:
                raise ValueError(f"Truncated witness after {tok}")
            rhs_tok = tokens[i + 1]
            i += 2

        if rhs_tok in ("0", "1"):
            val = int(rhs_tok)
            if lhs_neg:
                val = 1 - val
            w[v] = ("const", val)
        else:
            rlit = parse_lit_token(rhs_tok)
            if lhs_neg:
                rlit = -rlit
            w[v] = ("lit", rlit)
    return w


def apply_witness(c: PBConstraint, witness: Dict[int, Tuple[str, int]]) -> PBConstraint:
    if c.rhs <= 0:
        return c
    raw: Dict[int, int] = {}
    rhs = c.rhs
    for l, coeff in c.terms.items():
        v = abs(l)
        if v not in witness:
            raw[l] = raw.get(l, 0) + coeff
            continue
        kind, val = witness[v]
        if kind == "const":
            # Evaluate literal l under x_v = val
            lit_val = val if l > 0 else (1 - val)
            if lit_val == 1:
                rhs -= coeff
        else:
            # Literal substitution x_v -> val (signed lit)
            mlit = val if l > 0 else -val
            raw[mlit] = raw.get(mlit, 0) + coeff
    return normalize_pb(raw, rhs)


def load_dimacs_as_pb(cnf_path: Path) -> Tuple[int, List[PBConstraint]]:
    n_vars = 0
    clauses: List[PBConstraint] = []
    cur: List[int] = []
    with cnf_path.open("r", encoding="utf-8", errors="ignore") as fp:
        for raw_line in fp:
            line = raw_line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("%"):
                break
            if line.startswith("p"):
                parts = line.split()
                if len(parts) >= 3:
                    n_vars = int(parts[2])
                continue
            for tok in line.split():
                if tok == "%":
                    cur = []
                    break
                lit = int(tok)
                if lit == 0:
                    raw: Dict[int, int] = {}
                    for l in cur:
                        raw[l] = raw.get(l, 0) + 1
                        if abs(l) > n_vars:
                            n_vars = abs(l)
                    clauses.append(normalize_pb(raw, 1))
                    cur = []
                else:
                    cur.append(lit)
            else:
                continue
            break
    if cur:
        raw = {}
        for l in cur:
            raw[l] = raw.get(l, 0) + 1
            if abs(l) > n_vars:
                n_vars = abs(l)
        clauses.append(normalize_pb(raw, 1))
    return n_vars, clauses


class PBDatabase:
    """Indexed PB constraint database supporting exact PB unit/bounds propagation."""

    def __init__(self):
        self.db: Dict[int, PBConstraint] = {}
        self.sig_set = set()
        self.occ: Dict[int, List[int]] = {}       # var -> list of constraint IDs containing +var or -var
        self.unit_cids: List[int] = []            # constraints with <= 1 terms or immediate forcing
        self.base_val: Dict[int, int] = {}        # persistent Level-0 fixed assignments from DB units
        self.base_conflict: bool = False
        self.next_id: int = 1

    def add(self, c: PBConstraint) -> int:
        cid = self.next_id
        self.next_id += 1
        self.db[cid] = c
        if c.is_trivial():
            return cid
        self.sig_set.add(c.signature())
        if c.is_contradiction():
            self.base_conflict = True
            return cid
        for l in c.terms:
            v = abs(l)
            if v not in self.occ:
                self.occ[v] = [cid]
            else:
                self.occ[v].append(cid)
        if not self.base_conflict:
            if self._propagate_into(self.base_val, [cid]):
                self.base_conflict = True
        return cid

    def _eval_and_force(self, c: PBConstraint, assign: Dict[int, int], queue: List[int]) -> bool:
        """Check constraint c under partial assignment `assign`; push forced vars onto `queue`.
        Returns True on conflict (slack < 0)."""
        if c.rhs <= 0:
            return False
        max_lhs = 0
        max_un = 0
        for l, coeff in c.terms.items():
            v = abs(l)
            av = assign.get(v, 0)
            if av == 0:
                max_lhs += coeff
                if coeff > max_un:
                    max_un = coeff
            elif (l > 0 and av == 1) or (l < 0 and av == -1):
                max_lhs += coeff
        slack = max_lhs - c.rhs
        if slack < 0:
            return True
        if max_un > slack:
            for l, coeff in c.terms.items():
                if coeff > slack:
                    v = abs(l)
                    if assign.get(v, 0) == 0:
                        assign[v] = 1 if l > 0 else -1
                        queue.append(v)
        return False

    def _propagate_into(self, assign: Dict[int, int], init_cids: List[int]) -> bool:
        queue: List[int] = []
        for cid in init_cids:
            if self._eval_and_force(self.db[cid], assign, queue):
                return True
        return self._drain_queue(assign, queue)

    def _drain_queue(self, assign: Dict[int, int], queue: List[int], extra_c: Optional[PBConstraint] = None) -> bool:
        qi = 0
        if extra_c is not None:
            if self._eval_and_force(extra_c, assign, queue):
                return True
        while qi < len(queue):
            v = queue[qi]
            qi += 1
            for cid in self.occ.get(v, ()):
                if self._eval_and_force(self.db[cid], assign, queue):
                    return True
            if extra_c is not None:
                if self._eval_and_force(extra_c, assign, queue):
                    return True
        return False

    def check_rup(self, c: PBConstraint, base_override: Optional[Dict[int, int]] = None) -> Tuple[bool, Dict[int, int]]:
        """Check whether c is RUP-implied by DB (plus optional base_override).
        Returns (is_rup, resulting_assignment_after_assuming_not_c)."""
        if self.base_conflict or c.is_trivial():
            return True, {}
        assign = dict(self.base_val) if base_override is None else dict(base_override)
        neg_c = c.negate()
        if neg_c.is_contradiction():
            return True, assign
        queue: List[int] = []
        if self._eval_and_force(neg_c, assign, queue):
            return True, assign
        # Special fast path for clauses: neg_c directly assigns all literals!
        confl = self._drain_queue(assign, queue, extra_c=(None if len(neg_c.terms) <= 1 else neg_c))
        return confl, assign

    def check_red(self, c: PBConstraint, witness: Dict[int, Tuple[str, int]]) -> Tuple[bool, str]:
        """Exact VeriPB 2.0 redundance-based strengthening check:
        Verify that for every D in DB U {C}, D|_omega is RUP-implied by DB U {~C}."""
        if self.base_conflict or c.is_trivial():
            return True, "trivial"
        is_rup, assign_nc = self.check_rup(c)
        if is_rup:
            return True, "rup"

        neg_c = c.negate()
        # Collect only constraints whose variables intersect witness domain (others are unchanged => already in DB!)
        w_vars = set(witness.keys())
        affected_cids = set()
        for v in w_vars:
            for cid in self.occ.get(v, ()):
                affected_cids.add(cid)

        # Check C|_omega first, then every affected D in DB
        to_check: List[Tuple[str, PBConstraint]] = [("C", apply_witness(c, witness))]
        for cid in affected_cids:
            d = self.db[cid]
            dw = apply_witness(d, witness)
            if dw.is_trivial() or dw.signature() in self.sig_set:
                continue
            to_check.append((f"id:{cid}", dw))

        for label, target in to_check:
            if target.is_trivial() or target.signature() in self.sig_set:
                continue
            # Check if target is already satisfied by assign_nc, or RUP under DB U {~C}
            sat_sum = 0
            for l, coeff in target.terms.items():
                av = assign_nc.get(abs(l), 0)
                if (l > 0 and av == 1) or (l < 0 and av == -1):
                    sat_sum += coeff
            if sat_sum >= target.rhs:
                continue
            # Run full RUP check on target starting from assign_nc (with neg_c active too!)
            assign2 = dict(assign_nc)
            neg_t = target.negate()
            q2: List[int] = []
            confl = self._eval_and_force(neg_t, assign2, q2)
            if not confl:
                confl = self._eval_and_force(neg_c, assign2, q2)
            if not confl:
                confl = self._drain_queue(assign2, q2, extra_c=neg_c)
            if not confl:
                return False, f"red witness failed on {label} -> {target.terms} >= {target.rhs}"
        return True, "ok"


def verify_veripb(cnf_path: Path, pbp_path: Path) -> Dict:
    t0 = time.perf_counter()
    n_vars, orig_clauses = load_dimacs_as_pb(cnf_path)
    pbd = PBDatabase()
    for cl in orig_clauses:
        pbd.add(cl)

    stats = {"pol": 0, "rup": 0, "red": 0}
    saw_header = False
    saw_f = False
    saw_output = False
    saw_conclusion = False
    saw_end = False
    contra_id = -1

    with pbp_path.open("r", encoding="utf-8", errors="ignore") as fp:
        for line_no, raw_line in enumerate(fp, start=1):
            line = raw_line.strip()
            if not line or line.startswith("*"):
                continue
            if not saw_header:
                if line != "pseudo-Boolean proof version 2.0":
                    return {"valid": False, "detail": f"Line {line_no}: invalid VeriPB 2.0 header {line!r}"}
                saw_header = True
                continue
            if not saw_f:
                parts = line.split()
                if parts[0] != "f" or len(parts) < 2 or int(parts[1]) != len(orig_clauses):
                    return {
                        "valid": False,
                        "detail": f"Line {line_no}: expected 'f {len(orig_clauses)}', got {line!r}",
                    }
                saw_f = True
                continue

            if line == "output NONE":
                saw_output = True
                continue
            if line.startswith("conclusion UNSAT"):
                parts = line.replace(":", " : ").split()
                if ":" in parts:
                    idx = parts.index(":")
                    if idx + 1 < len(parts):
                        contra_id = int(parts[idx + 1])
                saw_conclusion = True
                continue
            if line == "end pseudo-Boolean proof":
                saw_end = True
                break

            parts = line.split()
            cmd = parts[0]
            try:
                if cmd == "pol" or cmd == "p":
                    # RPN Cutting-Planes evaluator with 1-token lookahead for scalars (* and d)
                    toks = [t for t in parts[1:] if t != ";"]
                    stk2: List[PBConstraint] = []
                    ti = 0
                    while ti < len(toks):
                        tok = toks[ti]
                        if tok == "+":
                            b = stk2.pop()
                            a = stk2.pop()
                            stk2.append(pb_add(a, b))
                            ti += 1
                        elif tok == "s":
                            a = stk2.pop()
                            stk2.append(pb_sat(a))
                            ti += 1
                        elif tok.startswith("x") or tok.startswith("~x"):
                            lit = parse_lit_token(tok)
                            stk2.append(PBConstraint({lit: 1}, 0))
                            ti += 1
                        elif ti + 1 < len(toks) and toks[ti + 1] in ("*", "d"):
                            val = int(tok)
                            op = toks[ti + 1]
                            a = stk2.pop()
                            stk2.append(pb_mul(a, val) if op == "*" else pb_div(a, val))
                            ti += 2
                        else:
                            cid = int(tok)
                            if cid not in pbd.db:
                                raise ValueError(f"Unknown constraint ID {cid}")
                            stk2.append(pbd.db[cid])
                            ti += 1
                    if len(stk2) != 1:
                        raise ValueError(f"pol stack ended with {len(stk2)} items (expected 1)")
                    pbd.add(stk2[0])
                    stats["pol"] += 1

                elif cmd == "rup" or cmd == "u":
                    # Strip trailing ';'
                    ctoks = [t for t in parts[1:] if t != ";"]
                    c = parse_pb_constraint(ctoks)
                    ok, _ = pbd.check_rup(c)
                    if not ok:
                        return {"valid": False, "detail": f"Line {line_no}: RUP check failed for {line!r}"}
                    pbd.add(c)
                    stats["rup"] += 1

                elif cmd == "red":
                    # Split at first ';' into constraint and witness
                    body = line[len(cmd):].strip()
                    if ";" in body:
                        c_part, w_part = body.split(";", 1)
                    else:
                        c_part, w_part = body, ""
                    c = parse_pb_constraint(c_part.split())
                    witness = parse_witness(w_part.split())
                    ok, msg = pbd.check_red(c, witness)
                    if not ok:
                        return {"valid": False, "detail": f"Line {line_no}: {msg}"}
                    pbd.add(c)
                    stats["red"] += 1

                elif cmd in ("del", "d"):
                    continue
                else:
                    return {"valid": False, "detail": f"Line {line_no}: unsupported VeriPB command {cmd!r}"}

            except Exception as exc:
                return {"valid": False, "detail": f"Line {line_no}: {exc}"}

    if not (saw_header and saw_f and saw_output and saw_conclusion and saw_end):
        return {
            "valid": False,
            "detail": f"Incomplete VeriPB 2.0 proof (hdr={saw_header}, f={saw_f}, out={saw_output}, conc={saw_conclusion}, end={saw_end})",
        }
    if contra_id not in pbd.db:
        return {"valid": False, "detail": f"Conclusion contradiction ID {contra_id} not in DB"}
    final_c = pbd.db[contra_id]
    if not final_c.is_contradiction():
        return {
            "valid": False,
            "detail": f"Conclusion ID {contra_id} is NOT a contradiction: {final_c.terms} >= {final_c.rhs}",
        }

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "valid": True,
        "pol": stats["pol"],
        "rup": stats["rup"],
        "red": stats["red"],
        "contra_id": contra_id,
        "time_ms": round(elapsed_ms, 2),
        "detail": f"VALID VERIPB 2.0 (pol={stats['pol']}, rup={stats['rup']}, red={stats['red']}, contra_id={contra_id}, {elapsed_ms:.1f}ms)",
    }


def main():
    if len(sys.argv) < 3:
        print("Usage: python veripb_checker.py <problem.cnf> <proof.pbp>")
        sys.exit(2)
    res = verify_veripb(Path(sys.argv[1]), Path(sys.argv[2]))
    if res["valid"]:
        print(f"OK: {res['detail']}")
        sys.exit(0)
    else:
        print(f"INVALID: {res['detail']}")
        sys.exit(1)


if __name__ == "__main__":
    main()
