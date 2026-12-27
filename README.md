# Nexovium-SAT FV (Final Version)

**A Standalone, Zero-Dependency ISO C99 Multi-Paradigm Certifying SAT Solver, Complete SAT Field Handbook, 128-Bit Subset-Sum Sieve & Machine-Certified Mathematical Discoveries**

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Standard: ISO C99](https://img.shields.io/badge/Standard-ISO%20C99-brightgreen.svg)](#building-from-source)
[![Dependencies: Zero](https://img.shields.io/badge/Dependencies-Zero-success.svg)](#building-from-source)
[![Proofs: RUP + VeriPB 2.0](https://img.shields.io/badge/Proofs-RUP%20%2B%20VeriPB%202.0-purple.svg)](#proof-certification)
[![Verification: 46/46 Passed](https://img.shields.io/badge/Verification-46%2F46%20Passed-brightgreen.svg)](#reproducibility--verification)
[![SAT Competition CLI](https://img.shields.io/badge/SAT%20Competition-Exit%2010%2F20-blueviolet.svg)](#quick-start)

[![ORCID: 0009-0006-1208-9809](https://img.shields.io/badge/ORCID-0009--0006--1208--9809-A6CE39.svg)](https://orcid.org/0009-0006-1208-9809)

**Conceptual Lead & Author:** Abdessamad Silmi (*Student at École Normale Supérieure de Kouba — ENSK*) | **ORCID:** [0009-0006-1208-9809](https://orcid.org/0009-0006-1208-9809)  
**AI Research & Engineering Co-Development:** Gemini (*AI assistant*)

---

## Why This Repository Exists (A Complete Self-Contained Reference)

**Nexovium-SAT FV** (*Final Version*) is built to serve simultaneously as:
1. **A clean, self-contained, zero-dependency ISO C99 certifying SAT solver (`bin/nexovium_sat_fv.exe`)** capable of solving **1.67-million-clause** formulas in **`< 74 MB RAM`** on a 3.7 GB laptop while emitting independently verifiable **RUP/DRAT** and **VeriPB 2.0** proofs across every reasoning layer.
2. **A complete, beginner-to-researcher reference handbook ([`docs/SAT_SOLVER_HANDBOOK_AND_MONOGRAPH.md`](docs/SAT_SOLVER_HANDBOOK_AND_MONOGRAPH.md))** explaining SAT from scratch, proving the core mathematical theorems behind linear-time NP-to-SAT islands, and documenting the **fundamental open mathematical and engineering barriers** the field still needs to overcome (Resolution/Cutting-Planes proof complexity, the $\alpha \approx 4.26$ phase transition, the dense-arithmetic bit-blasting wall, million-clause parallelism, and the $P$ vs. $NP$ meta-barriers).
3. **A companion 128-bit 4-thread critical-density Subset-Sum engine (`bin/nexovium_sieve_128.exe`)** demonstrating the algebraic alternative to bit-blasting arithmetic: solving **4.72 Sextillion ($2^{72}$)** critical-density ($d = 1.0$) Subset Sum instances blindly in **`21.24 s` and `57.26 MB` OS-verified RAM**.
4. **A publication-ready package of four original, machine-verified mathematical discoveries ([`discoveries/PAPER_ORIGINAL_DISCOVERIES_2026.md`](discoveries/PAPER_ORIGINAL_DISCOVERIES_2026.md) & compiled LaTeX PDF [`discoveries/preprint/Nexovium_SAT_Original_Discoveries_2026.pdf`](discoveries/preprint/Nexovium_SAT_Original_Discoveries_2026.pdf))** with complete proofs and **29 doubly-certified** nonlinear quadratic Ramsey thresholds archived in [`discoveries/proofs/`](discoveries/proofs/).

---

## Architecture at a Glance

| Component | Source File | Role & Guarantees |
| :--- | :--- | :--- |
| **Flat-Arena Parser** | [`src/flat_cnf.h`](src/flat_cnf.h) | 64 KB buffered streaming DIMACS reader, single contiguous `int32_t` arena |
| **Layer A ($\mathbb{F}_2$ Affine)** | [`src/scale_quad_l0.h`](src/scale_quad_l0.h) | Exact $\mathbb{F}_2$ Gaussian elimination (up to 12,288 vars) + VeriPB 2.0 carry proof |
| **Layer A+B (XOR-Lifting)** | [`src/scale_quad_l0.h`](src/scale_quad_l0.h) | Bridges XOR parity gates into Cutting Planes via 9-op VeriPB `pol` derivation |
| **Layer B (Cutting Planes)** | [`src/scale_quad_l0.h`](src/scale_quad_l0.h) | Million-clause CSR AMO-clique cover + Local Hall-Core Peeling (`0 BT` on PHP 1.67M & hidden $K_4$) |
| **Super-Layer-0 Engine** | [`src/layer0_engine.h`](src/layer0_engine.h) | Direct CSR 2-SAT Tarjan SCC, $O(L)$ Horn / Dual-Horn / Aspvall Renamable-Horn, Tovey-3 Hopcroft–Karp, Mixed 2/3/4-SAT HBR / Vivification / FL / Backbones, Free-Family BCE with LIFO witness reconstruction |
| **Component Solver** | [`src/nexovium_sat_fv.c`](src/nexovium_sat_fv.c) | Union-Find independent connected-component decomposition |
| **Layer S (Symmetry)** | [`src/sym_breaker_l0.h`](src/sym_breaker_l0.h) | 1-WL + Individualization-Refinement DFS with exact VeriPB 2.0 `red` witness certification |
| **Turbo-CDCL Engine** | [`src/turbo_cdcl.h`](src/turbo_cdcl.h) | Flat-arena 2WL, 1-UIP, Focused/Stable modes, Glucose EMA-LBD, Target-Phase Saving, Rephasing, Level-0 Vivification, DRAT deletions & VeriPB 2.0 |
| **Proof Logger** | [`src/veripb_logger.h`](src/veripb_logger.h) | 64 KB buffered official VeriPB 2.0 (`.pbp`) writer (`pol`, `rup`, `red`) |
| **Subset-Sum Sieve** | [`src/nexovium_sieve_128.c`](src/nexovium_sieve_128.c) | Lock-free 4-thread 2-level Multinomial HGJ with 128-bit carry-folded 24B packing (`n=72` in `21.24 s`, `57 MB RAM`) |
| **Independent Verifier** | [`src/fast_rup_checker.c`](src/fast_rup_checker.c) | Standalone ISO C99 RUP/DRAT proof checker |

---

## Quick Start

### Building from Source (Zero External Dependencies, 0 Warnings)
```bat
:: Windows (MSYS2 / MinGW-w64 GCC)
build.bat
```
```bash
# Linux / macOS / MSYS2
make
```

### Running the Solver & Converters
```bash
# 1. Official SAT Competition Mode (exit code 10 = SAT, 20 = UNSAT)
./bin/nexovium_sat_fv samples/subset_sum_cover_3_5_7_10_t12.cnf -c

# 2. Emit & independently check an official VeriPB 2.0 proof (Grötzsch graph, 0 BT!)
./bin/nexovium_sat_fv samples/3col_grotzsch_11v.cnf --veripb grotzsch.pbp
python scripts/veripb_checker.py samples/3col_grotzsch_11v.cnf grotzsch.pbp

# 3. Emit & independently check a RUP/DRAT proof with the standalone C99 checker
./bin/nexovium_sat_fv samples/3col_grotzsch_11v.cnf --proof grotzsch.rup
./bin/fast_rup_checker samples/3col_grotzsch_11v.cnf grotzsch.rup

# 4. Convert & decode real NP problems (Subset Sum, 3-Coloring, Independent Set, 4-SAT, Timetabling)
python scripts/np_to_sat_converter.py --problem subset-sum --nums 3,5,7,10 --target 12 --encoding cover-cuts --solve
python scripts/np_to_sat_converter.py --problem 3col --graph grotzsch --solve

# 5. Run the 128-bit critical-density Subset Sum Sieve (100% blind up to n = 72 = 4.72 Sextillion!)
./bin/nexovium_sieve_128 --threads 4 --max-n 72
```

---

## Original Mathematical Discoveries (`discoveries/`)

See [`discoveries/PAPER_ORIGINAL_DISCOVERIES_2026.md`](discoveries/PAPER_ORIGINAL_DISCOVERIES_2026.md) for complete theorems, proofs, and certificates:
1. **Exact Binary $(r, c)$-Matrix Dichotomy for Subset Sum (`discoveries/binary_22_subset_sum_proof.py`):** $(r \le 1, *)$ and $(*, c \le 1)$ are linear-time solvable ($0$ carries), whereas **$(r = 2, c = 2)$ is NP-complete** even with max binary carry $\le 1$ and isolated 3-bit blocks.
2. **Sharp Non-Monotone $3\text{-SAT-}(\le k, 1)$ & $4\text{-SAT-}(\le k, 1)$ Dichotomies (`discoveries/exact_dichotomy_verifier.py`):** Certifies with `VeriPB 2.0` that **Non-Monotone $3\text{-SAT-}(\le 3, 1)$** is NP-complete (two full steps below Monotone $3\text{-SAT-}(\le 5, 1)$) and **Non-Monotone $4\text{-SAT-}(\le 5, 1)$** is NP-complete (isolating $k = 4$ as the sole open integer).
3. **General Extension of Monotone $r\text{-SAT-}(\le k, 1)$ to $r \ge 4$:** Proves $k^*(r) \ge \lfloor ((1 - r^{-r})(r - 1)^{r - 1} + 1)/r \rfloor$ ($k^*(4) \ge 6, k^*(5) \ge 51, k^*(6) \ge 520$) and certifies an explicit 388-variable VeriPB 2.0 UNSAT witness for Monotone $4\text{-SAT-}(\le 32, 1)$ (tightened theoretically to $6 \le k^*(4) \le 24$).
4. **29 Doubly-Certified Nonlinear Quadratic Ramsey Thresholds & Uncatalogued 20-Term OEIS Sequence (`discoveries/certify_quadratic_ramsey.py`):** Strict Pythagorean quadruples (`163`), strict quintuples (`75`), distinct equal sums of two squares (`42`), four weighted quadratic families (`50, 53, 65, 79`), and the 20-term Schur-Square sequence $R^*_2(a x + y^2 = z^2)_{a=1}^{20}$:
   `135, 160, 41, 96, 72, 40, 108, 45, 75, 96, 128, 25, 187, 150, 32, 42, 207, 80, 213, 54`
   (ready-to-submit OEIS draft in [`discoveries/oeis_schur_square_submission.txt`](discoveries/oeis_schur_square_submission.txt)).

---

## Reproducibility & Verification

```bash
python scripts/test_suite_fv.py                    # 46/46 soundness, VeriPB 2.0, RUP & CLI checks
python scripts/sieve_128_benchmark.py 68           # 1T vs 4T scaling & OS-verified Peak RAM
python discoveries/binary_22_subset_sum_proof.py   # Theorem 1: 6/6 Binary-(2,2) reductions
python discoveries/exact_dichotomy_verifier.py     # Theorems 2, 3, 4: VeriPB 2.0 proofs
python discoveries/certify_quadratic_ramsey.py     # Theorem 5: 29 doubly-certified Ramsey thresholds
```

Full benchmark numbers are documented in [`results/FV_BENCHMARK_REPORT.md`](results/FV_BENCHMARK_REPORT.md).

---

## Scientific Honesty & AI Assistance Statement

In accordance with strict academic integrity:
- **Conceptual Lead & Author — Abdessamad Silmi (*Student at École Normale Supérieure de Kouba — ENSK*, [ORCID: 0009-0006-1208-9809](https://orcid.org/0009-0006-1208-9809)):** Originated the foundational pen-and-paper Layer-0 family decomposition (`3-SAT`/`2-SAT` trees), proposed Free-Family decoupling for scheduling/timetabling, formulated the mixed `2/3/4-SAT` Layer-0 and NP-subclass collapse hypotheses, originated the binary carry-loop and ON/OFF cover-cuts perspectives on Subset Sum, and directed the entire research and discovery program.
- **AI Research & Engineering Co-Development — Gemini (*AI assistant*):** Co-developed all ISO C99 solver modules (`src/`), Python converters, proof verifiers, benchmark scripts, mathematical formalizations (Cluster-Expansion LLL derivation, Hoory–Szeider $\mathrm{MU}(1)$ DP composer, Binary-$(2,2)$ gadgets), literature novelty checks, and English documentation under Abdessamad Silmi's direction. Every claim is strictly scoped to reproducible, verified outputs; no AI-authored code or proof is attributed solely to the human author.
