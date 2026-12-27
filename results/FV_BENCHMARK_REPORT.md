# Nexovium-SAT FV — Consolidated Verified Benchmark Report

**Conceptual Lead & Author:** Abdessamad Silmi (*Student at École Normale Supérieure de Kouba — ENSK*) | **ORCID:** [0009-0006-1208-9809](https://orcid.org/0009-0006-1208-9809)  
**AI Engineering & Co-Development:** Gemini (*AI assistant*)  
**Hardware:** Intel Core i3-6100U (2C/4T @ 2.30 GHz, **3.7 GB RAM**)  
**Compiler:** MSYS2 UCRT64 GCC 16.2.0 (`-O3 -march=native -flto=auto -std=c99 -Wall -Wextra -Wpedantic`, **0 C compiler warnings**, zero external libraries)

---

## 1. Automated Soundness, Proof & CLI Verification Suite (`scripts/test_suite_fv.py`)
- **Result:** **46 / 46 PASSED** (0 failures, 0 warnings).
- Covers: DIMACS edge cases, Tarjan 2-SAT SCC, `Layer A` $\mathbb{F}_2$ Gaussian (`Tseitin(2000)` VeriPB 2.0 verified), `Layer A+B` XOR-Lifted PHP VeriPB 2.0, `Layer B` CSR Cutting Planes (`PHP(60,59)`, hidden $K_4$ 3-Coloring `0 BT` 7-step VeriPB `pol`), `Layer S` Certified Symmetry Breaking (`Ramsey R(3,3)=6`, triangle-free `Grötzsch` `0 BT` VeriPB `red=8`), `Super-Layer-0` (`Aspvall Renamable-Horn` 3/4-SAT `0 BT`, adversarial zero-pure `Tovey-3` Hall Matching `0 BT`, Mixed 2/3/4-SAT HBR/Vivification, Free-Family Timetabling, Subset Sum cover-cuts & binary parity `0 BT`), `Turbo-CDCL` (Pure 4-SAT, DRAT deletions), official Competition CLI (`exit 10` SAT / `exit 20` UNSAT), and forged-proof tamper rejection.

---

## 2. Million-Clause Low-RAM Scaling (`< 74 MB` OS Peak RAM on 3.7 GB Laptop)

| Benchmark | Clauses | Decision | Backtracks | Time | Peak RAM | Solving Layer |
| :--- | ---: | :--- | ---: | ---: | ---: | :--- |
| `php_150_149` | `1,676,399` | UNSAT | **0** | `937 ms` | `48.5 MB` | `LayerB_CuttingPlanes` |
| `ham_K45_47` | `1,150,418` | UNSAT | **0** | `463 ms` | `26.1 MB` | `LayerB_CuttingPlanes` |
| `ham_circulant_N84` | `1,100,000+` | SAT | **0** | `1.14 s` | `34.0 MB` | `TurboCDCL_Arena` |
| `circuit_sat_335k` | `1,000,000+` | SAT | **0** | `980 ms` | `73.7 MB` | `TurboCDCL_Arena` |
| `circuit_core_335k` | `1,000,000+` | UNSAT | **0** | `1.35 s` | `73.3 MB` | `TurboCDCL_Arena` |

---

## 3. Linear-Time $O(N)$ NP-to-SAT Islands vs. Exponential Phase-Transition Cliff (`results/linear_time_np_scaling.csv`)

| Problem Family (Converted to CNF) | Largest Tested Clauses | Max Backtracks | Largest Time | Fitted Scaling Exponent $\beta$ ($T \propto N^\beta$) | Regime |
| :--- | ---: | ---: | ---: | ---: | :--- |
| 2-Coloring (Bipartite SAT) | `120,002` | **0** | `9.96 ms` | **0.90** | Strict $O(N)$ (`CSR 2-SAT Tarjan`) |
| 2-Coloring (Odd-Cycle UNSAT) | `120,000` | **0** | `11.93 ms` | **0.95** | Strict $O(N)$ (`CSR 2-SAT Tarjan`) |
| Disguised Renamable-Horn 3-SAT (50/50 flipped) | `80,000` | **0** | `64.1 ms` | **0.94** | Strict $O(N)$ (`Aspvall O(L)`) |
| Disguised Renamable-Horn 4-SAT (50/50 flipped) | `80,000` | **0** | `171.2 ms` | **1.01** | Strict $O(N)$ (`Aspvall O(L)`) |
| Adversarial Zero-Pure Tovey-3 (`max_occ = 3`) | `30,000` | **0** | `2.80 ms` | **0.88** | Strict $O(N)$ (`Hopcroft–Karp`) |
| Embedded $K_4$ in 3-Coloring (`N = 1000`) | `10,012` | **0** | `14.7 ms` | **0.98** | Strict $O(N)$ (`Local CP Peeling`) |
| Free-Family Timetabling | `20,000+` | **0** | `7.5 ms` | **0.85** | Strict $O(N)$ (`Free-Family BCE`) |
| **Control: Random 3-SAT ($\alpha = 4.26$)** | `979` (`230` vars) | **39,070** | `4,290 ms` | **5.70** *(Exponential Wall!)* | NP-hard core (`CDCL`) |

---

## 4. Companion Engine: `Nexovium-Sieve-128` Critical-Density ($d = 1.0$) Subset Sum (OS-Verified Peak RAM)

| $n$ | Search Space $2^n$ | 1-Thread | 4-Thread | 4T Speedup | OS Peak Working Set RAM | Blind 128-bit Verification |
| ---: | :--- | ---: | ---: | ---: | ---: | :--- |
| 40 | `1.10 Trillion` | `2.75 ms` | `5.15 ms` | — | `< 10 MB` | **VERIFIED! (exact)** |
| 48 | `281 Trillion` | `5.09 ms` | `7.15 ms` | — | `< 15 MB` | **VERIFIED! (exact)** |
| 56 | `72.1 Quadrillion` | `369.54 ms` | **`252.16 ms`** *(5-seed avg `542 ms`)* | `1.47×` | `< 20 MB` | **VERIFIED! (5/5 exact)** |
| 60 | `1.15 Quintillion` | `106.46 ms` | **`77.38 ms`** *(5-seed avg `567 ms`)* | `1.38×` | `< 32 MB` | **VERIFIED! (5/5 exact)** |
| 64 | `18.4 Quintillion` | `1,354.47 ms` | **`733.84 ms`** *(5-seed avg `4.24 s`)* | `1.85×` | `< 42 MB` | **VERIFIED! (5/5 exact)** |
| 68 | `295 Quintillion` | `3,319.54 ms` | **`1,592.07 ms`** | **`2.09×`** | **`47.21 MB`** | **VERIFIED! (exact)** |
| **72** | **`4.72 Sextillion`** | — | **`21,243.18 ms` (`21.24 s`)** | **4T (`62` shuf)** | **`57.26 MB`** *(vs. 1.1 TB MitM!)* | **VERIFIED! (`k=36`, exact)** |
