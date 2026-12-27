#!/usr/bin/env python3
"""
sieve_128_benchmark.py — OS-Verified Peak RAM, 1T-vs-4T Scaling & Head-to-Head Comparison
for Nexovium-Sieve-128 (FV) (2-Level Multinomial 128-bit Modular Sieve) vs. HGJ v1 & Turbo-CDCL.

Conceptual Lead & Author: Abdessamad S. (Student at ENSK)
AI Co-Development: Gemini (AI assistant) — Nexovium-SAT FV
"""

import ctypes
import ctypes.wintypes as wt
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN_V2 = os.path.join(ROOT, "bin", "nexovium_sieve_128.exe")
BIN_V1 = os.path.join(ROOT, "bin", "subset_sum_hgj.exe")


class PROCESS_MEMORY_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("cb", wt.DWORD),
        ("PageFaultCount", wt.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


def run_with_ram(cmd):
    psapi = ctypes.WinDLL("psapi.dll")
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out, _ = p.communicate()
    pmc = PROCESS_MEMORY_COUNTERS()
    pmc.cb = ctypes.sizeof(pmc)
    psapi.GetProcessMemoryInfo(int(p._handle), ctypes.byref(pmc), pmc.cb)
    peak_mb = pmc.PeakWorkingSetSize / (1024.0 * 1024.0)
    return p.returncode, out, peak_mb


def parse_v2_rows(text):
    rows = {}
    pat = re.compile(
        r"n=\s*(\d+)\s*\|\s*([^|]+)\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([0-9.]+)ms\s*\|\s*(VERIFIED!|MISSED)"
    )
    for line in text.splitlines():
        m = pat.search(line)
        if m:
            n = int(m.group(1))
            rows[n] = {
                "space": m.group(2).strip(),
                "l1": int(m.group(3)),
                "l2": int(m.group(4)),
                "shuf": int(m.group(5)),
                "ms": float(m.group(6)),
                "status": m.group(7),
            }
    return rows


def main():
    max_n = int(sys.argv[1]) if len(sys.argv) > 1 else 68
    print(f"=== Running Nexovium-Sieve-128 (FV) (1-Thread vs 4-Thread, max_n={max_n}) ===")
    _, out1, ram1 = run_with_ram([BIN_V2, "--threads", "1", "--max-n", str(max_n)])
    _, out4, ram4 = run_with_ram([BIN_V2, "--threads", "4", "--max-n", str(max_n)])
    r1 = parse_v2_rows(out1)
    r4 = parse_v2_rows(out4)

    print(f"\n{'n':>3} | {'Search Space':23} | {'1-Thread':>10} | {'4-Thread':>10} | {'Speedup':>8} | {'Status'}")
    print("-" * 78)
    for n in sorted(r4.keys()):
        t1 = r1[n]["ms"] if n in r1 else 0.0
        t4 = r4[n]["ms"]
        sp = (t1 / t4) if t4 > 0 else 0.0
        print(f"{n:3d} | {r4[n]['space']:23} | {t1:8.2f}ms | {t4:8.2f}ms | {sp:7.2f}x | {r4[n]['status']}")
    print("-" * 78)
    print(f"OS-Verified Peak RAM (1-Thread): {ram1:.2f} MB | (4-Thread): {ram4:.2f} MB")


if __name__ == "__main__":
    main()
