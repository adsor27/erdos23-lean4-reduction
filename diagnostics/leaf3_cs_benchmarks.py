"""Exact Cauchy-Schwarz & fixed-tangent benchmark checks for Leaf 3 inequality (1).

Computes with exact integer / Fraction arithmetic:
  - Target T = [2m(E - 3B) + sum_z d_z^2 + 3I] / 4
  - Global sums A = sum_z M_z, D = sum_z d_z M_z (zero-degree vertices contribute 0)
  - Per-color sums A_c, D_c
  - Exact ratios S/T, A^2/(D*T), (sum_c A_c^2/D_c)/T, and fixed-d0 tangent bounds
on closest_eq1, alt #6890, sphere_mtf #19, and cap-targeted 3317, plus summary
scans across all 7,013 alternating-stress records and non-fixed-class violators
L30+W6000, H18+W330, and U18+W105.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

SCRATCH_DIR = Path(__file__).resolve().parent
if str(SCRATCH_DIR) not in sys.path:
    sys.path.insert(0, str(SCRATCH_DIR))

import leaf3_3col_lib as lib


def load_four_benchmarks() -> List[Dict[str, Any]]:
    """Load the four primary benchmark graphs from saved JSON artifacts."""
    with open(SCRATCH_DIR / "leaf3_shared_neighbor_falsify_results.json") as f:
        df = json.load(f)
    with open(SCRATCH_DIR / "leaf3_alternating_stress_results.json") as f:
        da = json.load(f)
    with open(SCRATCH_DIR / "leaf3_flow_residual_search_results.json") as f:
        dfl = json.load(f)

    g1 = df["closest_eq1"]
    r6890 = da["records"][6890]
    t6890 = da["templates"][r6890["template"]]
    g19 = df["verified_top25"][19]
    g3317 = dfl["closest_neighborhood_cut"]

    return [
        {
            "name": "closest_eq1",
            "edges": g1["edges"],
            "col": g1["color"],
            "w": g1["weights"],
        },
        {
            "name": "alt #6890",
            "edges": t6890["edges"],
            "col": t6890["color"],
            "w": r6890["weights"],
        },
        {
            "name": "sphere_mtf #19",
            "edges": g19["edges"],
            "col": g19["color"],
            "w": g19["weights"],
        },
        {
            "name": "cap-targeted 3317",
            "edges": g3317["edges"],
            "col": g3317["color"],
            "w": g3317["weights"],
        },
    ]


def load_nonfixed_violators() -> List[Dict[str, Any]]:
    """Load the three non-fixed-class graphs known to violate (1)."""
    return [
        {
            "name": "L30+W6000",
            "edges": lib.L30_EDGES,
            "col": lib.L30_COL,
            "w": lib.W6000,
        },
        {
            "name": "H18+W330",
            "edges": lib.H18_EDGES,
            "col": lib.H18_COL,
            "w": lib.W330,
        },
        {
            "name": "U18+W105",
            "edges": lib.U18_EDGES,
            "col": lib.colorings(lib.U18)[0],
            "w": lib.W105,
        },
    ]


def evaluate_graph_cs(
    name: str,
    edges: List[List[int]] | List[Tuple[int, int]],
    col: List[int],
    w: List[int],
) -> Dict[str, Any]:
    """Compute exact Fraction metrics for S, T, A, D, global/per-color CS, and fixed d0."""
    k = len(col)
    adj = [[0] * k for _ in range(k)]
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1

    # Validate proper 3-coloring, balanced classes, and triangle-freeness.
    ms = [sum(w[i] for i in range(k) if col[i] == c) for c in range(3)]
    assert ms[0] == ms[1] == ms[2], f"{name}: unequal color class sizes {ms}"
    m = ms[0]
    N = 3 * m
    assert N % 5 == 0, f"{name}: N={N} not divisible by 5"
    n = N // 5
    B = n * n
    for u, v in edges:
        assert col[u] != col[v], f"{name}: improper edge ({u},{v})"
        for z in range(k):
            assert not (adj[u][z] and adj[v][z]), f"{name}: triangle ({u},{v},{z})"

    E = sum(w[u] * w[v] for u, v in edges)

    S = Fraction(0)
    S_col = [Fraction(0), Fraction(0), Fraction(0)]
    A_col = [0, 0, 0]
    D_col = [0, 0, 0]
    sum_d2 = 0
    I = 0
    zero_deg_verts = 0
    min_d = None
    max_d = 0

    for z in range(k):
        c = col[z]
        c1, c2 = (c + 1) % 3, (c + 2) % 3
        lz = sum(w[j] for j in range(k) if col[j] == c1 and adj[z][j])
        rz = sum(w[j] for j in range(k) if col[j] == c2 and adj[z][j])
        dz = lz + rz
        if min_d is None or dz < min_d:
            min_d = dz
        if dz > max_d:
            max_d = dz
        sum_d2 += w[z] * dz * dz
        I += w[z] * (lz - rz) ** 2

        Mz = 0
        for u in range(k):
            if col[u] != c:
                continue
            q = sum(w[j] for j in range(k) if adj[z][j] and adj[u][j])
            Mz += w[u] * q * q

        if dz == 0:
            # Explicit zero-degree guard: d_z = 0 => M_z = 0, contribution to S, A, D is 0.
            assert Mz == 0
            zero_deg_verts += w[z]
        else:
            S += Fraction(w[z] * Mz, dz)
            S_col[c] += Fraction(w[z] * Mz, dz)
            A_col[c] += w[z] * Mz
            D_col[c] += w[z] * dz * Mz

    T_num = 2 * m * (E - 3 * B) + sum_d2 + 3 * I
    T = Fraction(T_num, 4)

    A = sum(A_col)
    D = sum(D_col)
    cs_global = Fraction(A * A, D)
    cs_percol = sum(Fraction(A_col[c] * A_col[c], D_col[c]) for c in range(3))

    d0_star_m = Fraction(D, A * m)
    d0_col_m = [Fraction(D_col[c], A_col[c] * m) for c in range(3)]

    alphas = [
        Fraction(17, 20),
        Fraction(9, 10),
        Fraction(19, 20),
        Fraction(1, 1),
        Fraction(21, 20),
        Fraction(11, 10),
    ]
    fixed_bounds = {}
    for a in alphas:
        d0 = a * m
        val = (2 * d0 * A - D) / (d0 * d0)
        fixed_bounds[str(a)] = {
            "ratio_T": val / T,
            "margin_frac": val - T,
        }

    # Exact polynomial P_{p/q}(G) check for alpha = 1 and alpha = 19/20.
    P1 = 200 * m * A - 100 * D - 50 * (m ** 3) * E + 54 * (m ** 5) - 25 * (m ** 2) * (sum_d2 + 3 * I)
    assert Fraction(P1, 100 * m * m) == Fraction(2 * m * A - D, m * m) - T

    disc = A * A - D * T
    surviving_interval = None
    if disc >= 0:
        sdisc = math.sqrt(float(disc))
        lo = (float(A) - sdisc) / (float(T) * m)
        hi = (float(A) + sdisc) / (float(T) * m)
        surviving_interval = (lo, hi)

    return {
        "name": name,
        "k": k,
        "m": m,
        "n": n,
        "N": N,
        "E": E,
        "B": B,
        "K": E - 2 * B - 2,
        "E_over_B": float(Fraction(E, B)),
        "zero_deg_verts": zero_deg_verts,
        "d_range": [min_d, max_d],
        "d_range_over_m": [float(Fraction(min_d, m)), float(Fraction(max_d, m))],
        "sum_d2": sum_d2,
        "I": I,
        "T": T,
        "A": A,
        "D": D,
        "A_col": A_col,
        "D_col": D_col,
        "S": S,
        "S_col": S_col,
        "cs_global": cs_global,
        "cs_percol": cs_percol,
        "S_over_T": S / T,
        "CS_global_over_T": cs_global / T,
        "CS_percol_over_T": cs_percol / T,
        "abs_loss_global_over_T": (S - cs_global) / T,
        "rel_loss_global_vs_S": (S - cs_global) / S,
        "abs_loss_percol_over_T": (S - cs_percol) / T,
        "rel_loss_percol_vs_S": (S - cs_percol) / S,
        "d0_star_over_m": d0_star_m,
        "d0_col_over_m": d0_col_m,
        "surviving_alpha_interval": surviving_interval,
        "fixed_bounds": fixed_bounds,
        "P1_exact": P1,
    }


def scan_alternating_stress() -> Dict[str, Any]:
    """Scan all 7,013 records in leaf3_alternating_stress_results.json."""
    with open(SCRATCH_DIR / "leaf3_alternating_stress_results.json") as f:
        da = json.load(f)
    templates_adj = []
    for t in da["templates"]:
        k = len(t["color"])
        al = [[] for _ in range(k)]
        for u, v in t["edges"]:
            al[u].append(v)
            al[v].append(u)
        templates_adj.append((al, t["color"]))

    best = {
        "S_over_T": (1e9, -1),
        "CS_global_over_T": (1e9, -1),
        "CS_percol_over_T": (1e9, -1),
        "tang_1_over_T": (1e9, -1),
        "tang_19_20_over_T": (1e9, -1),
    }
    d0_range = [1e9, -1e9]

    for idx, r in enumerate(da["records"]):
        al, col = templates_adj[r["template"]]
        w = r["weights"]
        k = len(col)
        m = sum(w[i] for i in range(k) if col[i] == 0)
        n = (3 * m) // 5
        B = n * n
        E = sum(w[u] * w[v] for u in range(k) for v in al[u] if u < v)
        S = 0.0
        Ac = [0, 0, 0]
        Dc = [0, 0, 0]
        sum_d2 = 0
        I = 0
        for z in range(k):
            c = col[z]
            c1, c2 = (c + 1) % 3, (c + 2) % 3
            lz = sum(w[j] for j in al[z] if col[j] == c1)
            rz = sum(w[j] for j in al[z] if col[j] == c2)
            dz = lz + rz
            sum_d2 += w[z] * dz * dz
            I += w[z] * (lz - rz) ** 2
            if dz == 0:
                continue
            nz = set(al[z])
            Mz = sum(w[u] * (sum(w[j] for j in al[u] if j in nz) ** 2) for u in range(k) if col[u] == c)
            S += w[z] * Mz / dz
            Ac[c] += w[z] * Mz
            Dc[c] += w[z] * dz * Mz
        T = (2 * m * (E - 3 * B) + sum_d2 + 3 * I) / 4.0
        A = sum(Ac)
        D = sum(Dc)
        vals = {
            "S_over_T": S / T,
            "CS_global_over_T": (A * A) / (D * T),
            "CS_percol_over_T": sum(Ac[c] * Ac[c] / Dc[c] for c in range(3)) / T,
            "tang_1_over_T": (2 * m * A - D) / (m * m * T),
            "tang_19_20_over_T": (2 * 0.95 * m * A - D) / ((0.95 * m) ** 2 * T),
        }
        d0m = D / (A * m)
        d0_range[0] = min(d0_range[0], d0m)
        d0_range[1] = max(d0_range[1], d0m)
        for key, val in vals.items():
            if val < best[key][0]:
                best[key] = (val, idx)

    return {"count": len(da["records"]), "mins": best, "d0_over_m_range": d0_range}


def print_report() -> Dict[str, Any]:
    """Run all benchmark calculations and print exact + decimal summary."""
    benchmarks = [evaluate_graph_cs(g["name"], g["edges"], g["col"], g["w"]) for g in load_four_benchmarks()]
    violators = [evaluate_graph_cs(g["name"], g["edges"], g["col"], g["w"]) for g in load_nonfixed_violators()]
    alt_scan = scan_alternating_stress()

    print("=== EXACT BENCHMARK CAUCHY-SCHWARZ & TANGENT-LINE REPORT ===")
    for res in benchmarks + violators:
        print(
            f"\n[{res['name']}] k={res['k']}, N={res['N']}, m={res['m']}, n={res['n']}, "
            f"E={res['E']}, B={res['B']} (E/B={res['E_over_B']:.6f}), zero_deg={res['zero_deg_verts']}, "
            f"d in [{res['d_range'][0]}, {res['d_range'][1]}] ([{res['d_range_over_m'][0]:.4f}m, {res['d_range_over_m'][1]:.4f}m])"
        )
        print(f"  T = {res['T']} ({float(res['T']):.4f})")
        print(f"  A = {res['A']}")
        print(f"  D = {res['D']}")
        print(f"  S/T             = {float(res['S_over_T']):.8f}   exact={res['S_over_T']}")
        print(
            f"  A^2/(D*T)       = {float(res['CS_global_over_T']):.8f}   exact={res['CS_global_over_T']}"
            f"  (abs_loss/T={float(res['abs_loss_global_over_T']):.6f}, rel_loss={float(res['rel_loss_global_vs_S'])*100:.4f}%)"
        )
        print(
            f"  CS_col/T        = {float(res['CS_percol_over_T']):.8f}   exact={res['CS_percol_over_T']}"
            f"  (abs_loss/T={float(res['abs_loss_percol_over_T']):.6f}, rel_loss={float(res['rel_loss_percol_vs_S'])*100:.4f}%)"
        )
        print(
            f"  d0*/m = D/(mA)  = {float(res['d0_star_over_m']):.6f}; "
            f"per-col = {[round(float(x), 6) for x in res['d0_col_over_m']]}"
        )
        if res["surviving_alpha_interval"] is not None:
            lo, hi = res["surviving_alpha_interval"]
            print(f"  Fixed alpha=d0/m reaches T on [{lo:.6f}, {hi:.6f}]")
        else:
            print("  Global CS FAILS to reach T (A^2 < D*T)")
        row = "  Fixed tang/T: " + ", ".join(
            f"{a}:{float(v['ratio_T']):.6f}" for a, v in res["fixed_bounds"].items()
        )
        print(row)

    print(f"\n=== ALTERNATING STRESS ARCHIVE ({alt_scan['count']} graphs) ===")
    for k, (val, idx) in alt_scan["mins"].items():
        print(f"  min {k:18s} = {val:.8f} at record #{idx}")
    print(f"  d0*/m range = [{alt_scan['d0_over_m_range'][0]:.6f}, {alt_scan['d0_over_m_range'][1]:.6f}]")

    return {"benchmarks": benchmarks, "violators": violators, "alt_scan": alt_scan}


if __name__ == "__main__":
    print_report()
