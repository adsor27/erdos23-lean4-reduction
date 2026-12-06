"""Leaf 3 (3-colorable case) experiment library -- REBUILT 2026-11-30.

The original Python experiment from the previous session was not saved to disk;
only its conclusions survive in HANDOFF.md (section "3-colorable case of Leaf 3").
This module re-implements the quantities described there, working on *weighted
base graphs* (blow-ups: vertex i of base graph U becomes an independent blob of
w[i] twins; adjacent blobs are joined completely).

Quantities (all counts are deleted edges, i.e. edges inside a side of a cut):
  * cut_X     : 3choice rule -- the two other colour classes on opposite sides,
                each vertex of class X placed greedily.  three_choice = min_X.
  * NS(v)     : neighbourhood-split rule (HANDOFF defn): v in class X,
                L = N(v), R = (other classes) minus N(v), class-X vertices
                placed greedily.  NS = p1 + p2.
  * EdgeNS    : RECONSTRUCTION (exact original definition not saved): edge uv,
                L = N(v) (contains u), R = N(u) (contains v); the remaining
                W = V minus (N(u) u N(v)) is placed using the 3-colouring:
                two of W's colour classes go wholesale to sides (4 ways), the
                third class is placed greedily (3 choices) -> min of 12 options.
  * D_sym     : exact degree-weighted harmonic symmetrisation bound matching
                Erdos23ThreeColNS.dsym_master_bound in erdos23-3col-ns.lean:
                for class X, D_sym(X) = (sum_{i in X} d_i p1(i)
                + 2 sum_{i,j in X} d_i c(i,j) - 2 sum_{i,j in X} c(i,j)^2)
                / (sum_{i in X} d_i).
  * ns_relaxation_chain : per-class ratios (/ n^2) through the proof chain
                c3, ns_min, unw_avg, deg_avg, deg_quart, deg_harm, dsym,
                dsym_4cAcB, dsym_cs.
  * D2        : exact min #edges to delete to make the graph bipartite
                (= E - maxcut).  For blow-ups an optimal cut is blob-uniform.

Twins behave identically under every greedy rule above, so evaluating on the
weighted base graph with blob-uniform colourings is exact for those colourings.
"""
from __future__ import annotations

import itertools
import random
from typing import Dict, List, Optional, Sequence, Tuple

Graph = List[set]  # adjacency sets on range(k)


def from_edges(k: int, edges: Sequence[Tuple[int, int]]) -> Graph:
    g: Graph = [set() for _ in range(k)]
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    return g


def edges_of(g: Graph) -> List[Tuple[int, int]]:
    return [(a, b) for a in range(len(g)) for b in g[a] if a < b]


# ---------------------------------------------------------------- structure
def triangle_free(g: Graph) -> bool:
    return all(not (g[a] & g[b]) for a, b in edges_of(g))


def diam_le_2(g: Graph) -> bool:
    k = len(g)
    for a in range(k):
        for b in range(a + 1, k):
            if b not in g[a] and not (g[a] & g[b]):
                return False
    return True


def maximal_triangle_free(g: Graph) -> bool:
    return triangle_free(g) and diam_le_2(g)


def colorings(g: Graph, q: int = 3, cap: Optional[int] = None) -> List[List[int]]:
    """All proper q-colourings up to colour permutation (canonical: first
    occurrence order).  Optional cap."""
    k = len(g)
    order = sorted(range(k), key=lambda v: -len(g[v]))
    col = [-1] * k
    out: List[List[int]] = []

    def rec(idx: int, used: int) -> bool:
        if idx == k:
            out.append(col[:])
            return cap is not None and len(out) >= cap
        v = order[idx]
        bad = {col[u] for u in g[v] if col[u] >= 0}
        for c in range(min(used + 1, q)):
            if c not in bad:
                col[v] = c
                if rec(idx + 1, max(used, c + 1)):
                    return True
                col[v] = -1
        return False

    rec(0, 0)
    return out


def hom_to_c5(g: Graph) -> bool:
    k = len(g)
    order = sorted(range(k), key=lambda v: -len(g[v]))
    img = [-1] * k

    def ok(v: int, c: int) -> bool:
        for u in g[v]:
            if img[u] >= 0 and (img[u] - c) % 5 not in (1, 4):
                return False
        return True

    def rec(idx: int) -> bool:
        if idx == k:
            return True
        v = order[idx]
        cands = range(1) if idx == 0 else range(5)  # C5 vertex-transitive
        for c in cands:
            if ok(v, c):
                img[v] = c
                if rec(idx + 1):
                    return True
                img[v] = -1
        return False

    return rec(0)


# ------------------------------------------------------------ weighted stats
def wdeg(g: Graph, w: Sequence[int], i: int) -> int:
    return sum(w[j] for j in g[i])


def num_edges(g: Graph, w: Sequence[int]) -> int:
    return sum(w[a] * w[b] for a, b in edges_of(g))


def alpha_weighted(g: Graph, w: Sequence[int]) -> int:
    """Max weight independent set (simple branch & bound, k <= ~24)."""
    k = len(g)
    best = 0
    order = sorted(range(k), key=lambda v: -w[v])

    def rec(cands: List[int], cur: int) -> None:
        nonlocal best
        if cur + sum(w[v] for v in cands) <= best:
            return
        if not cands:
            best = max(best, cur)
            return
        v = cands[0]
        rec([u for u in cands[1:] if u not in g[v]], cur + w[v])
        rec(cands[1:], cur)

    rec(order, 0)
    return best


def min_degree(g: Graph, w: Sequence[int]) -> int:
    return min(wdeg(g, w, i) for i in range(len(g)) if w[i] > 0)


def d2_exact(g: Graph, w: Sequence[int]) -> int:
    """E - maxcut via blob-uniform cuts (Gray-code enumeration)."""
    k = len(g)
    E = num_edges(g, w)
    if k == 1:
        return 0
    side = [0] * k
    # cut value tracked incrementally; vertex 0 fixed on side 0
    cut = 0
    best = 0
    nbr = [[(j, w[i] * w[j]) for j in g[i]] for i in range(k)]
    for t in range(1, 1 << (k - 1)):
        # flip bit = index of lowest set bit of t, offset by 1
        i = (t & -t).bit_length()  # in 1..k-1
        s = side[i]
        delta = 0
        for j, ww in nbr[i]:
            delta += ww if side[j] == s else -ww
        side[i] ^= 1
        cut += delta
        if cut > best:
            best = cut
    return E - best


# ------------------------------------------------------------- greedy rules
def class_lists(col: Sequence[int], w: Sequence[int]) -> List[List[int]]:
    cl: List[List[int]] = [[], [], []]
    for i, c in enumerate(col):
        if w[i] > 0:
            cl[c].append(i)
    return cl


def cuts_3choice(g: Graph, w: Sequence[int], col: Sequence[int]) -> Tuple[int, int, int]:
    res = []
    for X in range(3):
        P, Q = [c for c in range(3) if c != X]
        tot = 0
        for i in range(len(g)):
            if col[i] == X and w[i]:
                dp = sum(w[j] for j in g[i] if col[j] == P)
                dq = sum(w[j] for j in g[i] if col[j] == Q)
                tot += w[i] * min(dp, dq)
        res.append(tot)
    return tuple(res)  # type: ignore[return-value]


def ns_values(g: Graph, w: Sequence[int], col: Sequence[int]) -> Dict[int, Tuple[int, int]]:
    """NS(v) for one representative v of each blob b: returns {b: (p1, p2)}."""
    k = len(g)
    deg = [wdeg(g, w, i) for i in range(k)]
    E_list = edges_of(g)
    out: Dict[int, Tuple[int, int]] = {}
    for b in range(k):
        if not w[b]:
            continue
        X = col[b]
        L = g[b]
        p1 = 0
        for a, c in E_list:
            if col[a] != X and col[c] != X and a not in L and c not in L:
                p1 += w[a] * w[c]
        p2 = 0
        for z in range(k):
            if col[z] == X and w[z]:
                cz = sum(w[j] for j in (g[b] & g[z]))
                p2 += w[z] * min(cz, deg[z] - cz)
        out[b] = (p1, p2)
    return out


def edge_ns_per_edge(
    g: Graph, w: Sequence[int], col: Sequence[int]
) -> Dict[Tuple[int, int], Tuple[int, Tuple[int, int, int, int, int]]]:
    """RECONSTRUCTED EdgeNS_3col per active edge; returns {(u, v): (val, (gc, o0, s0, o1, s1))}."""
    k = len(g)
    E_list = edges_of(g)
    out: Dict[Tuple[int, int], Tuple[int, Tuple[int, int, int, int, int]]] = {}
    for u, v in E_list:
        if not (w[u] and w[v]):
            continue
        Lset, Rset = g[v], g[u]  # u in L, v in R
        W = [i for i in range(k) if w[i] and i not in Lset and i not in Rset]
        Wc = [[i for i in W if col[i] == c] for c in range(3)]
        ebest: Optional[int] = None
        ecfg: Optional[Tuple[int, int, int, int, int]] = None
        for gc in range(3):
            others = [c for c in range(3) if c != gc]
            for s0, s1 in itertools.product((0, 1), repeat=2):
                side = {}
                for i in Lset:
                    side[i] = 0
                for i in Rset:
                    side[i] = 1
                for i in Wc[others[0]]:
                    side[i] = s0
                for i in Wc[others[1]]:
                    side[i] = s1
                # greedy class gc (independent): each blob to cheaper side
                for i in Wc[gc]:
                    c0 = sum(w[j] for j in g[i] if side.get(j) == 0)
                    c1 = sum(w[j] for j in g[i] if side.get(j) == 1)
                    side[i] = 0 if c0 <= c1 else 1
                val = 0
                for a, c in E_list:
                    if w[a] and w[c] and side[a] == side[c]:
                        val += w[a] * w[c]
                if ebest is None or val < ebest:
                    ebest = val
                    ecfg = (gc, others[0], s0, others[1], s1)
        out[(u, v)] = (ebest, ecfg)  # type: ignore[assignment]
    return out


def edge_ns(g: Graph, w: Sequence[int], col: Sequence[int]) -> Tuple[int, Tuple[int, int]]:
    """RECONSTRUCTED EdgeNS_3col; returns (best value, edge)."""
    best: Optional[int] = None
    best_e: Optional[Tuple[int, int]] = None
    for uv, (val, _) in edge_ns_per_edge(g, w, col).items():
        if best is None or val < best:
            best, best_e = val, uv
    return best, best_e  # type: ignore[return-value]


def dsym_exact(g: Graph, w: Sequence[int], col: Sequence[int]) -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    """Exact (numerator, denominator) pairs for D_sym(X) across X in {0, 1, 2},
    matching Erdos23ThreeColNS.dsym_master_bound. Returns (0, 0) if denom == 0.
    """
    k = len(g)
    deg = [wdeg(g, w, i) for i in range(k)]
    E_list = edges_of(g)
    out: List[Tuple[int, int]] = []
    for X in range(3):
        verts = [i for i in range(k) if col[i] == X and w[i] > 0]
        denom = sum(w[i] * deg[i] for i in verts)
        if denom == 0:
            out.append((0, 0))
            continue
        t1 = 0
        for i in verts:
            L = g[i]
            p1 = sum(w[a] * w[b] for a, b in E_list
                     if col[a] != X and col[b] != X and a not in L and b not in L)
            t1 += w[i] * deg[i] * p1
        t2 = 0
        t3 = 0
        for i in verts:
            gi = g[i]
            di = deg[i]
            wi = w[i]
            for j in verts:
                cij = sum(w[u] for u in (gi & g[j]))
                wij = wi * w[j]
                t2 += 2 * wij * di * cij
                t3 += 2 * wij * cij * cij
        out.append((t1 + t2 - t3, denom))
    return tuple(out)  # type: ignore[return-value]


def dsym_values(g: Graph, w: Sequence[int], col: Sequence[int]) -> Tuple[float, float, float]:
    """D_sym(X) values for X in {0, 1, 2}; returns inf when denom == 0."""
    return tuple(num / den if den > 0 else float("inf") for num, den in dsym_exact(g, w, col))  # type: ignore[return-value]


def _ns_avg_exact(
    g: Graph, w: Sequence[int], col: Sequence[int], degree_weighted: bool
) -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    """Shared exact (numerator, denominator) helper for deg_avg_exact and unw_avg_exact."""
    k = len(g)
    deg = [wdeg(g, w, i) for i in range(k)]
    E_list = edges_of(g)
    out: List[Tuple[int, int]] = []
    for X in range(3):
        verts = [i for i in range(k) if col[i] == X and w[i] > 0]
        denom = sum(w[i] * deg[i] if degree_weighted else w[i] for i in verts)
        if denom == 0:
            out.append((0, 0))
            continue
        ePQ = [(a, b, w[a] * w[b]) for a, b in E_list if col[a] != X and col[b] != X]
        num = 0
        for i in verts:
            L = g[i]
            p1 = sum(ww for a, b, ww in ePQ if a not in L and b not in L)
            p2 = 0
            for j in verts:
                cij = sum(w[u] for u in (L & g[j]))
                p2 += w[j] * min(cij, deg[j] - cij)
            weight_i = w[i] * deg[i] if degree_weighted else w[i]
            num += weight_i * (p1 + p2)
        out.append((num, denom))
    return tuple(out)  # type: ignore[return-value]


def deg_avg_exact(g: Graph, w: Sequence[int], col: Sequence[int]) -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    """Exact (numerator, denominator) pairs for degree-weighted NS average across X in {0, 1, 2}."""
    return _ns_avg_exact(g, w, col, degree_weighted=True)


def unw_avg_exact(g: Graph, w: Sequence[int], col: Sequence[int]) -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    """Exact (numerator, denominator) pairs for unweighted NS average across X in {0, 1, 2}."""
    return _ns_avg_exact(g, w, col, degree_weighted=False)


def ns_relaxation_chain(g: Graph, w: Sequence[float], col: Sequence[int]) -> Dict[str, List[float]]:
    """Per-class ratios (/ n^2) through the Erdos23ThreeColNS relaxation chain.

    Keys: c3, ns_min, unw_avg, deg_avg, deg_quart (s + 4 s^2), deg_harm (2 d s),
    dsym, dsym_4cAcB (sum c^2 -> 4 c_P c_Q), dsym_cs (codeg_l2_lower_bound).
    When den_d == 0 (no edges touch class X, so c3 == 0), returns 0.0 for the
    NS averages and inf for dsym*, so min(c3, dsym) is 0.0 either way.
    """
    k = len(g)
    N = sum(w)
    if N <= 0:
        raise ValueError("Total weight must be positive")
    n2 = (N / 5.0) ** 2
    deg = [wdeg(g, w, i) for i in range(k)]  # type: ignore[arg-type]
    E_list = edges_of(g)
    classes = [[i for i in range(k) if col[i] == X and w[i] > 0] for X in range(3)]
    keys = ("c3", "ns_min", "unw_avg", "deg_avg", "deg_quart", "deg_harm",
            "dsym", "dsym_4cAcB", "dsym_cs")
    out: Dict[str, List[float]] = {m: [] for m in keys}
    for X in range(3):
        verts = classes[X]
        P, Q = [c for c in range(3) if c != X]
        c3 = sum(w[i] * min(sum(w[j] for j in g[i] if col[j] == P),
                            sum(w[j] for j in g[i] if col[j] == Q)) for i in verts)
        out["c3"].append(c3 / n2)
        den_u = sum(w[i] for i in verts)
        den_d = sum(w[i] * deg[i] for i in verts)
        if den_d <= 0 or den_u <= 0:
            for m in ("ns_min", "unw_avg", "deg_avg", "deg_quart", "deg_harm"):
                out[m].append(0.0)
            for m in ("dsym", "dsym_4cAcB", "dsym_cs"):
                out[m].append(float("inf"))
            continue
        ePQ = sum(w[a] * w[b] for a, b in E_list if col[a] != X and col[b] != X)
        sP = sum(w[i] for i in classes[P])
        sQ = sum(w[i] for i in classes[Q])
        bns = float("inf")
        u_s = d_s = dq_s = dh_s = t1 = t2 = t3 = t3_4 = 0.0
        sum_dPdQ = 0.0
        for i in verts:
            L = g[i]
            wi = w[i]
            di = deg[i]
            dp = sum(w[u] for u in L if col[u] == P)
            dq = sum(w[u] for u in L if col[u] == Q)
            sum_dPdQ += wi * dp * dq
            p1 = sum(w[a] * w[b] for a, b in E_list
                     if col[a] != X and col[b] != X and a not in L and b not in L)
            t1 += wi * di * p1
            p2 = p2q = p2h = 0.0
            for j in verts:
                inter = L & g[j]
                cA = sum(w[u] for u in inter if col[u] == P)
                cB = sum(w[u] for u in inter if col[u] == Q)
                c = cA + cB
                dj = deg[j]
                p2 += w[j] * min(c, dj - c)
                if dj > 0:
                    s = c * (dj - c) / (dj * dj)
                    p2q += w[j] * dj * (s + 4.0 * s * s)
                    p2h += w[j] * 2.0 * dj * s
                wij = wi * w[j]
                t2 += 2.0 * wij * di * c
                t3 += 2.0 * wij * c * c
                t3_4 += 2.0 * wij * 4.0 * cA * cB
            ns_i = p1 + p2
            if ns_i < bns:
                bns = ns_i
            u_s += wi * ns_i
            d_s += wi * di * ns_i
            dq_s += wi * di * (p1 + p2q)
            dh_s += wi * di * (p1 + p2h)
        non_e = sP * sQ - ePQ
        t3_cs = 2.0 * (4.0 * sum_dPdQ * sum_dPdQ / non_e) if non_e > 0 else 0.0
        out["ns_min"].append(bns / n2)
        out["unw_avg"].append((u_s / den_u) / n2)
        out["deg_avg"].append((d_s / den_d) / n2)
        out["deg_quart"].append((dq_s / den_d) / n2)
        out["deg_harm"].append((dh_s / den_d) / n2)
        out["dsym"].append(((t1 + t2 - t3) / den_d) / n2)
        out["dsym_4cAcB"].append(((t1 + t2 - t3_4) / den_d) / n2)
        out["dsym_cs"].append(((t1 + t2 - t3_cs) / den_d) / n2)
    return out


def evaluate(g: Graph, w: Sequence[int], cols: Optional[List[List[int]]] = None,
             with_edge_ns: bool = True, with_d2: bool = False,
             with_dsym: bool = False) -> dict:
    """All rules, minimised over the supplied (blob-uniform) colourings."""
    if cols is None:
        cols = colorings(g)
    N = sum(w)
    n = N / 5
    E = num_edges(g, w)
    best3 = best_ns = best_ens = best_dsym = None
    for col in cols:
        c3 = min(cuts_3choice(g, w, col))
        ns = min(p1 + p2 for p1, p2 in ns_values(g, w, col).values())
        best3 = c3 if best3 is None else min(best3, c3)
        best_ns = ns if best_ns is None else min(best_ns, ns)
        if with_edge_ns:
            e, _ = edge_ns(g, w, col)
            best_ens = e if best_ens is None else min(best_ens, e)
        if with_dsym:
            ds = min(dsym_values(g, w, col))
            best_dsym = ds if best_dsym is None else min(best_dsym, ds)
    r = dict(N=N, n=n, E=E, E_over_n2=E / n**2, three_choice=best3, ns=best_ns,
             edge_ns=best_ens, alpha=alpha_weighted(g, w), delta=min_degree(g, w))
    r["min_3c_ns"] = min(best3, best_ns)
    r["min_all"] = min(x for x in (best3, best_ns, best_ens) if x is not None)
    if with_d2:
        r["D2"] = d2_exact(g, w)
    if with_dsym:
        r["dsym"] = best_dsym
        r["min_3c_dsym"] = min(best3, best_dsym)  # type: ignore[type-var]
    return r


def leaf3_constraints(r: dict) -> bool:
    """Leaf-3 numeric hypotheses (graph-level ones -- diam 2, not C5-hom,
    3-colourable -- are properties of the base graph and checked separately)."""
    n = r["n"]
    return (3 * n * n + 2 < r["E"] < 4 * n * n and r["alpha"] < 3 * n
            and 8 * r["delta"] <= 15 * n)


# ---------------------------------------------------------- saved examples
U_EDGES = [(0, 5), (0, 8), (0, 9), (0, 11), (0, 12), (1, 4), (1, 8), (1, 10), (1, 11),
           (2, 4), (2, 5), (2, 7), (2, 11), (3, 5), (3, 6), (3, 8), (3, 12), (4, 9),
           (4, 12), (5, 10), (6, 9), (6, 10), (6, 11), (7, 8), (7, 9), (7, 10), (7, 12)]
U = from_edges(13, U_EDGES)
W40 = [1, 5, 1, 6, 6, 5, 1, 1, 1, 1, 6, 1, 5]
W45 = [1, 6, 1, 6, 6, 6, 1, 1, 1, 3, 6, 1, 6]

U18_EDGES = [(0, 3), (0, 4), (0, 5), (0, 14), (0, 15), (0, 17), (1, 4), (1, 6), (1, 10), (1, 15),
             (1, 17), (2, 4), (2, 7), (2, 8), (2, 14), (2, 15), (3, 10), (3, 11), (3, 7), (4, 11),
             (4, 12), (4, 13), (5, 6), (5, 8), (5, 9), (5, 12), (5, 13), (6, 7), (6, 11), (6, 14),
             (7, 9), (7, 12), (7, 17), (8, 10), (8, 16), (8, 17), (9, 10), (9, 11), (9, 14), (9, 15),
             (10, 12), (10, 13), (11, 16), (11, 17), (12, 16), (13, 14), (13, 15), (13, 17), (14, 16), (15, 16)]
U18 = from_edges(18, U18_EDGES)
W105 = [14, 11, 1, 13, 4, 8, 14, 3, 3, 3, 14, 3, 2, 2, 4, 2, 1, 3]

H18_EDGES = [(0, 4), (0, 7), (0, 9), (0, 10), (0, 16), (1, 5), (1, 7), (1, 8), (1, 10), (1, 16),
             (2, 4), (2, 5), (2, 12), (2, 13), (2, 17), (3, 8), (3, 9), (3, 12), (3, 13), (3, 17),
             (4, 8), (4, 11), (4, 14), (5, 9), (5, 11), (5, 14), (6, 8), (6, 9), (6, 10), (6, 11),
             (6, 13), (6, 14), (7, 11), (7, 13), (7, 17), (8, 15), (9, 15), (10, 12), (10, 15),
             (11, 12), (11, 15), (12, 14), (13, 16), (14, 16), (14, 17), (15, 16), (15, 17)]
H18 = from_edges(18, H18_EDGES)
H18_COL = [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1, 2, 0, 0, 1, 2]
W330 = [40, 40, 12, 13, 37, 37, 18, 16, 36, 36, 18, 18, 1, 1, 2, 3, 1, 1]

L30_EDGES = [
    (0, 5), (0, 6), (0, 13), (0, 14), (0, 18), (0, 19), (0, 21),
    (1, 6), (1, 7), (1, 10), (1, 14), (1, 18), (1, 19), (1, 21),
    (2, 7), (2, 8), (2, 10), (2, 11), (2, 18), (2, 19), (2, 21), (2, 26), (2, 28),
    (3, 8), (3, 9), (3, 11), (3, 12), (3, 18), (3, 19), (3, 29),
    (4, 5), (4, 9), (4, 12), (4, 13), (4, 18), (4, 19), (4, 21), (4, 28),
    (5, 10), (5, 11), (5, 15), (5, 20), (5, 25), (5, 29),
    (6, 11), (6, 12), (6, 15), (6, 20), (6, 26), (6, 29),
    (7, 12), (7, 13), (7, 15), (7, 20), (7, 25), (7, 29),
    (8, 13), (8, 14), (8, 15), (8, 20), (8, 25),
    (9, 10), (9, 14), (9, 15), (9, 20), (9, 26), (9, 27),
    (10, 16), (10, 17), (10, 22),
    (11, 16), (11, 17), (11, 27),
    (12, 16), (12, 17), (12, 27),
    (13, 16), (13, 17), (13, 27),
    (14, 16), (14, 17), (14, 22), (14, 28),
    (15, 17), (15, 19), (15, 21), (15, 23), (15, 28),
    (16, 19), (16, 20), (16, 21), (16, 23), (16, 26),
    (17, 24), (17, 25), (17, 29),
    (18, 20), (18, 23), (18, 25), (18, 27),
    (19, 22), (19, 24), (19, 25),
    (20, 22), (20, 24),
    (21, 24), (21, 25), (21, 27), (21, 29),
    (22, 23), (22, 26), (22, 27), (22, 29),
    (23, 24), (24, 26), (24, 28), (25, 26), (25, 28), (27, 28), (28, 29),
]
L30 = from_edges(30, L30_EDGES)
L30_COL = [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 2, 1, 1, 2, 0, 0, 2, 0, 1, 2]
W6000 = [342, 342, 342, 342, 342, 338, 338, 338, 338, 338, 343, 342, 342, 342, 342,
         142, 145, 153, 154, 145, 141, 1, 1, 1, 1, 1, 1, 1, 1, 1]

G11_EDGES = [
    (0, 3), (1, 4), (2, 5), (0, 6), (1, 7), (2, 8),
    (0, 9), (1, 9), (2, 9), (0, 10), (1, 10), (2, 10),
    (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7),
]
G11 = from_edges(11, G11_EDGES)
G11_COL = [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 2]
W315 = [35, 35, 35, 30, 30, 30, 30, 30, 30, 15, 15]


# ----------------------------------------- explicit (vertex-level) checking
def blow_up(g: Graph, w: Sequence[int]) -> Tuple[Graph, List[int]]:
    blob = [i for i in range(len(g)) for _ in range(w[i])]
    N = len(blob)
    G: Graph = [set() for _ in range(N)]
    for x in range(N):
        for y in range(x + 1, N):
            if blob[y] in g[blob[x]]:
                G[x].add(y)
                G[y].add(x)
    return G, blob


def random_maximal_tf(k: int, rng: random.Random) -> Graph:
    """Random maximal triangle-free graph (random greedy edge insertion)."""
    g: Graph = [set() for _ in range(k)]
    pairs = [(a, b) for a in range(k) for b in range(a + 1, k)]
    rng.shuffle(pairs)
    for a, b in pairs:
        if not (g[a] & g[b]):
            g[a].add(b)
            g[b].add(a)
    return g
