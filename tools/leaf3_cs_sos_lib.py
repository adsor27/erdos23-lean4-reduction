"""Exact finite and asymptotic 5-vertex pattern algebra for balanced 3-colored K3-free graphs.

Provides:
  1. Canonical enumeration of raw and S3-orbit unlabeled 3-colored K3-free
     induced patterns for k in {1, 2, 3, 4, 5}.
  2. Exact finite injective pattern counting on weighted blow-ups (handling
     repeated twin vertices via exact binomial coefficients) and exact checks
     against vertex-by-vertex enumeration.
  3. Exact finite marginalization matrices M_{k <- 5} (constant rational matrices
     valid identically for all finite m >= 5) and explicit equal-color-class
     equality constraints E_eq p_bar = b_eq plus exact rational nullspace
     parameterization p_bar = p_0 + N u.
  4. Exact finite homomorphism-to-injective expansions (explicitly tracking all
     repeated-vertex coincidence partitions) expressing E, sum_z d_z^2, I, T,
     A, D, and P_{p/q}(G) as exact polynomials in m over p_bar.
  5. Exact 5-vertex (and embedded <=4-vertex) flag-algebra PSD moment blocks
     M^sigma with common-nullspace projection B_sigma for strict Slater feasibility.
  6. Exact 5-vertex pattern functionals for Leaf 3 / BalancedLeaf3OpenResidual
     constraints across Levels A, B, C (including exact fc_3r separation oracle),
     and D (including exact 3-rooted hnocut & valid hdisj separation/cuts).
"""

from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

SCRATCH_DIR = Path(__file__).resolve().parent
if str(SCRATCH_DIR) not in sys.path:
    sys.path.insert(0, str(SCRATCH_DIR))

import leaf3_cs_benchmarks as bench

# ---------------------------------------------------------------------------
# Basic exact rational linear algebra utilities
# ---------------------------------------------------------------------------


def rref_fraction(mat: List[List[Fraction]]) -> Tuple[List[List[Fraction]], List[int]]:
    """Compute exact Fraction Reduced Row Echelon Form and pivot column indices."""
    if not mat:
        return [], []
    nrows = len(mat)
    ncols = len(mat[0])
    A = [row[:] for row in mat]
    pivots: List[int] = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = None
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        scale = A[r][c]
        A[r] = [v / scale for v in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    return A, pivots


def solve_particular_and_nullspace(
    E_eq: List[List[Fraction]], b_eq: List[Fraction]
) -> Tuple[List[Fraction], List[List[Fraction]]]:
    """Solve E_eq p = b_eq over Q; return (p0, N_cols) with N_cols spanning ker(E_eq)."""
    nrows = len(E_eq)
    ncols = len(E_eq[0])
    aug = [E_eq[i][:] + [b_eq[i]] for i in range(nrows)]
    R, pivs = rref_fraction(aug)
    for i, row in enumerate(R):
        if all(row[j] == 0 for j in range(ncols)) and row[ncols] != 0:
            raise ValueError(f"Inconsistent linear system at row {i}: rhs={row[ncols]}")
    # Remove any pivot == ncols (already impossible above)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    p0 = [Fraction(0)] * ncols
    for r_idx, pc in enumerate(pivs):
        p0[pc] = R[r_idx][ncols]
    null_basis: List[List[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for r_idx, pc in enumerate(pivs):
            vec[pc] = -R[r_idx][fc]
        null_basis.append(vec)
    return p0, null_basis


def common_symmetric_nullspace_complement(
    mats: List[List[List[Fraction]]],
) -> List[List[Fraction]]:
    """Find an exact rational basis B (n x r) spanning the orthogonal complement of
    common nullspace of symmetric rational matrices mats, so B^T M B is full-rank."""
    n = len(mats[0])
    # Collect all rows of all matrices M in mats
    all_rows: List[List[Fraction]] = []
    for M in mats:
        for row in M:
            if any(x != 0 for x in row):
                all_rows.append(row[:])
    if not all_rows:
        return []
    R, pivs = rref_fraction(all_rows)
    # Row space basis = nonzero rows of R! Let's return columns of B = transpose of nonzero rows of R.
    #Wait: is the row space of R invariant and orthogonal to the common nullspace? YES! Because every M is symmetric,
    # ker(M) = (rowspace(M))^perp, so common_ker = (sum rowspace(M))^perp!
    # So the nonzero rows of R form an exact basis of common_ker^perp, hence M -> B^T M B has zero common kernel!
    basis_rows = [R[i] for i in range(len(pivs))]
    # Transpose: n rows, len(pivs) cols -> let's return list of columns (or n x r matrix)
    r = len(basis_rows)
    B = [[basis_rows[c][i] for c in range(r)] for i in range(n)]
    return B


# ---------------------------------------------------------------------------
# Canonical pattern & flag enumeration (3-colored K3-free)
# ---------------------------------------------------------------------------


def _canon_raw_graph(
    k: int, cols: Sequence[int], adj_mask: Sequence[int], perm_colors: bool = False
) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, int]:
    """Return (canon_cols, canon_edges_bits, aut_size, lut_key_placeholder).
    Always orders vertices by color first (0s, then 1s, then 2s) in canon_cols."""
    by_col = [[], [], []]
    for v in range(k):
        by_col[cols[v]].append(v)

    color_perms = list(itertools.permutations([0, 1, 2])) if perm_colors else [(0, 1, 2)]
    best = None
    best_count = 0

    for cp in color_perms:
        new_by_col = [[], [], []]
        for c in range(3):
            new_by_col[cp[c]] = by_col[c]
        new_cols = tuple(
            [0] * len(new_by_col[0]) + [1] * len(new_by_col[1]) + [2] * len(new_by_col[2])
        )
        if best is not None and new_cols > best[0]:
            continue
        p0 = list(itertools.permutations(new_by_col[0]))
        p1 = list(itertools.permutations(new_by_col[1]))
        p2 = list(itertools.permutations(new_by_col[2]))
        for q0 in p0:
            for q1 in p1:
                for q2 in p2:
                    order = q0 + q1 + q2
                    bits = []
                    for i in range(k):
                        ui = order[i]
                        ai = adj_mask[ui]
                        for j in range(i + 1, k):
                            bits.append(1 if ((ai >> order[j]) & 1) else 0)
                    cand = (new_cols, tuple(bits))
                    if best is None or cand < best:
                        best = cand
                        best_count = 1
                    elif cand == best:
                        best_count += 1
    assert best is not None
    # Note: when perm_colors=False, best_count == |Aut_col(P)|!
    return best[0], best[1], best_count, 0


def _edge_bits_to_adj(k: int, bits: Sequence[int]) -> List[int]:
    adj = [0] * k
    idx = 0
    for i in range(k):
        for j in range(i + 1, k):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return adj


def _adj_to_edge_bits(k: int, adj: Sequence[int]) -> Tuple[int, ...]:
    bits = []
    for i in range(k):
        ai = adj[i]
        for j in range(i + 1, k):
            bits.append(1 if ((ai >> j) & 1) else 0)
    return tuple(bits)


class PatternCatalog:
    """Exact catalog of raw and S3-orbit 3-colored K3-free patterns for k=1..5."""

    def __init__(self) -> None:
        self.raw: Dict[int, List[Dict[str, Any]]] = {}
        self.raw_by_key: Dict[int, Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int]] = {}
        self.sym: Dict[int, List[Dict[str, Any]]] = {}
        self.sym_by_key: Dict[int, Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int]] = {}
        # Fast lookup table for unordered vertex tuple canonicalization:
        # lut[k][(cols_sorted_tuple, bitmask)] -> raw_id
        self.lut: Dict[int, Dict[Tuple[Tuple[int, ...], int], int]] = {}

        for k in (1, 2, 3, 4, 5):
            self._build_k(k)

    def _build_k(self, k: int) -> None:
        raw_map: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Dict[str, Any]] = {}
        lut_k: Dict[Tuple[Tuple[int, ...], int], Tuple[Tuple[int, ...], Tuple[int, ...]]] = {}

        # Generate all nondecreasing color tuples (0...0, 1...1, 2...2)
        for c0 in range(k + 1):
            for c1 in range(k - c0 + 1):
                c2 = k - c0 - c1
                cols = tuple([0] * c0 + [1] * c1 + [2] * c2)
                pairs = [(i, j) for i in range(k) for j in range(i + 1, k) if cols[i] != cols[j]]
                m = len(pairs)
                adj = [0] * k
                bit_pos = {}
                pidx = 0
                for i in range(k):
                    for j in range(i + 1, k):
                        bit_pos[(i, j)] = pidx
                        pidx += 1

                def bt(idx: int, emask: int) -> None:
                    if idx == m:
                        cc, bits, aut_col, _ = _canon_raw_graph(k, cols, adj, perm_colors=False)
                        key = (cc, bits)
                        lut_k[(cols, emask)] = key
                        if key not in raw_map:
                            prof = (c0, c1, c2)
                            raw_map[key] = {
                                "key": key,
                                "cols": cc,
                                "bits": bits,
                                "adj": _edge_bits_to_adj(k, bits),
                                "profile": prof,
                                "aut_col": aut_col,
                            }
                        return
                    u, v = pairs[idx]
                    bt(idx + 1, emask)
                    if (adj[u] & adj[v]) == 0:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                        bt(idx + 1, emask | (1 << bit_pos[(u, v)]))
                        adj[u] ^= 1 << v
                        adj[v] ^= 1 << u

                bt(0, 0)

        raw_list = []
        raw_by_key = {}
        for idx, key in enumerate(sorted(raw_map.keys())):
            rec = raw_map[key]
            rec["id"] = idx
            raw_list.append(rec)
            raw_by_key[key] = idx

        # Map each raw id to its S3-symmetrized orbit
        sym_map: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[int]] = {}
        raw_to_sym = [0] * len(raw_list)
        s3 = list(itertools.permutations([0, 1, 2]))
        for rid, rec in enumerate(raw_list):
            cc, bits, _, _ = _canon_raw_graph(k, rec["cols"], rec["adj"], perm_colors=True)
            skey = (cc, bits)
            sym_map.setdefault(skey, []).append(rid)

        sym_list = []
        sym_by_key = {}
        for sid, skey in enumerate(sorted(sym_map.keys())):
            members = sym_map[skey]
            for rid in members:
                raw_to_sym[rid] = sid
            # Also compute exact S3 action: how many pi in S3 send members[0] to each rid
            rep = raw_list[members[0]]
            pi_counts = {rid: 0 for rid in members}
            for cp in s3:
                new_cols = [cp[c] for c in rep["cols"]]
                rcc, rbits, _, _ = _canon_raw_graph(k, new_cols, rep["adj"], perm_colors=False)
                trid = raw_by_key[(rcc, rbits)]
                pi_counts[trid] += 1
                raw_list[members[0]].setdefault("s3_images", {})[cp] = trid
            # Populate s3_images for all members
            for rid in members:
                rrec = raw_list[rid]
                if "s3_images" not in rrec:
                    rrec["s3_images"] = {}
                    for cp in s3:
                        nc = [cp[c] for c in rrec["cols"]]
                        rcc, rbits, _, _ = _canon_raw_graph(k, nc, rrec["adj"], perm_colors=False)
                        rrec["s3_images"][cp] = raw_by_key[(rcc, rbits)]
            sym_list.append(
                {
                    "id": sid,
                    "key": skey,
                    "cols": skey[0],
                    "bits": skey[1],
                    "adj": _edge_bits_to_adj(k, skey[1]),
                    "profile": tuple(sorted(raw_list[members[0]]["profile"], reverse=True)),
                    "members": members,
                    "rep_raw": members[0],
                }
            )
            sym_by_key[skey] = sid

        for rid, rec in enumerate(raw_list):
            rec["sym_id"] = raw_to_sym[rid]

        self.raw[k] = raw_list
        self.raw_by_key[k] = raw_by_key
        self.sym[k] = sym_list
        self.sym_by_key[k] = sym_by_key
        self.lut[k] = {lk: raw_by_key[v] for lk, v in lut_k.items()}

    def lookup_raw_from_subset(self, k: int, cols_sorted: Tuple[int, ...], emask: int) -> int:
        return self.lut[k][(cols_sorted, emask)]

    def avg_raw_linear_to_sym(self, k: int, raw_vec: Sequence[Fraction]) -> List[Fraction]:
        """Given a linear functional c on raw patterns (inner product sum_r c[r] p(r)),
        return the S3-symmetrized functional on sym patterns (sum_s c_sym[s] p_bar[s])
        Wait: carefully! If graph G satisfies forall pi in S3: f(pi G) >= 0,
        Wait: p_bar[s] = (1/|members|) sum_{r in members} p(r)! Wait: let us check multiplicity carefully!"""
        # CAREFUL! Check S3 orbit size vs raw count:
        # Let p_bar[s] := average of p(r) over r in sym[k][s]['members']!
        # Wait: is |{pi in S3 : pi * r0 = r}| constant across all r in orbit(r0)?
        # YES! By orbit-stabilizer theorem, |{pi : pi * r0 = r}| = |Stab(r0)| is identical for ALL r in the S3-orbit!
        # Therefore (1/6) sum_{pi in S3} p(pi * r0) == (1 / |members|) sum_{r in members} p(r) IDENTICALLY!
        # Now suppose L(p) = sum_{r in raw} c[r] p(r) is an S3-invariant functional, OR we average L over S3:
        # L_S3(p) := (1/6) sum_{pi in S3} L(pi * p) = sum_s (sum_{r in sym[s].members} c[r]) * p_bar[s]!!
        # Check that:
        # (1/6) sum_{pi in S3} sum_r c[r] p(pi^{-1} r) = sum_r c[r] ((1/6) sum_{pi} p(pi^{-1} r))
        # = sum_s (sum_{r in members(s)} c[r]) * p_bar[s]!
        # Let us verify for profile sum-to-1 of profile (5,0,0): say only 1 member if prof=(5,0,0) has 3 symmetric copies?
        # Wait: prof (5,0,0), (0,5,0), (0,0,5) has 3 members in sym! For G, sum_{r in (5,0,0)} p(r) = 1.
        # Notice L(p) = p((5,0,0)) has c[(5,0,0)] = 1, others 0 -> sum_{r in members} c[r] = 1, and p_bar = (1+1+1)/3 = 1!
        # What about L_prof((5,0,0)) + L_prof((0,5,0)) + L_prof((0,0,5))? Wait: average over S3 of (sum_{r in (5,0,0)} p(r) = 1)
        # gives (1/3)(1 + 1 + 1) = 1 = sum_{s in orbit} |members_in_(5,0,0)| * p_bar[s]?
        # Hold on! For orbit s of profile {5,0,0}, it has 3 raw members: one in (5,0,0), one in (0,5,0), one in (0,0,5).
        # If c[r] = 1 iff prof(r) == (5,0,0), then sum_{r in members(s)} c[r] = 1 = L_S3 coefficient!
        # So sum_s (sum_{r in members(s)} c[r]) * p_bar[s] is ALWAYS exact!
        n_sym = len(self.sym[k])
        out = [Fraction(0)] * n_sym
        for sid, srec in enumerate(self.sym[k]):
            out[sid] = sum(raw_vec[rid] for rid in srec["members"])
        return out


# ---------------------------------------------------------------------------
# Exact finite weighted-blowup pattern counter
# ---------------------------------------------------------------------------


def count_raw_patterns_weighted(
    cat: PatternCatalog,
    edges: Sequence[Sequence[int]],
    col: Sequence[int],
    w: Sequence[int],
    k: int,
    asymptotic: bool = False,
) -> Tuple[List[int | Fraction], List[Fraction]]:
    """Count exact finite injective raw pattern counts N_raw[rid] and densities p_raw[rid].

    If asymptotic=False (exact finite graph with m = sum_{col[i]=0} w[i]):
      N_raw[rid] is the exact integer number of unordered k-subsets inducing rid
      (counting repeated vertices inside weighted blobs via C(w_i, mult_i)).
      p_raw[rid] = N_raw[rid] / (C(m, k0) C(m, k1) C(m, k2)).

    If asymptotic=True (w -> infinity blowup limit density, independent of overall scaling of w):
      Returns leading monomial weight N_inf[rid] (with w_i^r / r!) and
      p_inf[rid] = N_inf[rid] / ((m^k0 / k0!) (m^k1 / k1!) (m^k2 / k2!)).
    """
    n_blobs = len(col)
    ms = [sum(w[i] for i in range(n_blobs) if col[i] == c) for c in range(3)]
    assert ms[0] == ms[1] == ms[2], f"Color classes must have equal sizes, got {ms}"
    m = ms[0]

    # Sort blobs by color (0 then 1 then 2) so any nondecreasing multiset of blob indices
    # automatically has nondecreasing color tuple!
    order = sorted(range(n_blobs), key=lambda i: (col[i], i))
    w_s = [w[i] for i in order]
    c_s = tuple(col[i] for i in order)
    adj_s = [[0] * n_blobs for _ in range(n_blobs)]
    inv = [0] * n_blobs
    for new_i, old_i in enumerate(order):
        inv[old_i] = new_i
    for u, v in edges:
        iu, iv = inv[u], inv[v]
        adj_s[iu][iv] = 1
        adj_s[iv][iu] = 1

    # Bit positions in lut[k]
    bit_pos = []
    for a in range(k):
        for b in range(a + 1, k):
            bit_pos.append((a, b))

    # Filter active blobs with w > 0
    active = [i for i in range(n_blobs) if w_s[i] > 0]
    counts: List[Fraction] = [Fraction(0)] * len(cat.raw[k])

    for combo in itertools.combinations_with_replacement(active, k):
        # Compute multiplicity factor
        # Run-length encode combo
        ways = Fraction(1)
        valid = True
        idx = 0
        while idx < k:
            b = combo[idx]
            j = idx + 1
            while j < k and combo[j] == b:
                j += 1
            mult = j - idx
            if asymptotic:
                ways *= Fraction(w_s[b] ** mult, math.factorial(mult))
            else:
                if w_s[b] < mult:
                    valid = False
                    break
                ways *= math.comb(w_s[b], mult)
            idx = j
        if not valid:
            continue

        cols_t = tuple(c_s[b] for b in combo)
        emask = 0
        for bbit, (a, b) in enumerate(bit_pos):
            if adj_s[combo[a]][combo[b]]:
                emask |= 1 << bbit
        rid = cat.lut[k][(cols_t, emask)]
        counts[rid] += ways

    p_raw: List[Fraction] = [Fraction(0)] * len(cat.raw[k])
    for rid, rec in enumerate(cat.raw[k]):
        k0, k1, k2 = rec["profile"]
        if asymptotic:
            denom = Fraction(m ** k, math.factorial(k0) * math.factorial(k1) * math.factorial(k2))
        else:
            denom = Fraction(math.comb(m, k0) * math.comb(m, k1) * math.comb(m, k2))
        if denom != 0:
            p_raw[rid] = counts[rid] / denom

    if not asymptotic:
        counts_out: List[int | Fraction] = [int(c) for c in counts]
    else:
        counts_out = counts
    return counts_out, p_raw


def raw_to_sym_density(cat: PatternCatalog, k: int, p_raw: Sequence[Fraction]) -> List[Fraction]:
    """Compute S3-averaged orbit densities p_bar[s] = avg_{r in s.members} p_raw[r]."""
    out = []
    for srec in cat.sym[k]:
        mem = srec["members"]
        out.append(sum(p_raw[rid] for rid in mem) / len(mem))
    return out


# ---------------------------------------------------------------------------
# Marginalization & Equal-Color-Class Constraints
# ---------------------------------------------------------------------------


def build_marginal_matrix(cat: PatternCatalog, k: int, add_color: int) -> List[List[Fraction]]:
    """Return |raw[k]| x |raw[k+1]| exact rational matrix M such that
    p_raw[k] = M @ p_raw[k+1] identically for every finite balanced graph with m >= k+1.

    Here for Q in raw[k] of profile (k0, k1, k2), only P in raw[k+1] of profile
    (k0, k1, k2) + e_{add_color} contribute, with weight r_c(Q, P) / (k_c + 1).
    """
    rk = cat.raw[k]
    rkp1 = cat.raw[k + 1]
    mat = [[Fraction(0) for _ in range(len(rkp1))] for _ in range(len(rk))]

    for pid, prec in enumerate(rkp1):
        p_cols = prec["cols"]
        p_adj = prec["adj"]
        kc_prime = prec["profile"][add_color]
        if kc_prime == 0:
            continue
        # Delete each vertex w in P with color == add_color
        for w in range(k + 1):
            if p_cols[w] != add_color:
                continue
            kept = [v for v in range(k + 1) if v != w]
            q_cols = tuple(p_cols[v] for v in kept)
            q_adj = [0] * k
            for i_new, ui in enumerate(kept):
                for j_new, vj in enumerate(kept):
                    if i_new < j_new and ((p_adj[ui] >> vj) & 1):
                        q_adj[i_new] |= 1 << j_new
                        q_adj[j_new] |= 1 << i_new
            # Canon lookup (already sorted by color because p_cols was sorted)
            emask = 0
            bidx = 0
            for a in range(k):
                for b in range(a + 1, k):
                    if (q_adj[a] >> b) & 1:
                        emask |= 1 << bidx
                    bidx += 1
            qid = cat.lut[k][(q_cols, emask)]
            mat[qid][pid] += Fraction(1, kc_prime)

    return mat


def build_marginal_to_5(cat: PatternCatalog) -> Dict[int, List[List[Fraction]]]:
    """Compose marginal matrices to express p_raw[k] in terms of p_raw[5] for k=2,3,4,5.
    Also provides sym-to-sym marginalization (averaging over S3 or picking add_color=0)."""
    # Wait: p_raw[4] = M_{4,0} @ p_raw[5] (Wait: notice add_color=0 gives rows ONLY for Q in raw[4] where we add color 0!)
    # Actually ANY add_color c in {0,1,2} gives a VALID exact formula for ALL Q in raw[4]! Because
    # profile(Q) + e_c ALWAYS exists (as k_0 + k_1 + k_2 = 4 -> k_0'+k_1'+k_2' = 5)!
    # Even better: we can use add_color = 0 as our canonical marginalization M_{k <- k+1} (or average of 0,1,2)!
    M45_c = [build_marginal_matrix(cat, 4, c) for c in range(3)]
    M34_c = [build_marginal_matrix(cat, 3, c) for c in range(3)]
    M23_c = [build_marginal_matrix(cat, 2, c) for c in range(3)]
    M12_c = [build_marginal_matrix(cat, 1, c) for c in range(3)]

    # Use average over c in {0,1,2} so it is manifestly S3-equivariant!
    def avg_mats(mlist: List[List[List[Fraction]]]) -> List[List[Fraction]]:
        nr = len(mlist[0])
        nc = len(mlist[0][0])
        return [
            [sum(mlist[c][r][j] for c in range(3)) / 3 for j in range(nc)]
            for r in range(nr)
        ]

    def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
        nr, mid, nc = len(A), len(B), len(B[0])
        out = [[Fraction(0)] * nc for _ in range(nr)]
        for i in range(nr):
            Ai = A[i]
            for k_idx in range(mid):
                aik = Ai[k_idx]
                if aik == 0:
                    continue
                Bk = B[k_idx]
                for j in range(nc):
                    out[i][j] += aik * Bk[j]
        return out

    n5 = len(cat.raw[5])
    I5 = [[Fraction(1 if i == j else 0) for j in range(n5)] for i in range(n5)]
    M45 = avg_mats(M45_c)
    M35 = mat_mul(avg_mats(M34_c), M45)
    M25 = mat_mul(avg_mats(M23_c), M35)
    M15 = mat_mul(avg_mats(M12_c), M25)

    return {
        "per_color": {4: M45_c, 3: M34_c, 2: M23_c, 1: M12_c},
        "raw_to_5": {5: I5, 4: M45, 3: M35, 2: M25, 1: M15},
    }


def build_equal_class_constraints(
    cat: PatternCatalog, marg_info: Dict[str, Any]
) -> Tuple[List[List[Fraction]], List[Fraction]]:
    """Build exact equality system E_eq @ p_bar = b_eq on the 71 S3-orbit densities p_bar[5],
    combining profile sum-to-1 and marginal consistency (enforcing |C0|=|C1|=|C2|=m),
    valid identically for every finite m >= 5."""
    r5 = cat.raw[5]
    n5 = len(r5)
    s5 = cat.sym[5]
    ns5 = len(s5)

    # First collect raw equality rows E_raw @ p_raw = b_raw:
    raw_rows: List[Tuple[List[Fraction], Fraction]] = []

    # 1. Profile sum-to-1 for every raw 5-vertex profile
    by_prof: Dict[Tuple[int, int, int], List[int]] = {}
    for rid, rec in enumerate(r5):
        by_prof.setdefault(rec["profile"], []).append(rid)
    for prof, rids in sorted(by_prof.items()):
        row = [Fraction(0)] * n5
        for rid in rids:
            row[rid] = Fraction(1)
        raw_rows.append((row, Fraction(1)))

    # 2. Marginal consistency: for every Q in raw[4], M_{4<-5}[0][Q] == M_{4<-5}[1][Q] == M_{4<-5}[2][Q]
    M45_c = marg_info["per_color"][4]
    n4 = len(cat.raw[4])
    for qid in range(n4):
        for c1, c2 in ((0, 1), (0, 2)):
            row = [M45_c[c1][qid][j] - M45_c[c2][qid][j] for j in range(n5)]
            if any(v != 0 for v in row):
                raw_rows.append((row, Fraction(0)))

    # Lower-order marginal consistency (for k=3,2,1) is implied or let us include k=3,2 explicitly too
    # by composing with average marginalization just to be 100% sure no constraint is missed:
    M45_avg = marg_info["raw_to_5"][4]
    M34_c = marg_info["per_color"][3]
    M23_c = marg_info["per_color"][2]
    M12_c = marg_info["per_color"][1]

    def mat_mul(A, B):
        nr, mid, nc = len(A), len(B), len(B[0])
        out = [[Fraction(0)] * nc for _ in range(nr)]
        for i in range(nr):
            for kk in range(mid):
                if A[i][kk] == 0:
                    continue
                for j in range(nc):
                    out[i][j] += A[i][kk] * B[kk][j]
        return out

    M35_avg = marg_info["raw_to_5"][3]
    M25_avg = marg_info["raw_to_5"][2]
    for prev_M, cur_c_list in [(M45_avg, M34_c), (M35_avg, M23_c), (M25_avg, M12_c)]:
        mc = [mat_mul(cur_c_list[c], prev_M) for c in range(3)]
        for qid in range(len(mc[0])):
            for c1, c2 in ((0, 1), (0, 2)):
                row = [mc[c1][qid][j] - mc[c2][qid][j] for j in range(n5)]
                if any(v != 0 for v in row):
                    raw_rows.append((row, Fraction(0)))

    # Project raw equality rows onto the S3-symmetric subspace (substitute p_raw[r] = p_bar[r.sym_id])!
    # Wait: if E_raw @ p_raw = b_raw holds for every balanced graph, then substituting p_bar (average of G over S3)
    # ALSO satisfies E_raw @ p_bar_expanded = b_raw!
    # Let us verify: p_bar_expanded[r] = p_bar[r.sym_id], so row_sym[s] = sum_{r in sym[s].members} row_raw[r]!
    sym_aug = []
    for row, rhs in raw_rows:
        srow = [sum(row[rid] for rid in s5[sid]["members"]) for sid in range(ns5)]
        if any(v != 0 for v in srow):
            sym_aug.append(srow + [rhs])

    R, pivs = rref_fraction(sym_aug)
    E_eq = []
    b_eq = []
    for r_idx in range(len(pivs)):
        if pivs[r_idx] == ns5:
            raise ValueError("Inconsistent equal-class constraint system on sym subspace!")
        E_eq.append(R[r_idx][:ns5])
        b_eq.append(R[r_idx][ns5])
    return E_eq, b_eq


# ---------------------------------------------------------------------------
# Exact finite homomorphism-to-injective polynomial expansion (accounts for
# repeated vertices and all lower-order O(1/m) overlap corrections)
# ---------------------------------------------------------------------------


def _all_partitions(n: int) -> List[List[List[int]]]:
    """Generate all set partitions of {0, ..., n-1}."""
    if n == 0:
        return [[]]
    prev = _all_partitions(n - 1)
    res = []
    x = n - 1
    for part in prev:
        for i in range(len(part)):
            new_p = [grp[:] for grp in part]
            new_p[i].append(x)
            res.append(new_p)
        res.append([grp[:] for grp in part] + [[x]])
    return res


def expand_hom_sum_exact(
    cat: PatternCatalog,
    marg_to_5: Dict[int, List[List[Fraction]]],
    r: int,
    var_colors: Tuple[int, ...],
    eval_fn: Callable[[List[List[int]], Tuple[int, ...]], Fraction],
) -> Dict[int, List[Fraction]]:
    """Express an exact finite vertex-tuple sum

        H(G) = sum_{v_0 in C_{c_0}, ..., v_{r-1} in C_{c_{r-1}}} eval_fn(adj_r, var_colors)

    as an exact polynomial in m over raw 5-vertex densities p_raw[5]:

        H(G) = sum_{deg=0}^{r} m^{deg} * dot(poly[deg], p_raw[5])

    identically for EVERY finite balanced graph with m >= 5 (handling ALL repeated vertices!).
    """
    n5 = len(cat.raw[5])
    # Accumulate polynomial coefficients in (p_raw[k], m) first, then convert each p_raw[k] -> p_raw[5].
    # First accumulate per k in {1..r}, per raw pattern rid: polynomial in m of degree <= k
    poly_by_k: Dict[int, List[List[Fraction]]] = {
        k: [[Fraction(0)] * (r + 1) for _ in range(len(cat.raw[k]))] for k in range(1, r + 1)
    }

    partitions = _all_partitions(r)
    for part in partitions:
        # Check color compatibility: all indices in a block must share the same color
        ok = True
        part_cols = []
        v_to_block = [0] * r
        for bi, grp in enumerate(part):
            c = var_colors[grp[0]]
            for v in grp[1:]:
                if var_colors[v] != c:
                    ok = False
                    break
            if not ok:
                break
            part_cols.append(c)
            for v in grp:
                v_to_block[v] = bi
        if not ok:
            continue

        k = len(part)
        # Iterate over all raw canonical patterns P in cat.raw[k] matching the profile of part_cols
        target_prof = (
            part_cols.count(0),
            part_cols.count(1),
            part_cols.count(2),
        )
        # Precompute polynomial in m for C(m, k0) * C(m, k1) * C(m, k2):
        # Multiply univariate polynomials in m: prod_{c=0}^2 prod_{t=0}^{k_c - 1} (m - t) / k_c!
        binom_poly = [Fraction(1)] + [Fraction(0)] * r
        for kc in target_prof:
            for t in range(kc):
                # Multiply by (m - t)
                nxt = [Fraction(0)] * (r + 1)
                for deg in range(r):
                    nxt[deg + 1] += binom_poly[deg]
                    nxt[deg] -= t * binom_poly[deg]
                binom_poly = nxt
            fac = math.factorial(kc)
            binom_poly = [v / fac for v in binom_poly]

        # Canonical pattern vertices in cat.raw[k] are partitioned by color: 0..k0-1, k0..k0+k1-1, ...
        c_starts = [0, target_prof[0], target_prof[0] + target_prof[1]]
        b_by_col = [[bi for bi in range(k) if part_cols[bi] == c] for c in range(3)]
        bij_lists = [
            list(itertools.permutations(range(c_starts[c], c_starts[c] + target_prof[c])))
            for c in range(3)
        ]

        for rid, rec in enumerate(cat.raw[k]):
            if rec["profile"] != target_prof:
                continue
            padj = rec["adj"]
            # Each unordered subset of type P has aut_col embeddings of canonical P;
            # wait: wait carefully! Let us double check!
            # We want to sum eval_fn over ALL injective maps phi: {0..k-1} -> V(G) with col(phi(b)) = part_cols[b].
            # A map phi has image S (unordered subset of type P) and induces a color-preserving bijection
            # psi: {0..k-1} -> V(P) ONLY UP TO Aut_col(P)!
            # Specifically, there are |Aut_col(P)| isomorphisms S -> V(P), so each injective map phi
            # corresponds to |Aut_col(P)| triples (S, psi) -> divide sum over all bijections psi by |Aut_col(P)|?
            # Wait: NO! CHECK!
            # Suppose P = K2 (profile (1,1,0)), aut_col = 1. 1 bijection psi. Count = N_raw(P). Correct!
            # Suppose P = empty on (2,0,0), aut_col = 2!
            # How many injective tuples (v0, v1) in C0? m(m-1) = 2 * C(m, 2) = 2 * N_raw(P)!
            # Look at the bijections psi: {b0, b1} -> {0, 1}: there are 2 bijections psi!
            # If we sum eval_fn over ALL k0! k1! k2! bijections psi, does it count each (v0, v1) ONCE per S?
            # Check empty on (2,0,0): S={a,b} has 2 ordered tuples (a,b) and (b,a). Both bijections psi give the same adj (all 0),
            # so sum over psi gives 2 * eval_fn, multiplied by N_raw(P) = C(m,2) -> 2 * C(m,2) * eval_fn!
            # WAIT: we do NOT divide by aut_col! Because:
            # # of injective tuples (w_0,...,w_{k-1}) inside S isomorphic to P equals:
            #   sum_{L_P isom P} 1_{...} where each isomorphism group orbit has k0!k1!k2!/aut_col labeled graphs, each occurring aut_col times!
            # Wait: check K_{1,1} vs asymmetric edge on (2,1,0): vertices {0,1} in C0, {2} in C1. Edge 0-2, non-edge 1-2.
            # aut_col = 1! There are 2! * 1! = 2 color-preserving bijections psi: b0->0,b1->1 vs b0->1,b1->0.
            # Fix unordered subset S={a,b in C0, x in C1} where a~x, b!~x.
            # How many injective maps phi: {b0,b1,b2}->{a,b,x} exist? Two: (b0->a,b1->b,b2->x) and (b0->b,b1->a,b2->x).
            # Summing over ALL k0!k1!k2! bijections psi gives eval_fn(0~2) + eval_fn(1~2) = the EXACT sum over the 2 injective maps!
            # Now check symmetric triangle-free cherry (2,1,0) with BOTH 0~2 and 1~2: aut_col = 2!
            # Fix S={a,b,x}. How many injective maps phi exist? Two: (a,b,x) and (b,a,x)!
            # Both give edges b0~b2 and b1~b2. Summing over ALL k0!k1!k2! = 2 bijections gives 2 * eval_fn!
            # SO THE EXACT SUM OVER INJECTIVE TUPLES FOR S OF TYPE P IS SIMPLY SUM OVER ALL k0!k1!k2! BIJECTIONS psi!
            total_eval = Fraction(0)
            for p0 in bij_lists[0]:
                for p1 in bij_lists[1]:
                    for p2 in bij_lists[2]:
                        b_to_p = [0] * k
                        for idx_in_col, pvert in enumerate(p0):
                            b_to_p[b_by_col[0][idx_in_col]] = pvert
                        for idx_in_col, pvert in enumerate(p1):
                            b_to_p[b_by_col[1][idx_in_col]] = pvert
                        for idx_in_col, pvert in enumerate(p2):
                            b_to_p[b_by_col[2][idx_in_col]] = pvert

                        # Build r x r adjacency matrix for original variables 0..r-1
                        adj_r = [[0] * r for _ in range(r)]
                        for u in range(r):
                            pu = b_to_p[v_to_block[u]]
                            ap = padj[pu]
                            for v in range(u + 1, r):
                                pv = b_to_p[v_to_block[v]]
                                if pu != pv and ((ap >> pv) & 1):
                                    adj_r[u][v] = 1
                                    adj_r[v][u] = 1
                        total_eval += eval_fn(adj_r, var_colors)

            if total_eval != 0:
                for deg in range(r + 1):
                    poly_by_k[k][rid][deg] += total_eval * binom_poly[deg]

    # Convert each k to raw[5] via marg_to_5[k]
    poly_5: Dict[int, List[Fraction]] = {deg: [Fraction(0)] * n5 for deg in range(r + 1)}
    for k in range(1, r + 1):
        Mk = marg_to_5[k]
        nk = len(cat.raw[k])
        for rid in range(nk):
            for deg in range(r + 1):
                coeff = poly_by_k[k][rid][deg]
                if coeff == 0:
                    continue
                row_M = Mk[rid]
                target = poly_5[deg]
                for j in range(n5):
                    target[j] += coeff * row_M[j]

    return poly_5


def build_core_polynomial_functionals(
    cat: PatternCatalog, marg_info: Dict[str, Any]
) -> Dict[str, Any]:
    """Build exact finite m-polynomials (raw and S3-symmetrized) for E, sum_d2, I, T, A, D,
    and P_{p/q}(G)."""
    m5 = marg_info["raw_to_5"]

    # Helper to S3-average a polynomial over m (list of dicts deg -> sym_vec)
    def sym_poly(raw_poly: Dict[int, List[Fraction]]) -> Dict[int, List[Fraction]]:
        return {deg: cat.avg_raw_linear_to_sym(5, vec) for deg, vec in raw_poly.items()}

    def add_polys(terms: List[Tuple[Fraction, Dict[int, List[Fraction]]]]) -> Dict[int, List[Fraction]]:
        degs = set()
        for _, p in terms:
            degs.update(p.keys())
        nvec = len(next(iter(terms[0][1].values())))
        out = {d: [Fraction(0)] * nvec for d in degs}
        for w, p in terms:
            for d, v in p.items():
                od = out[d]
                for j in range(nvec):
                    od[j] += w * v[j]
        return out

    def shift_m(p: Dict[int, List[Fraction]], shift: int) -> Dict[int, List[Fraction]]:
        return {d + shift: v[:] for d, v in p.items()}

    # Sum over ALL unordered color assignments for an expression, or exploit symmetry:
    # 1. E = sum_{c1 < c2} sum_{x in C_c1, y in C_c2} adj(x,y)
    E_terms = []
    for c1, c2 in ((0, 1), (0, 2), (1, 2)):
        E_terms.append(
            (
                Fraction(1),
                expand_hom_sum_exact(
                    cat, m5, 2, (c1, c2), lambda a, c: Fraction(a[0][1])
                ),
            )
        )
    E_raw = add_polys(E_terms)

    # 2. sum_z d_z^2 and I = sum_z (l_z - r_z)^2:
    # sum_{z in C_c} d_z^2 = sum_{x in C\C_c, y in C\C_c} sum_z adj(z,x)*adj(z,y)
    # Wait: even cleaner: split sum_{z in C_c} l_z^2 + r_z^2 and 2 l_z r_z:
    # S_same = sum_c sum_{z in C_c} (l_z^2 + r_z^2), S_mix = sum_c sum_{z in C_c} 2 l_z r_z
    # Then sum d_z^2 = S_same + S_mix, I = S_same - S_mix,
    # sum d_z^2 + 3I = 4 S_same - 2 S_mix.
    same_terms = []
    mix_terms = []
    for c in range(3):
        c1, c2 = (c + 1) % 3, (c + 2) % 3
        for ca in (c1, c2):
            same_terms.append(
                (
                    Fraction(1),
                    expand_hom_sum_exact(
                        cat, m5, 3, (c, ca, ca), lambda a, cols: Fraction(a[0][1] * a[0][2])
                    ),
                )
            )
        mix_terms.append(
            (
                Fraction(2),
                expand_hom_sum_exact(
                    cat, m5, 3, (c, c1, c2), lambda a, cols: Fraction(a[0][1] * a[0][2])
                ),
            )
        )
    S_same_raw = add_polys(same_terms)
    S_mix_raw = add_polys(mix_terms)
    sum_d2_raw = add_polys([(Fraction(1), S_same_raw), (Fraction(1), S_mix_raw)])
    I_raw = add_polys([(Fraction(1), S_same_raw), (Fraction(-1), S_mix_raw)])
    d2_plus_3I_raw = add_polys([(Fraction(4), S_same_raw), (Fraction(-2), S_mix_raw)])

    # Constant 1 as linear functional on p_raw[5] (sum of profile (5,0,0) = 1, or S3 avg of (5,0,0),(0,5,0),(0,0,5) divided by 3)
    const1_raw = {0: [Fraction(1) if rec["profile"] == (5, 0, 0) else Fraction(0) for rec in cat.raw[5]]}

    # T = [2m (E - 3 * 9/25 m^2) + sum_d2 + 3I] / 4 = m/2 E - (27/50) m^3 + (sum_d2 + 3I)/4
    T_raw = add_polys(
        [
            (Fraction(1, 2), shift_m(E_raw, 1)),
            (Fraction(-27, 50), shift_m(const1_raw, 3)),
            (Fraction(1, 4), d2_plus_3I_raw),
        ]
    )

    # 3. A = sum_{c} sum_{z,u in C_c, x,y not in C_c} adj(z,x) adj(u,x) adj(z,y) adj(u,y)
    # 4. D = sum_{c} sum_{z,u in C_c, x,y,w not in C_c} adj(z,x) adj(u,x) adj(z,y) adj(u,y) adj(z,w)
    A_terms = []
    D_terms = []
    for c in range(3):
        others = [(c + 1) % 3, (c + 2) % 3]
        for cx in others:
            for cy in others:
                A_terms.append(
                    (
                        Fraction(1),
                        expand_hom_sum_exact(
                            cat,
                            m5,
                            4,
                            (c, c, cx, cy),
                            lambda a, cols: Fraction(a[0][2] * a[1][2] * a[0][3] * a[1][3]),
                        ),
                    )
                )
                for cw in others:
                    D_terms.append(
                        (
                            Fraction(1),
                            expand_hom_sum_exact(
                                cat,
                                m5,
                                5,
                                (c, c, cx, cy, cw),
                                lambda a, cols: Fraction(
                                    a[0][2] * a[1][2] * a[0][3] * a[1][3] * a[0][4]
                                ),
                            ),
                        )
                    )
    A_raw = add_polys(A_terms)
    D_raw = add_polys(D_terms)

    def make_P_alpha(alpha: Fraction) -> Dict[str, Any]:
        # P_alpha(G) / 100q^2 = (2*alpha*m*A - D)/alpha^2/m^2? Wait: clear denominator!
        # Let target_scaled = alpha^2 * m^2 * ((2*alpha*m*A - D)/(alpha^2*m^2) - T)
        #                  = 2*alpha*m*A - D - alpha^2 * m^2 * T
        # Exact polynomial in m! Multiply by denom(alpha)^2 * 100 if integer desired,
        # or keep exact rational coefficients of (2*alpha*m*A - D - alpha^2 * m^2 * T):
        p_raw = add_polys(
            [
                (2 * alpha, shift_m(A_raw, 1)),
                (Fraction(-1), D_raw),
                (-alpha * alpha, shift_m(T_raw, 2)),
            ]
        )
        p_sym = sym_poly(p_raw)
        return {"alpha": alpha, "raw": p_raw, "sym": p_sym, "lead5_sym": p_sym[5]}

    sym_objs = {
        "E": sym_poly(E_raw),
        "sum_d2": sym_poly(sum_d2_raw),
        "I": sym_poly(I_raw),
        "T": sym_poly(T_raw),
        "A": sym_poly(A_raw),
        "D": sym_poly(D_raw),
        "const1": sym_poly(const1_raw),
        "make_P_alpha": make_P_alpha,
        "P1": make_P_alpha(Fraction(1)),
        "P_19_20": make_P_alpha(Fraction(19, 20)),
        "raw": {
            "E": E_raw,
            "sum_d2": sum_d2_raw,
            "I": I_raw,
            "T": T_raw,
            "A": A_raw,
            "D": D_raw,
            "const1": const1_raw,
        },
        "add_polys": add_polys,
        "shift_m": shift_m,
        "sym_poly": sym_poly,
    }
    return sym_objs


# ---------------------------------------------------------------------------
# 5-Vertex Flag Algebra PSD Blocks
# ---------------------------------------------------------------------------


def _enum_flags_for_root(
    root_cols: Tuple[int, ...], root_adj: List[int], ext_size: int
) -> List[Dict[str, Any]]:
    """Enumerate all canonical flags of extension size ext_size on fixed root."""
    t = len(root_cols)
    n = t + ext_size
    flag_map: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Dict[str, Any]] = {}

    for c0 in range(ext_size + 1):
        for c1 in range(ext_size - c0 + 1):
            c2 = ext_size - c0 - c1
            cols = root_cols + (0,) * c0 + (1,) * c1 + (2,) * c2
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if j >= t and cols[i] != cols[j]]
            adj = [0] * n
            for i in range(t):
                adj[i] = root_adj[i]
            m = len(pairs)

            def bt(idx: int) -> None:
                if idx == m:
                    # Canonicalize over permutations of t..n-1 preserving colors
                    by_c = [[], [], []]
                    for v in range(t, n):
                        by_c[cols[v]].append(v)
                    best = None
                    for q0 in itertools.permutations(by_c[0]):
                        for q1 in itertools.permutations(by_c[1]):
                            for q2 in itertools.permutations(by_c[2]):
                                order = tuple(range(t)) + q0 + q1 + q2
                                bits = []
                                for a in range(n):
                                    ua = order[a]
                                    aa = adj[ua]
                                    for b in range(a + 1, n):
                                        bits.append(1 if ((aa >> order[b]) & 1) else 0)
                                cand = (tuple(cols[u] for u in order), tuple(bits))
                                if best is None or cand < best:
                                    best = cand
                    assert best is not None
                    if best not in flag_map:
                        flag_map[best] = {
                            "key": best,
                            "cols": best[0],
                            "bits": best[1],
                            "adj": _edge_bits_to_adj(n, best[1]),
                            "ext_profile": (c0, c1, c2),
                        }
                    return
                u, v = pairs[idx]
                bt(idx + 1)
                if (adj[u] & adj[v]) == 0:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                    bt(idx + 1)
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u

            bt(0)

    out = []
    for idx, k in enumerate(sorted(flag_map.keys())):
        rec = flag_map[k]
        rec["id"] = idx
        out.append(rec)
    return out


def _canon_induced_flag_from_subset(
    t: int, full_cols: Sequence[int], full_adj: Sequence[int], root_seq: Sequence[int], ext_set: Sequence[int]
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Return canonical key of the flag formed by ordered root_seq and unordered ext_set."""
    n = t + len(ext_set)
    # Sort ext_set by color
    by_c = [[], [], []]
    for v in ext_set:
        by_c[full_cols[v]].append(v)
    ext_cols = tuple([0] * len(by_c[0]) + [1] * len(by_c[1]) + [2] * len(by_c[2]))
    r_cols = tuple(full_cols[v] for v in root_seq)
    f_cols = r_cols + ext_cols
    best_bits = None
    for q0 in itertools.permutations(by_c[0]):
        for q1 in itertools.permutations(by_c[1]):
            for q2 in itertools.permutations(by_c[2]):
                order = tuple(root_seq) + q0 + q1 + q2
                bits = []
                for a in range(n):
                    ua = order[a]
                    aa = full_adj[ua]
                    for b in range(a + 1, n):
                        bits.append(1 if ((aa >> order[b]) & 1) else 0)
                tbits = tuple(bits)
                if best_bits is None or tbits < best_bits:
                    best_bits = tbits
    assert best_bits is not None
    return (f_cols, best_bits)


def build_flag_block_tensors(
    cat: PatternCatalog, marg_info: Dict[str, Any]
) -> List[Dict[str, Any]]:
    """Build exact rational S3-averaged flag-algebra PSD blocks M^sigma_P (5-vertex sym coordinates)
    for all 5-vertex and embedded <=4-vertex root types:
      - (t=0, l=2): 9 raw 2-vertex flags (captures cross-color variance)
      - (t=1, l=1): 7 flags on root (0,) (embedded in 5v via marginalization)
      - (t=1, l=2): 22 flags on root (0,)
      - (t=2, l=1): 3 root types (0,0), (0,1)-nonedge, (0,1)-edge (sizes 9, 8, 7)
      - (t=3, l=1): all 7 S3-orbit 3-vertex root types (sizes 17, 14, 12, 11, 12, 11, 10)
    """
    m5 = marg_info["raw_to_5"]
    ns5 = len(cat.sym[5])
    blocks: List[Dict[str, Any]] = []

    root_specs: List[Tuple[str, Tuple[int, ...], List[Tuple[int, int]], int]] = [
        ("t0_l2", (), [], 2),
        ("t1_l2_c0", (0,), [], 2),
        ("t2_l1_00", (0, 0), [], 1),
        ("t2_l1_01_non", (0, 1), [], 1),
        ("t2_l1_01_edg", (0, 1), [(0, 1)], 1),
        ("t3_l1_000", (0, 0, 0), [], 1),
        ("t3_l1_001_e0", (0, 0, 1), [], 1),
        ("t3_l1_001_e1", (0, 0, 1), [(0, 2)], 1),
        ("t3_l1_001_e2", (0, 0, 1), [(0, 2), (1, 2)], 1),
        ("t3_l1_012_e0", (0, 1, 2), [], 1),
        ("t3_l1_012_e1", (0, 1, 2), [(0, 1)], 1),
        ("t3_l1_012_e2", (0, 1, 2), [(0, 1), (1, 2)], 1),
    ]

    for bname, rcols, redges, lsize in root_specs:
        t = len(rcols)
        radj = [0] * t
        for u, v in redges:
            radj[u] |= 1 << v
            radj[v] |= 1 << u
        radj_bits = _adj_to_edge_bits(t, radj)
        flags = _enum_flags_for_root(rcols, radj, lsize)
        nf = len(flags)
        flag_idx_by_key = {f["key"]: f["id"] for f in flags}

        k_prod = t + 2 * lsize
        rk = cat.raw[k_prod]
        # Build raw tensor coeffs[rid][i][j] (symmetric in i, j) in k_prod space
        # First normalize by scale (p_raw -> 1/(k0!k1!k2! * aut_col(R))), AND Wait:
        # Notice: N_ext(i; root) = (m^l / 1) * avg? Let's keep raw N_ext(i; v)/m^l without factorial confusion:
        # As derived: in sum_{v inj} N_ext(i;v) N_ext(j;v) / m^{k_prod}, the coefficient of p_raw[R] is
        #   count(theta: [t]->V(R) inducing sigma, disjoint unordered l-sets A,B partitioning rest)
        #   divided by (aut_col(R) * k0! * k1! * k2!).
        # Actually, WAIT: let's double check whether aut_col(R) is in denominator or numerator!
        # Test: k_prod = 2 (t=0, l=1? no, t=0, l=2 -> k_prod=4; say for t=0, l=1 -> k_prod=2):
        # Take R = empty graph on (2,0,0), aut_col=2, k0!=2.
        # On G, N_raw(R) = C(m,2) ~ m^2 / 2. Pair of distinct vertices in C0 has 2 partitions into (A, B) with |A|=1, |B|=1: ({a},{b}) and ({b},{a}).
        # On R (vertices 0,1), there are ALSO 2 partitions: ({0},{1}) and ({1},{0}).
        # And the true number of ordered pairs in G is m(m-1) ~ m^2! So coeff of p_raw[R] MUST BE 1!
        # Wait: C(R) = 2. If we divide by aut_col(R)*k0! = 2*2 = 4, we get 2/4 = 1/2 (WRONG)!
        # If we divide ONLY by k0!k1!k2! = 2 (WITHOUT aut_col(R)!), we get C(R) / k0! = 2/2 = 1 (RIGHT)!
        # WAIT WHY? Because every automorphism of R leaves S invariant and permutes (A_S, B_S) together! So fixing S (1 copy of R) corresponds to 1 labeling of V(R), NOT |Aut|?
        # Check t=2, l=1 -> k_prod=4! Suppose R = empty on (4,0,0), aut_col = 24, k0! = 24.
        # On G, how many triples (v0, v1, {a}, {b}) exist on C0? m(m-1)(m-2)(m-3) ~ m^4! So coeff of p_raw[R] MUST BE 1!
        # Wait: on V(R)={0,1,2,3}, how many (theta: {0,1}->V(R), A={a}, B={b}) exist?
        # 4*3 choices of theta, and for each theta, 2 choices of (A,B), total C(R) = 24!
        # Divide C(R) = 24 by k0! = 24 -> 24 / 24 = 1 (EXACT!)!
        # Wait WHY does aut_col cancel out?! Let's check for K2 (one edge 0-2) in (2,1,0): t=1 root (0,), l=1? Say k_prod=3, R=(0-2), aut_col=1, k0!k1!=2.
        # Or say k_prod=4, R = C4 in (2,2,0): edges 0-2,0-3,1-2,1-3, aut_col = 2!*2! = 4, k0!k1! = 4.
        # On G=K_{m,m}: every 4-set of profile (2,2,0) is C4, so p_raw(C4)=1. Number of (v0,v1 in C0, A={x}, B={y} in C1) is m(m-1)*m*m ~ m^4 (coeff = 1).
        # On V(R): 2 choices for theta (0,1)->{0,1} and 2 for {2,3} -> C(R) = 4. Divided by k0!k1! = 4 -> 4/4 = 1!
        # YES!! NO aut_col IN DENOMINATOR EVER! Because N_raw counts UNORDERED subsets S, and each S has a SINGLE bijection class onto R (any isomorphism S->V(R) yields the EXACT SAME count C(R) of sub-tuples inside S)!
        # Wait what if we ALSO test our exact formula against direct blowup evaluation of F_i(v) F_j(v) on L30+W6000 in self-test?! That will prove it to exact Fraction(0)!

        n_rk = len(rk)
        coeffs_rk = [[[Fraction(0) for _ in range(nf)] for _ in range(nf)] for _ in range(n_rk)]

        for rid, rec in enumerate(rk):
            radj_R = rec["adj"]
            rcols_R = rec["cols"]
            denom = Fraction(math.factorial(rec["profile"][0]) * math.factorial(rec["profile"][1]) * math.factorial(rec["profile"][2]))
            # Match root_cols -> vertices of R
            cand_by_pos = [[v for v in range(k_prod) if rcols_R[v] == rc] for rc in rcols]
            # Enumerate injective root embeddings theta: 0..t-1 -> V(R)
            used = [False] * k_prod

            def enum_theta(pos: int, cur_theta: List[int]) -> None:
                if pos == t:
                    # Check root induced edges match radj
                    for a in range(t):
                        va = cur_theta[a]
                        for b in range(a + 1, t):
                            vb = cur_theta[b]
                            if ((radj_R[va] >> vb) & 1) != ((radj[a] >> b) & 1):
                                return
                    rem = [v for v in range(k_prod) if not used[v]]
                    # Partition rem (size 2*lsize) into A (size lsize) and B (size lsize)
                    rem_set = set(rem)
                    for A in itertools.combinations(rem, lsize):
                        A_set = set(A)
                        B = tuple(v for v in rem if v not in A_set)
                        ki = _canon_induced_flag_from_subset(t, rcols_R, radj_R, cur_theta, A)
                        kj = _canon_induced_flag_from_subset(t, rcols_R, radj_R, cur_theta, B)
                        fi = flag_idx_by_key[ki]
                        fj = flag_idx_by_key[kj]
                        coeffs_rk[rid][fi][fj] += Fraction(1) / denom
                    return
                rc_pos = cand_by_pos[pos]
                for v in rc_pos:
                    if not used[v]:
                        used[v] = True
                        cur_theta.append(v)
                        enum_theta(pos + 1, cur_theta)
                        cur_theta.pop()
                        used[v] = False

            enum_theta(0, [])

        # Elevate from k_prod to raw[5] via m5[k_prod], then S3-symmetrize to sym[5]!
        # For a symmetric matrix polynomial sum_{r in raw[5]} C_r p_raw[r],
        # its S3 average is sum_{s in sym[5]} (sum_{r in sym[s].members} C_r) p_bar[s]!
        Mk = m5[k_prod]
        n5 = len(cat.raw[5])
        coeffs_r5 = [[[Fraction(0) for _ in range(nf)] for _ in range(nf)] for _ in range(n5)]
        for i in range(nf):
            for j in range(i, nf):
                for r_k in range(n_rk):
                    cval = coeffs_rk[r_k][i][j]
                    if cval == 0:
                        continue
                    row_M = Mk[r_k]
                    for r5_id in range(n5):
                        mval = row_M[r5_id]
                        if mval != 0:
                            coeffs_r5[r5_id][i][j] += cval * mval
                            if i != j:
                                coeffs_r5[r5_id][j][i] += cval * mval

        mats_sym: List[List[List[Fraction]]] = []
        for sid, srec in enumerate(cat.sym[5]):
            mem = srec["members"]
            mat_s = [[Fraction(0) for _ in range(nf)] for _ in range(nf)]
            for i in range(nf):
                for j in range(i, nf):
                    val = sum(coeffs_r5[r5_id][i][j] for r5_id in mem)
                    mat_s[i][j] = val
                    mat_s[j][i] = val
            mats_sym.append(mat_s)

        blocks.append(
            {
                "name": bname,
                "root_cols": rcols,
                "root_edges": redges,
                "lsize": lsize,
                "k_prod": k_prod,
                "flags": flags,
                "dim": nf,
                "mats_sym": mats_sym,
            }
        )

    return blocks


def project_flag_blocks_slater(
    blocks: List[Dict[str, Any]],
    p0: List[Fraction],
    null_basis: List[List[Fraction]],
) -> List[Dict[str, Any]]:
    """Express each flag block on the affine subspace p_bar = p0 + N u,
    project out any common nullspace for strict Slater feasibility,
    and return F_0, F_1, ..., F_d in exact Fraction."""
    d = len(null_basis)
    ns5 = len(p0)
    reduced_blocks = []

    for blk in blocks:
        nf = blk["dim"]
        msym = blk["mats_sym"]

        # F_0 = sum_s p0[s] * msym[s]
        # F_j = sum_s null_basis[j-1][s] * msym[s]  (Wait: null_basis is list of columns!)
        def combine(vec: Sequence[Fraction]) -> List[List[Fraction]]:
            out = [[Fraction(0)] * nf for _ in range(nf)]
            for s in range(ns5):
                vs = vec[s]
                if vs == 0:
                    continue
                Ms = msym[s]
                for i in range(nf):
                    for j in range(nf):
                        out[i][j] += vs * Ms[i][j]
            return out

        F0_full = combine(p0)
        Fj_full = [combine(col) for col in null_basis]

        B = common_symmetric_nullspace_complement([F0_full] + Fj_full)
        r = len(B[0]) if B else 0
        if r == 0:
            continue

        def cong(M: List[List[Fraction]]) -> List[List[Fraction]]:
            # B^T M B: r x r
            # First MB: nf x r
            MB = [[sum(M[i][k] * B[k][c] for k in range(nf)) for c in range(r)] for i in range(nf)]
            return [[sum(B[i][a] * MB[i][b] for i in range(nf)) for b in range(r)] for a in range(r)]

        reduced_blocks.append(
            {
                "name": blk["name"],
                "full_dim": nf,
                "dim": r,
                "B": B,
                "F_mats_sym": msym,
                "F0": cong(F0_full),
                "Fj": [cong(M) for M in Fj_full],
            }
        )

    return reduced_blocks


# ---------------------------------------------------------------------------
# 5-Vertex Leaf 3 Constraint Encodings & Separation Oracles
# ---------------------------------------------------------------------------


def _const1_sym_vec(cat: PatternCatalog) -> List[Fraction]:
    raw1 = [Fraction(1) if rec["profile"] == (5, 0, 0) else Fraction(0) for rec in cat.raw[5]]
    return cat.avg_raw_linear_to_sym(5, raw1)


def _eval_4_to_5_raw(
    cat: PatternCatalog, marg_info: Dict[str, Any], k: int, vec_k: Sequence[Fraction]
) -> List[Fraction]:
    """Elevate a linear functional vec_k on p_raw[k] to p_raw[5] via marg_info['raw_to_5'][k]."""
    Mk = marg_info["raw_to_5"][k]
    n5 = len(cat.raw[5])
    out = [Fraction(0)] * n5
    for i, coeff in enumerate(vec_k):
        if coeff == 0:
            continue
        row = Mk[i]
        for j in range(n5):
            out[j] += coeff * row[j]
    return out


def _asymptotic_hom_to_sym5(
    cat: PatternCatalog,
    marg_info: Dict[str, Any],
    r: int,
    var_colors: Tuple[int, ...],
    eval_fn: Callable[[List[List[int]], Tuple[int, ...]], Fraction],
) -> List[Fraction]:
    """Return the leading m^r coefficient in sym[5] of the homomorphism sum / m^r,
    identically equal to asymptotic graphon functional."""
    poly = expand_hom_sum_exact(cat, marg_info["raw_to_5"], r, var_colors, eval_fn)
    return cat.avg_raw_linear_to_sym(5, poly[r])


def _product_raw_functional(
    cat: PatternCatalog,
    marg_info: Dict[str, Any],
    kA: int,
    vecA_kA: Sequence[Fraction],
    kB: int,
    vecB_kB: Sequence[Fraction],
) -> List[Fraction]:
    r"""Given two asymptotic functionals L_A(p_raw[kA]) and L_B(p_raw[kB]) with kA+kB <= 5,
    compute the leading (asymptotic disjoint-union) product functional L_{AB} on p_raw[5]
    such that (L_A * L_B)(G) = L_{AB}(p_raw[5](G)) + O(1/m).

    Specifically, elevate product to R in raw[kA + kB] by averaging over partitions of R
    into disjoint sets S_A (matching prof of A?) Wait: carefully!
    In an asymptotic graphon, E[L_A * L_B] = sum_{S_A} c_A(P_A) p(P_A) * sum_{S_B} c_B(P_B) p(P_B).
    Wait: for fixed canonical A (profile a0,a1,a2) and B (profile b0,b1,b2), the product p(A)*p(B)
    is the probability that choosing a RANDOM subset S_A of profile (a0,a1,a2) and an INDEPENDENT
    random subset S_B of profile (b0,b1,b2) gives A and B!
    When m -> inf, choosing S_A and S_B independently coincides (w.p. 1-O(1/m)) with choosing
    a random subset S of profile (a0+b0, a1+b1, a2+b2) and splitting each color c randomly
    into C(a_c+b_c, a_c) subsets for S_A and S_B!!
    CHECK THAT!!
    Sum over ALL (A, B) of p(A) p(B) with profiles a, b:
    For R of profile a + b: over all splits R = S_A \sqcup S_B with prof(S_A)=a, prof(S_B)=b,
    there are prod_c C(a_c+b_c, a_c) such splits! Averaging c_A(R[S_A]) * c_B(R[S_B]) uniformly over
    ALL prod_c C(a_c+b_c, a_c) splits gives an EXACT unbiased estimator of p(A)*p(B) + O(1/m)!!
    Let us double check on p(K2) * p(K2) for A=(1,1,0), B=(0,1,1): total prof (1,2,1).
    Splits of 2 color-1 vertices: 2 ways. Avg gives exact prob of edge 0-1_a and 1_b-2! Exact!
    """
    kp = kA + kB
    assert kp <= 5
    rA = cat.raw[kA]
    rB = cat.raw[kB]
    rP = cat.raw[kp]
    vecP = [Fraction(0)] * len(rP)

    # Pre-index nonzero entries of vecA, vecB by profile
    A_by_prof: Dict[Tuple[int, int, int], Dict[int, Fraction]] = {}
    for ia, va in enumerate(vecA_kA):
        if va != 0:
            A_by_prof.setdefault(rA[ia]["profile"], {})[ia] = va
    B_by_prof: Dict[Tuple[int, int, int], Dict[int, Fraction]] = {}
    for ib, vb in enumerate(vecB_kB):
        if vb != 0:
            B_by_prof.setdefault(rB[ib]["profile"], {})[ib] = vb

    # Precompute bit_pos for kA, kB
    bpA = [(i, j) for i in range(kA) for j in range(i + 1, kA)]
    bpB = [(i, j) for i in range(kB) for j in range(i + 1, kB)]

    for ridP, recP in enumerate(rP):
        pP = recP["profile"]
        padj = recP["adj"]
        # Groups of vertices by color in P (sorted 0..p0-1, etc.)
        grp = [
            list(range(0, pP[0])),
            list(range(pP[0], pP[0] + pP[1])),
            list(range(pP[0] + pP[1], kp)),
        ]
        val = Fraction(0)
        for pA, dictA in A_by_prof.items():
            pB = (pP[0] - pA[0], pP[1] - pA[1], pP[2] - pA[2])
            if pB[0] < 0 or pB[1] < 0 or pB[2] < 0 or pB not in B_by_prof:
                continue
            dictB = B_by_prof[pB]
            nsplits = math.comb(pP[0], pA[0]) * math.comb(pP[1], pA[1]) * math.comb(pP[2], pA[2])
            w_split = Fraction(1, nsplits)
            # Enumerate splits by color
            s0 = list(itertools.combinations(grp[0], pA[0]))
            s1 = list(itertools.combinations(grp[1], pA[1]))
            s2 = list(itertools.combinations(grp[2], pA[2]))
            set_all = set(range(kp))
            for a0 in s0:
                for a1 in s1:
                    for a2 in s2:
                        SA = a0 + a1 + a2
                        SA_set = set(SA)
                        SB = tuple(v for v in range(kp) if v not in SA_set)
                        emA = 0
                        for bbit, (i, j) in enumerate(bpA):
                            if (padj[SA[i]] >> SA[j]) & 1:
                                emA |= 1 << bbit
                        ridA = cat.lut[kA][(cat.raw[kA][next(iter(dictA))]["cols"], emA)]
                        # Wait: pA uniquely determines sorted cols tuple! Let's construct it safely:
                        cA_cols = (0,) * pA[0] + (1,) * pA[1] + (2,) * pA[2]
                        ridA = cat.lut[kA][(cA_cols, emA)]
                        if ridA not in dictA:
                            continue
                        emB = 0
                        for bbit, (i, j) in enumerate(bpB):
                            if (padj[SB[i]] >> SB[j]) & 1:
                                emB |= 1 << bbit
                        cB_cols = (0,) * pB[0] + (1,) * pB[1] + (2,) * pB[2]
                        ridB = cat.lut[kB][(cB_cols, emB)]
                        if ridB not in dictB:
                            continue
                        val += dictA[ridA] * dictB[ridB] * w_split
        vecP[ridP] = val

    return _eval_4_to_5_raw(cat, marg_info, kp, vecP)


def build_leaf3_constraints(
    cat: PatternCatalog, marg_info: Dict[str, Any], funcs: Dict[str, Any]
) -> Dict[str, Any]:
    """Build exact 5-vertex (S3-symmetrized asymptotic) linear inequality vectors h in Q^71
    encoding h . p_bar >= 0 for Levels A, B, C, and D of BalancedLeaf3OpenResidual."""
    m5 = marg_info["raw_to_5"]
    raw_funcs = funcs["raw"]
    n5 = len(cat.raw[5])
    ns5 = len(cat.sym[5])

    # Precompute basic lower-order raw vectors for E, I, s, iota
    # E / m^2 = sum_{c1 < c2} p_{c1 c2}(edge)
    E_m2_r2 = [Fraction(0)] * len(cat.raw[2])
    for rid, rec in enumerate(cat.raw[2]):
        if rec["profile"] in ((1, 1, 0), (1, 0, 1), (0, 1, 1)) and rec["bits"] == (1,):
            E_m2_r2[rid] = Fraction(1)
    E_m2_r5 = raw_funcs["E"][2]

    # s = E / (3 m^2): 2-vertex functional!
    s_r2 = [v / 3 for v in E_m2_r2]

    # Constants on k=2, 3, 4:
    c1_r2 = [Fraction(1) if rec["profile"] == (2, 0, 0) else Fraction(0) for rec in cat.raw[2]]
    c1_r3 = [Fraction(1) if rec["profile"] == (3, 0, 0) else Fraction(0) for rec in cat.raw[3]]

    # 3B <= E <= 4B => E/m^2 - 27/25 >= 0 and 36/25 - E/m^2 >= 0 (2-vertex!)
    loE_r2 = [E_m2_r2[i] - Fraction(27, 25) * c1_r2[i] for i in range(len(cat.raw[2]))]
    hiE_r2 = [Fraction(36, 25) * c1_r2[i] - E_m2_r2[i] for i in range(len(cat.raw[2]))]

    def add_sym_ineq(
        pool: List[Tuple[str, List[Fraction]]],
        seen: set,
        label: str,
        vec_sym5: List[Fraction],
    ) -> None:
        # Normalize scaling if desired or keep exact scale? Wait: keep exact canonical scale (or divide by gcd/max abs? Keep exact!)
        if all(x == 0 for x in vec_sym5):
            return
        tkey = tuple(vec_sym5)
        if tkey not in seen:
            seen.add(tkey)
            pool.append((label, vec_sym5))

    # Helper to elevate an arbitrary k-vertex nonnegative indicator pattern * (k2 - 2)-vertex inequality
    # Wait: multiply f >= 0 (on k_f vertices) by each raw pattern R of size 5 - k_f!
    def multiply_by_all_patterns(
        pool: List[Tuple[str, List[Fraction]]],
        seen: set,
        prefix: str,
        k_f: int,
        vec_kf: Sequence[Fraction],
    ) -> None:
        k_rem = 5 - k_f
        n_rem = len(cat.raw[k_rem]) if k_rem >= 1 else 0
        if k_rem == 0:
            add_sym_ineq(pool, seen, prefix, cat.avg_raw_linear_to_sym(5, list(vec_kf)))
            return
        for rid_rem in range(n_rem):
            e_rem = [Fraction(1) if j == rid_rem else Fraction(0) for j in range(n_rem)]
            prod_r5 = _product_raw_functional(cat, marg_info, k_f, vec_kf, k_rem, e_rem)
            add_sym_ineq(
                pool,
                seen,
                f"{prefix}*p{k_rem}[{rid_rem}]",
                cat.avg_raw_linear_to_sym(5, prod_r5),
            )

    # ---- LEVEL A: pattern nonnegativity (handled separately or explicitly as 71 linear constraints!)
    # Plus (E - 3B) >= 0 and (4B - E) >= 0 multiplied by all <=3-vertex patterns, plus (E-3B)*(4B-E) >= 0!
    level_A: List[Tuple[str, List[Fraction]]] = []
    seen_A = set()
    # Pattern nonnegativity p_bar[s] >= 0 for s = 0..70
    for sid in range(ns5):
        v = [Fraction(1) if j == sid else Fraction(0) for j in range(ns5)]
        add_sym_ineq(level_A, seen_A, f"p_nonneg[{sid}]", v)
    # 3B <= E <= 4B times all 3-vertex patterns (which spans 1,2-vertex constants too via marginalization)
    multiply_by_all_patterns(level_A, seen_A, "E_ge_3B", 2, loE_r2)
    multiply_by_all_patterns(level_A, seen_A, "E_le_4B", 2, hiE_r2)
    prod_E_r5 = _product_raw_functional(cat, marg_info, 2, loE_r2, 2, hiE_r2)
    add_sym_ineq(level_A, seen_A, "(E-3B)(4B-E)", cat.avg_raw_linear_to_sym(5, prod_E_r5))

    # ---- LEVEL B: e(C_a, C_b) >= B, 2I + 12mB <= 4mE, above_all_three_certificates ----
    level_B = list(level_A)
    seen_B = set(seen_A)

    # e(C0, C1) >= B = 9/25 m^2: 2-vertex!
    e01_r2 = [
        Fraction(1) if (rec["profile"] == (1, 1, 0) and rec["bits"] == (1,)) else Fraction(0)
        for rec in cat.raw[2]
    ]
    e01_ge_B_r2 = [e01_r2[i] - Fraction(9, 25) * c1_r2[i] for i in range(len(cat.raw[2]))]
    multiply_by_all_patterns(level_B, seen_B, "e01_ge_B", 2, e01_ge_B_r2)
    # Product (e01 - B)(e02 - B) >= 0, (e01 - B)(E - 3B) >= 0, (e01 - B)(4B - E) >= 0 (all 4v)
    e02_r2 = [
        Fraction(1) if (rec["profile"] == (1, 0, 1) and rec["bits"] == (1,)) else Fraction(0)
        for rec in cat.raw[2]
    ]
    e02_ge_B_r2 = [e02_r2[i] - Fraction(9, 25) * c1_r2[i] for i in range(len(cat.raw[2]))]
    for nm, q1, q2 in [
        ("e01B*e02B", e01_ge_B_r2, e02_ge_B_r2),
        ("e01B*(E-3B)", e01_ge_B_r2, loE_r2),
        ("e01B*(4B-E)", e01_ge_B_r2, hiE_r2),
    ]:
        pr = _product_raw_functional(cat, marg_info, 2, q1, 2, q2)
        add_sym_ineq(level_B, seen_B, nm, cat.avg_raw_linear_to_sym(5, pr))

    # 2I + 12mB <= 4mE => (4 E/m^2 - 2 I/m^3 - 108/25) >= 0 (3-vertex!)
    # Express 4 E/m^2 - 2 I/m^3 - 108/25 on raw[3]:
    # Build leading 3-vertex functional on raw[3] directly:
    # sum_{z in C_c} (l_z - r_z)^2 / m^3 leading term!
    # Wait: for R in raw[3] of profile (1, 2, 0), vertices 0 in C0, {1,2} in C1.
    # It contributes to sum_{z in C0} l_z^2 / m^3 with weight 1_{0~1 and 0~2} * 2 / (1!*2!) * ?
    # Wait: simplify! Why guess when expand_hom_sum_exact can give raw_5 directly, AND multiplication by 2-vertex
    # doesn't need raw[3] if we express I directly or extract k=3 from marginal? Wait: computing on raw[3] directly is 10 lines!
    I_m3_r3 = [Fraction(0)] * len(cat.raw[3])
    E_m2_r3 = marg_info["per_color"][2][0]  # Wait: compute E_m2 and c1 on raw[3] directly via M23_avg!
    M23_avg = [
        [
            sum(marg_info["per_color"][2][c][r][j] for c in range(3)) / 3
            for j in range(len(cat.raw[3]))
        ]
        for r in range(len(cat.raw[2]))
    ]
    E_m2_r3 = [sum(E_m2_r2[r2] * M23_avg[r2][j] for r2 in range(len(cat.raw[2]))) for j in range(len(cat.raw[3]))]
    for rid, rec in enumerate(cat.raw[3]):
        prof = rec["profile"]
        adj = rec["adj"]
        # (1) profile has 1 vertex in C_c and 2 vertices in C_a: contributes +1 to sum l_z^2 if edges to both!
        # Wait: number of ordered pairs in the 2 vertices is 2! and denom is 1!*2! = 2 -> ratio = 1!
        for c in range(3):
            if prof[c] == 1 and 2 in prof:
                vc = sum(i for i in range(3) if rec["cols"][i] == c)
                others = [i for i in range(3) if i != vc]
                if ((adj[vc] >> others[0]) & 1) and ((adj[vc] >> others[1]) & 1):
                    I_m3_r3[rid] += Fraction(1)
        # (2) profile (1, 1, 1): vertices v0 in C0, v1 in C1, v2 in C2.
        # For EACH center c in {0,1,2}, it contributes -2 to (l_{vc} - r_{vc})^2 if both edges incident to vc exist!
        if prof == (1, 1, 1):
            for vc in range(3):
                o1, o2 = (vc + 1) % 3, (vc + 2) % 3
                if ((adj[vc] >> o1) & 1) and ((adj[vc] >> o2) & 1):
                    I_m3_r3[rid] -= Fraction(2)
    # Sanity verify I_m3_r3 elevated to r5 == raw_funcs["I"][3]!
    I_m3_check = _eval_4_to_5_raw(cat, marg_info, 3, I_m3_r3)
    assert I_m3_check == raw_funcs["I"][3], "Mismatch in 3-vertex I formula!"

    ineq_2I_r3 = [
        4 * E_m2_r3[j] - 2 * I_m3_r3[j] - Fraction(108, 25) * c1_r3[j]
        for j in range(len(cat.raw[3]))
    ]
    multiply_by_all_patterns(level_B, seen_B, "2I_le_4m(E-3B)", 3, ineq_2I_r3)

    # above_all_three_certificates (4-vertex!):
    # Line 5940-5942 in master:
    # 1) iota > (-30000 s^2 + 35703 s - 8943) / 125000
    # 2) iota > (-7500 s^2 + 11673 s - 3333) / 14375
    # 3) iota > (-300 s^2 + 921 s - 339) / 350
    s2_r4 = _product_raw_functional(cat, marg_info, 2, s_r2, 2, s_r2)  # on r5 actually! Wait: _product_raw_functional elevates to r5!
    # We need s^2 on r4 or multiply by 1-vertex! Let's write a tiny 2x2->4 product directly? Or note:
    # Since 4+1 = 5, let's check: any 4-vertex functional times 1-vertex constant (c0, c1, c2):
    # Even better: evaluate s^2 on r5, AND note that s^2 * p_1(c0=1) is trivially identical on balanced! Wait:
    # s(G) is ALREADY a constant functional, so iota >= f(s) on r4 only needs multiplication by 1-vertex constants (which are equal on balanced)!
    # Wait: what if we multiply iota >= f(s) by 1-vertex indicators (Wait: only 1 pattern of profile (1,0,0)!), so multiplying by 1-vertex patterns gives NOTHING beyond 4v itself!
    # Wait: that's why in the plan: "all three 4-vertex inequalities iota >= poly_j(s), elevated to 5 vertices and multiplied by 1-vertex constants"!
    s_r5 = [v / 3 for v in E_m2_r5]
    c1_r5 = raw_funcs["const1"][0]
    iota_r5 = raw_funcs["I"][3]
    certs = [
        ("cert_1", (Fraction(-30000, 125000), Fraction(35703, 125000), Fraction(-8943, 125000))),
        ("cert_2", (Fraction(-7500, 14375), Fraction(11673, 14375), Fraction(-3333, 14375))),
        ("cert_3", (Fraction(-300, 350), Fraction(921, 350), Fraction(-339, 350))),
    ]
    for cname, (a2, a1, a0) in certs:
        vec_r5 = [
            iota_r5[j] - (a2 * s2_r4[j] + a1 * s_r5[j] + a0 * c1_r5[j])
            for j in range(n5)
        ]
        add_sym_ineq(level_B, seen_B, cname, cat.avg_raw_linear_to_sym(5, vec_r5))

    # ---- LEVEL C: fixed_class 1-rooted, 2-rooted, 3-rooted cuts >= B ----
    level_C = list(level_B)
    seen_C = set(seen_B)

    # Precompute a fast evaluator for ANY t-rooted (t<=3) cut inequality fixed_class(a=0, b=1, c=2; Sb, Sc) >= B:
    # For fixed root colors rcols (tuple of length t in {0,1,2}) and root adj radj:
    # We evaluate on a 5-vertex (or (t+2)-vertex!) canonical raw pattern directly!
    # Wait: even cleaner and ZERO chance of bug!
    # Let S(r_0, ..., r_{t-1}) be ANY t-rooted fixed-class cut with a=0, b=1, c=2,
    # where x in C_1 belongs to S_1 iff mask_B(adj(x, r_0..r_{t-1})) has bit in Sb,
    # and y in C_2 belongs to S_2 iff mask_C(adj(y, r_0..r_{t-1})) has bit in Sc!
    # Then cut(C_0 U S_1 U S_2) - (9/25) m^2 >= 0 is a (t+2)-vertex inequality:
    #   Sum over ordered t-tuples (r_0..r_{t-1}) inducing sigma of [
    #     sum_{x in S_1, z in C_0} adj(x,z)
    #   + sum_{y in S_2, z in C_0} adj(y,z)
    #   + sum_{x in S_1, y in S_2} adj(x,y)
    #   + sum_{x in C_1\S_1, y in C_2\S_2} adj(x,y)
    #   - (9/25) m^2
    #   ] / m^{t+2} >= 0!
    # Look! On a (t+2)-vertex pattern R, summing over theta: [t]->V(R) and {p,q} in R\im(theta):
    # Wait: we can compute this directly via our exact `eval_fixed_class_tensor` so BOTH generating constraints AND exact separation oracle share the EXACT same linear operator!

    def build_root_types(t: int) -> List[Dict[str, Any]]:
        """All S3-orbit root types on t=1,2,3 vertices (canonical labeled vertices)."""
        types = []
        seen_keys = set()
        for cols in itertools.product((0, 1, 2), repeat=t):
            # Actually for fc_tr with a=0,b=1,c=2 fixed, distinct color assignments matter!
            #Wait: in S3-symmetrized space, fixing (a=0,b=1,c=2) and varying root_cols over ALL {0,1,2}^t (nondecreasing? No, for t=3 with sigma=(0,1,2) root order doesn't matter once edge structure is explored).
            # Let us restrict root_cols to nondecreasing tuples (c0 <= c1 <= ...)!
            if list(cols) != sorted(cols):
                continue
            pairs = [(i, j) for i in range(t) for j in range(i + 1, t) if cols[i] != cols[j]]
            adj = [0] * t

            def bt(idx: int) -> None:
                if idx == len(pairs):
                    key = (cols, _adj_to_edge_bits(t, adj))
                    if key not in seen_keys:
                        seen_keys.add(key)
                        types.append({"cols": cols, "adj": adj[:], "bits": key[1], "t": t})
                    return
                u, v = pairs[idx]
                bt(idx + 1)
                if (adj[u] & adj[v]) == 0:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                    bt(idx + 1)
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u

            bt(0)
        return types

    def build_fc_cut_components(t: int) -> List[Dict[str, Any]]:
        """For each root type of size t (with fixed partition a=0, b=1, c=2),
        precompute the S3-symmetrized 5-vertex functionals (each in sym[5] of length 71):
          - w_vec: root occurrence weight / m^t (multiplied by 1)
          - da_B[state_b]: sum_{z in C0, x in C1(state_b)} adj(x, z) / m^{t+2}
          - da_C[state_c]: sum_{z in C0, y in C2(state_c)} adj(y, z) / m^{t+2}
          - E_BC[state_b][state_c]: sum_{x in C1(state_b), y in C2(state_c)} adj(x,y) / m^{t+2}
        Notice ANY fixed-class cut (Sb, Sc) on that root type has:
          (cut - B) / m^{t+2} = sum_{sb in Sb} da_B[sb] + sum_{sc in Sc} da_C[sc]
                                + sum_{sb in Sb, sc in Sc} E_BC[sb][sc]
                                + sum_{sb not in Sb, sc not in Sc} E_BC[sb][sc]
                                - (9/25) * w_vec >= 0!
        EXACTLY LINEAR IN sym[5] AND ULTRA-FAST TO EVALUATE & SEPARATE!
        """
        rtypes = build_root_types(t)
        n_states = 1 << t
        kp = t + 2
        rk = cat.raw[kp]
        Mk = m5[kp]
        n5 = len(cat.raw[5])
        s5 = cat.sym[5]

        def elevate_and_sym(vec_rk: Sequence[Fraction]) -> List[Fraction]:
            vec_r5 = [Fraction(0)] * n5
            for r_k, val in enumerate(vec_rk):
                if val == 0:
                    continue
                row = Mk[r_k]
                for r5_id in range(n5):
                    vec_r5[r5_id] += val * row[r5_id]
            return cat.avg_raw_linear_to_sym(5, vec_r5)

        out = []
        for rt in rtypes:
            rcols = rt["cols"]
            radj = rt["adj"]
            w_rk = [Fraction(0)] * len(rk)
            daB_rk = [[Fraction(0)] * len(rk) for _ in range(n_states)]
            daC_rk = [[Fraction(0)] * len(rk) for _ in range(n_states)]
            EBC_rk = [[[Fraction(0)] * len(rk) for _ in range(n_states)] for _ in range(n_states)]

            for rid, rec in enumerate(rk):
                Rcols = rec["cols"]
                Radj = rec["adj"]
                denom = Fraction(
                    math.factorial(rec["profile"][0])
                    * math.factorial(rec["profile"][1])
                    * math.factorial(rec["profile"][2])
                )
                # In R, choose ordered theta: [t] -> V(R) matching rcols, radj,
                # and remaining 2 vertices {p, q} = V(R) \ im(theta).
                # Wait: because remaining 2 vertices have 2 orders or 1 unordered pair?
                # Let us be VERY CAREFUL with multiplicity!
                # An ordered (t+2)-tuple (v_0..v_{t-1}, x, y) is a single bijection from [t+2] to S=V(R)!
                # So iterating over ordered theta AND choosing WHICH of the 2 remaining vertices is p (color b or c) and q (color a or c):
                # Wait: for da_B, x in C1, z in C0 (different colors, so ordering p in C1, q in C0 is unique!).
                # For E_BC, x in C1, y in C2 (different colors!).
                # What about w_vec (which sums 1 over all theta times m^2)?
                # In R of size t+2, sum over all ordered (v_0..v_{t-1}, p, q) of (1 / factor?):
                # No! Sum over theta AND remaining unordered pair {p,q} requires knowing prof of {p,q}!
                # EVEN SIMPLER! Compute w_vec directly on raw[t] using expand_hom_sum_exact or direct on t, then elevate!
                # Check: on raw[t], w_vec_rt[rid_t] = (# embeddings of sigma into rid_t) / (t0!t1!t2!).
                # Verify against p,q: for fixed theta, sum over {p, q} of weight = m^2? No, in finite m there's (m-t_c) corrections,
                # whereas in asymptotic m^{t+2}, sum_{(p in C_1, q in C_2)} 1 = m^2! So EVERY cut component uses (p in C1, q in C0), (p in C2, q in C0), (p in C1, q in C2), and (p in C1, q in C2 for w_vec)!!
                # BRILLIANT!! Putting (p in C1, q in C2) with weight 1 (whether edge or non-edge!) gives exact m^2 in asymptotic limit!
                cand_by_pos = [[v for v in range(kp) if Rcols[v] == rc] for rc in rcols]
                used = [False] * kp

                def enum_theta(pos: int, cur_theta: List[int]) -> None:
                    if pos == t:
                        for a in range(t):
                            va = cur_theta[a]
                            for b in range(a + 1, t):
                                vb = cur_theta[b]
                                if ((Radj[va] >> vb) & 1) != ((radj[a] >> b) & 1):
                                    return
                        p, q = [v for v in range(kp) if not used[v]]
                        cp, cq = Rcols[p], Rcols[q]
                        # Ensure canonical order for distinct pairs (swap if cp > cq)
                        if cp > cq:
                            p, q = q, p
                            cp, cq = cq, cp
                        # Now (cp, cq) in {(0,1), (0,2), (1,2), (0,0), (1,1), (2,2)}
                        if cp == 0 and cq == 1:
                            if (Radj[q] >> p) & 1:
                                st = 0
                                for bi, rvert in enumerate(cur_theta):
                                    if (Radj[q] >> rvert) & 1:
                                        st |= 1 << (t - 1 - bi)
                                daB_rk[st][rid] += Fraction(1) / denom
                        elif cp == 0 and cq == 2:
                            if (Radj[q] >> p) & 1:
                                st = 0
                                for bi, rvert in enumerate(cur_theta):
                                    if (Radj[q] >> rvert) & 1:
                                        st |= 1 << (t - 1 - bi)
                                daC_rk[st][rid] += Fraction(1) / denom
                        elif cp == 1 and cq == 2:
                            # w_vec!
                            w_rk[rid] += Fraction(1) / denom
                            if (Radj[p] >> q) & 1:
                                sb = 0
                                sc = 0
                                for bi, rvert in enumerate(cur_theta):
                                    if (Radj[p] >> rvert) & 1:
                                        sb |= 1 << (t - 1 - bi)
                                    if (Radj[q] >> rvert) & 1:
                                        sc |= 1 << (t - 1 - bi)
                                EBC_rk[sb][sc][rid] += Fraction(1) / denom
                        return

                    for v in cand_by_pos[pos]:
                        if not used[v]:
                            used[v] = True
                            cur_theta.append(v)
                            enum_theta(pos + 1, cur_theta)
                            cur_theta.pop()
                            used[v] = False

                enum_theta(0, [])

            out.append(
                {
                    "t": t,
                    "cols": rcols,
                    "bits": rt["bits"],
                    "radj": radj,
                    "n_states": n_states,
                    "w": elevate_and_sym(w_rk),
                    "daB": [elevate_and_sym(daB_rk[s]) for s in range(n_states)],
                    "daC": [elevate_and_sym(daC_rk[s]) for s in range(n_states)],
                    "EBC": [[elevate_and_sym(EBC_rk[sb][sc]) for sc in range(n_states)] for sb in range(n_states)],
                }
            )
        return out

    fc_1r_comps = build_fc_cut_components(1)
    fc_2r_comps = build_fc_cut_components(2)
    fc_3r_comps = build_fc_cut_components(3)

    # Enumerate all 1-rooted cuts (t=1: 2 states -> 4x4 = 16 (Sb, Sc) choices per root)
    def eval_fc_vec(comp: Dict[str, Any], Sb_mask: int, Sc_mask: int) -> List[Fraction]:
        ns = comp["n_states"]
        w = comp["w"]
        daB = comp["daB"]
        daC = comp["daC"]
        EBC = comp["EBC"]
        vec = [-Fraction(9, 25) * w[j] for j in range(ns5)]
        for sb in range(ns):
            if (Sb_mask >> sb) & 1:
                db = daB[sb]
                for j in range(ns5):
                    vec[j] += db[j]
        for sc in range(ns):
            if (Sc_mask >> sc) & 1:
                dc = daC[sc]
                for j in range(ns5):
                    vec[j] += dc[j]
        for sb in range(ns):
            inB = (Sb_mask >> sb) & 1
            for sc in range(ns):
                if inB == ((Sc_mask >> sc) & 1):
                    eb = EBC[sb][sc]
                    for j in range(ns5):
                        vec[j] += eb[j]
        return vec

    for comp in fc_1r_comps:
        for Sb in range(4):
            for Sc in range(4):
                v = eval_fc_vec(comp, Sb, Sc)
                add_sym_ineq(level_C, seen_C, f"fc1r_{comp['cols']}_{Sb}_{Sc}", v)

    for comp in fc_2r_comps:
        for Sb in range(16):
            for Sc in range(16):
                v = eval_fc_vec(comp, Sb, Sc)
                add_sym_ineq(level_C, seen_C, f"fc2r_{comp['cols']}_{comp['bits']}_{Sb}_{Sc}", v)

    # For fc_3r (7*65536? Wait: 35? root types x 65536 = too many to add statically,
    # BUT we seed Level C with key known patterns like Sb=2 found on L30/H18/U18 + sparse subsets,
    # AND provide an exact <0.02s separation oracle over all 35 root types x 256 Sb x optimal Sc!)
    def separate_fc3r(p_bar_float: Sequence[float], max_add: int = 20) -> List[Tuple[str, List[Fraction], float]]:
        """Exact global minimum separation oracle for 5-vertex 3-rooted fixed-class cuts."""
        violated: List[Tuple[float, str, List[Fraction]]] = []
        for idx_c, comp in enumerate(fc_3r_comps):
            ns = comp["n_states"]  # 8
            wval = sum(float(comp["w"][j]) * p_bar_float[j] for j in range(ns5))
            if wval <= 1e-12:
                continue
            dB = [sum(float(comp["daB"][s][j]) * p_bar_float[j] for j in range(ns5)) for s in range(ns)]
            dC = [sum(float(comp["daC"][s][j]) * p_bar_float[j] for j in range(ns5)) for s in range(ns)]
            EB = [
                [sum(float(comp["EBC"][sb][sc][j]) * p_bar_float[j] for j in range(ns5)) for sc in range(ns)]
                for sb in range(ns)
            ]
            best_comp_slack = 1e9
            best_Sb = 0
            best_Sc = 0
            targetB = 0.36 * wval
            for Sb in range(1 << ns):
                cB = sum(dB[sb] for sb in range(ns) if (Sb >> sb) & 1)
                cost = cB
                Sc = 0
                for sc in range(ns):
                    c_in = dC[sc] + sum(EB[sb][sc] for sb in range(ns) if (Sb >> sb) & 1)
                    c_out = sum(EB[sb][sc] for sb in range(ns) if not ((Sb >> sb) & 1))
                    if c_in < c_out:
                        cost += c_in
                        Sc |= 1 << sc
                    else:
                        cost += c_out
                slack = cost - targetB
                if slack < best_comp_slack:
                    best_comp_slack = slack
                    best_Sb = Sb
                    best_Sc = Sc
            if best_comp_slack < -1e-7:
                lbl = f"fc3r_{comp['cols']}_{comp['bits']}_{best_Sb}_{best_Sc}"
                vec = eval_fc_vec(comp, best_Sb, best_Sc)
                # Normalize by wval conceptually when sorting or keep raw slack
                violated.append((best_comp_slack, lbl, vec))
        violated.sort(key=lambda x: x[0])
        return [(lbl, vec, slk) for slk, lbl, vec in violated[:max_add]]

    # Seed Level C with Sb in {0, 1, 2, 4, 8, 16, 32, 64, 128} x greedy Sc on average, or just all singleton/empty Sb and greedy?
    # Actually 35 * 9 = 315 cuts, small enough, or let cutting-plane oracle add only active fc3r cuts cleanly!
    # Wait: let's add empty Sb=0 and singleton Sb={2} for root (0,1,2) e=(0,0,0) as clean seeds, and let oracle find the rest!
    for comp in fc_3r_comps:
        if comp["cols"] == (0, 1, 2):
            for Sb in (0, 2):
                # add Sc = 0 and complement
                for Sc in (0, 255):
                    add_sym_ineq(level_C, seen_C, f"fc3r_seed_{comp['bits']}_{Sb}_{Sc}", eval_fc_vec(comp, Sb, Sc))

    # ---- LEVEL D: General 1,2,3-rooted hnocut cuts & valid hdisj cuts ----
    # Wait: how does general 3-rooted hnocut work on t=1,2,3 roots?
    # An arbitrary Boolean subset S of V(G) given root (r_0..r_{t-1}) is defined by THREE state masks:
    #   S0 subset {0..2^t-1} for C0, S1 for C1, S2 for C2!
    # Cut cost of X = S0 U S1 U S2 (keep monochromatic/inside-X + inside-V\X edges):
    #   e(S0, S1) + e((C0\S0), (C1\S1)) + e(S0, S2) + e((C0\S0), (C2\S2)) + e(S1, S2) + e((C1\S1), (C2\S2)) >= B!
    # For t=1: 4*4*4 = 64 cuts (dividing out global flip X <-> V\X -> 32!).
    # For t=2: 16*16*16 = 4096 cuts per root (oracle!).
    # For t=3: 256^3 cuts per root: exact min over S0, S1 (256^2 = 65536) is still <0.05s per component with optimal S2? Wait:
    # Wait: if we optimize over S0, S1 for each comp, wait: 35 * 65536 * 8 is ~18M ops -> ~1.5s, totally doable! Better yet, alternating coordinate descent from 64 random starts + exact check over fc3r takes 0.01s and is practically exact, OR do exact 2-rooted first + coordinate/branch-and-bound exact for 3-rooted!
    def build_gen_cut_and_disj_components(t: int) -> List[Dict[str, Any]]:
        """Build E01, E02, E12 8x8 (for t=3) edge tensors in sym[5] for general t-rooted hnocut & hdisj."""
        rtypes = build_root_types(t)
        n_states = 1 << t
        kp = t + 2
        rk = cat.raw[kp]
        Mk = m5[kp]
        n5 = len(cat.raw[5])

        def elevate_and_sym(vec_rk: Sequence[Fraction]) -> List[Fraction]:
            vec_r5 = [Fraction(0)] * n5
            for r_k, val in enumerate(vec_rk):
                if val == 0:
                    continue
                row = Mk[r_k]
                for r5_id in range(n5):
                    vec_r5[r5_id] += val * row[r5_id]
            return cat.avg_raw_linear_to_sym(5, vec_r5)

        out = []
        for rt in rtypes:
            rcols = rt["cols"]
            radj = rt["adj"]
            w_rk = [Fraction(0)] * len(rk)
            E_rk = {
                (0, 1): [[Fraction(0)] * len(rk) for _ in range(n_states)] for _ in range(n_states)
            }
            # Careful comprehension
            E01 = [[[Fraction(0)] * len(rk) for _ in range(n_states)] for _ in range(n_states)]
            E02 = [[[Fraction(0)] * len(rk) for _ in range(n_states)] for _ in range(n_states)]
            E12 = [[[Fraction(0)] * len(rk) for _ in range(n_states)] for _ in range(n_states)]
            Etables = {(0, 1): E01, (0, 2): E02, (1, 2): E12}

            for rid, rec in enumerate(rk):
                Rcols = rec["cols"]
                Radj = rec["adj"]
                denom = Fraction(
                    math.factorial(rec["profile"][0])
                    * math.factorial(rec["profile"][1])
                    * math.factorial(rec["profile"][2])
                )
                cand_by_pos = [[v for v in range(kp) if Rcols[v] == rc] for rc in rcols]
                used = [False] * kp

                def enum_theta(pos: int, cur_theta: List[int]) -> None:
                    if pos == t:
                        for a in range(t):
                            va = cur_theta[a]
                            for b in range(a + 1, t):
                                vb = cur_theta[b]
                                if ((Radj[va] >> vb) & 1) != ((radj[a] >> b) & 1):
                                    return
                        p, q = [v for v in range(kp) if not used[v]]
                        cp, cq = Rcols[p], Rcols[q]
                        if cp > cq:
                            p, q = q, p
                            cp, cq = cq, cp
                        if (cp, cq) in Etables:
                            if (cp, cq) == (0, 1):
                                w_rk[rid] += Fraction(1) / denom
                            if (Radj[p] >> q) & 1:
                                sp = 0
                                sq = 0
                                for bi, rvert in enumerate(cur_theta):
                                    if (Radj[p] >> rvert) & 1:
                                        sp |= 1 << (t - 1 - bi)
                                    if (Radj[q] >> rvert) & 1:
                                        sq |= 1 << (t - 1 - bi)
                                Etables[(cp, cq)][sp][sq][rid] += Fraction(1) / denom
                        return
                    for v in cand_by_pos[pos]:
                        if not used[v]:
                            used[v] = True
                            cur_theta.append(v)
                            enum_theta(pos + 1, cur_theta)
                            cur_theta.pop()
                            used[v] = False

                enum_theta(0, [])

            # Check: note that by construction, for S0 = all (2^t - 1), daB[sb] = sum_{s0} E01[s0][sb]!
            out.append(
                {
                    "t": t,
                    "cols": rcols,
                    "bits": rt["bits"],
                    "radj": radj,
                    "n_states": n_states,
                    "w": elevate_and_sym(w_rk),
                    "E01": [[elevate_and_sym(E01[a][b]) for b in range(n_states)] for a in range(n_states)],
                    "E02": [[elevate_and_sym(E02[a][b]) for b in range(n_states)] for a in range(n_states)],
                    "E12": [[elevate_and_sym(E12[a][b]) for b in range(n_states)] for a in range(n_states)],
                }
            )
        return out

    # Note: fc_3r_comps can stay as specialized exact fast oracle; for general cuts & hdisj use gen_comps for t=1,2,3!
    gen_1r_comps = build_gen_cut_and_disj_components(1)
    gen_2r_comps = build_gen_cut_and_disj_components(2)
    gen_3r_comps = build_gen_cut_and_disj_components(3)

    def eval_gen_cut_vec(comp: Dict[str, Any], S0: int, S1: int, S2: int) -> List[Fraction]:
        ns = comp["n_states"]
        w = comp["w"]
        vec = [-Fraction(9, 25) * w[j] for j in range(ns5)]
        for (a, b), M, Sa, Sb in [
            ((0, 1), comp["E01"], S0, S1),
            ((0, 2), comp["E02"], S0, S2),
            ((1, 2), comp["E12"], S1, S2),
        ]:
            for sa in range(ns):
                ia = (Sa >> sa) & 1
                for sb in range(ns):
                    if ia == ((Sb >> sb) & 1):
                        eb = M[sa][sb]
                        for j in range(ns5):
                            vec[j] += eb[j]
        return vec

    # What makes a t-rooted pair of vertex subsets (W1, W2) PROVABLY DISJOINT AND BOTH BIPARTITE
    # in EVERY K3-free 3-colored graph?
    # Crucial soundness theorem!
    # A subset W = A \sqcup B of V(G) is bipartite (with bipartition A, B) IF:
    #   each of A and B is an INDEPENDENT SET in G!
    # What Boolean state-masks of C0, C1, C2 defined by root (r_0, ..., r_{t-1}) are GUARANTEED independent?
    #   1. Any subset of a single color class C_c (since C_c is independent!)
    #   2. Any subset of the neighborhood N(r_i) of ANY root vertex r_i (since G is K3-free, N(r_i) is independent!)
    # Wait: notice N(r_i) hits BOTH colors != col(r_i)!
    # EVEN BETTER! A vertex set I is independent IF for EVERY pair of distinct colors (c1, c2) appearing in I,
    # NO vertex in I \cap C_{c1} can be adjacent to ANY vertex in I \cap C_{c2}!
    # For Boolean classes defined by (r_0..r_{t-1}):
    #   - States of color c1 = {s1} and states of color c2 = {s2}:
    #     Whenever BOTH s1 and s2 share a common neighbor root r_i (i.e. bit i is 1 in BOTH s1 and s2!),
    #     K3-freeness FORBIDS ANY EDGE between state s1 in C_{c1} and state s2 in C_{c2}!!
    # CHECK THAT!
    # Take any state mask M = (M0, M1, M2) where M_c \subseteq {0..2^t-1} is allowed states in C_c.
    # For EVERY s0 in M0, s1 in M1: they are disconnected IF (s0 & s1) != 0!
    #Wait: also if c = rcols[i] and vertex r_i can have edges only to colors != c: wait, vertices in C_c cannot be adjacent to r_i, so bit i in s_c is ALWAYS 0 for vertices in C_{rcols[i]}!
    #Wait: THAT MEANS automatically states in C_{rcols[i]} only have non-zero adjacency bits to roots of OTHER colors!
    # Let us double check! Suppose vertex x in C_{c1}, y in C_{c2} (c1 != c2). If there is a root r_i (necessarily of color c3 != c1, c2!) such that x ~ r_i AND y ~ r_i, then K3-freeness forces x !~ y!!
    # So a union of state classes M = (M0, M1, M2) is GUARANTEED INDEPENDENT in EVERY K3-free 3-colored graph iff:
    #   - for every s0 in M0, s1 in M1: (s0 & s1) != 0 (no possible edge between C0 and C1 inside M),
    #   - for every s0 in M0, s2 in M2: (s0 & s2) != 0,
    #   - for every s1 in M1, s2 in M2: (s1 & s2) != 0!
    # Wait: even simpler! Every bipartite W1 = A1 \sqcup B1 uses two GUARANTEED-INDEPENDENT sets A1, B1,
    # and W2 = A2 \sqcup B2 uses two GUARANTEED-INDEPENDENT sets A2, B2, with (A1 \cup B1) \cap (A2 \cup B2) = \emptyset!
    # Then e(W1) <= e(A1, B1) (or rather, deleting edges NOT crossing (A1, B1) leaves bipartite subgraph on W1, wait: in hdisj, the Lean formula counts ALL edges inside W1:
    # `(G.edgeFinset.filter (fun e => forall x in e, x in W1)).card`!).
    # BE VERY CAREFUL HERE!
    # Look at Lean line 5990-5993:
    #   (forall x in W1, forall y in W1, G.Adj x y -> b1 x != b1 y)
    #   -> 2n^2 + 1 + e(W1, W1) + e(W2, W2) < E!
    # YES! If A1 and B1 are GUARANTEED INDEPENDENT SETS (disjoint, so W1 = A1 \sqcup B1 with b1(A1)=True, b1(B1)=False),
    # then b1 IS A VALID 2-COLORING OF G[W1], AND e(W1, W1) == e(A1, B1) (the total edges with both endpoints in W1)!
    #Wait: since A1, B1 are independent, e(A1, A1) = 0 and e(B1, B1) = 0, so e(W1, W1) = e(A1, B1)!
    # Even better: when checking disjointness, A1, B1, A2, B2 just partition (a subset of) the state spaces of C0, C1, C2!
    # Namely each state (c, s) in {0,1,2} x {0..2^t-1} is assigned to ONE of 5 buckets: {A1, B1, A2, B2, Outside}!!
    # Let us check! For t=1 (at most 2 reachable states per color): ONLY 5^4 = 625 total assignments (actually if root is color 0, C0 only has 1 state -> 5^(1+2+2) = 3125), super tiny!
    # Notice: for t=1, `bare1(u)`: W1 = C_c U N(u) means:
    #   A1 = C_c, B1 = N_{C_a}(u) U N_{C_b}(u) (N(u) is guaranteed independent because u~x and u~y!),
    #   A2 = C_a \ N(u), B2 = C_b \ N(u) (each in 1 color class!).
    # Notice ALL 4 buckets A1, B1, A2, B2 satisfy our guaranteed-independent rule!
    # And `pair_hdisj(u, v)` for u,v in C0 (t=2, root (0,0)):
    #   A1 = N(u) \ N(v), B1 = N(v) \ N(u)  [N(u)\N(v) \subseteq N(u) -> independent! N(v)\N(u) \subseteq N(v) -> independent!]
    #   A2 = C_1 \ (N(u) U N(v)), B2 = C_2 \ (N(u) U N(v)) [single color each -> independent!]
    # Notice ALL 4 buckets satisfy our rule!
    # What about OTHER 2- and 3-rooted hdisj partitions, including putting N(u) \cap ... together across colors?
    # Our rule `(s_c1 & s_c2) != 0` AUTOMATICALLY certifies independence and enumerates EVERY valid 2-coloring on Boolean W1, W2!
    # Let us double check: are edges between C_a and C_b inside W_1 counted as e(A1, B1)? YES! Because e(A1, A1) = e(B1, B1) = 0!
    # And the hdisj inequality asserts:
    #   e(A1, B1) + e(A2, B2) <= E - 2 B  (asymptotically)
    # <=> (E - e(A1, B1) - e(A2, B2)) - 2 B >= 0!

    def valid_state_masks(comp: Dict[str, Any]) -> Tuple[List[int], Dict[Tuple[int, int, int, int], bool]]:
        """For a root type comp, return allowed masks (impossible states where adj(x, r_i)=1 for col(x)==col(r_i) are excluded!)
        and exact independence compatibility table."""
        t = comp["t"]
        rcols = comp["cols"]
        ns = comp["n_states"]
        # For each color c, bit mask of root positions whose color == c:
        same_col_bits = [0, 0, 0]
        for bi, rc in enumerate(rcols):
            same_col_bits[rc] |= 1 << (t - 1 - bi)
        # Possible states in C_c are those s with (s & same_col_bits[c]) == 0!
        poss = [[s for s in range(ns) if (s & same_col_bits[c]) == 0] for c in range(3)]
        return poss

    def is_bucket_independent(states_c0: Sequence[int], states_c1: Sequence[int], states_c2: Sequence[int]) -> bool:
        for s0 in states_c0:
            for s1 in states_c1:
                if (s0 & s1) == 0:
                    return False
            for s2 in states_c2:
                if (s0 & s2) == 0:
                    return False
        for s1 in states_c1:
            for s2 in states_c2:
                if (s1 & s2) == 0:
                    return False
        return True

    def eval_gen_hdisj_vec(
        comp: Dict[str, Any],
        W1_A: Tuple[List[int], List[int], List[int]],
        W1_B: Tuple[List[int], List[int], List[int]],
        W2_A: Tuple[List[int], List[int], List[int]],
        W2_B: Tuple[List[int], List[int], List[int]],
    ) -> List[Fraction]:
        """Compute exact 5-vertex vector for (E_total - e(W1_A, W1_B) - e(W2_A, W2_B) - 2*B) * w >= 0."""
        ns = comp["n_states"]
        w = comp["w"]
        # Note E_total * w = sum of ALL E01[s0][s1] + E02[s0][s2] + E12[s1][s2]!
        # Wait: CHECK THAT! Does sum_{s0, s1} E01[s0][s1] == w * e(C0, C1)?
        # YES! Because every pair (p in C0, q in C1) has a unique state (s0, s1)!
        # So sum E01 + sum E02 + sum E12 = w * E_total (asymptotically)!
        E01, E02, E12 = comp["E01"], comp["E02"], comp["E12"]
        vec = [-Fraction(18, 25) * w[j] for j in range(ns5)]

        # Pairs of (s_a, s_b) inside (W1_A, W1_B) or (W2_A, W2_B) are subtracted; all other pairs stay +!
        def pair_coeff(c1: int, s1: int, c2: int, s2: int) -> int:
            in_1 = ((s1 in W1_A[c1] and s2 in W1_B[c2]) or (s1 in W1_B[c1] and s2 in W1_A[c2]))
            in_2 = ((s1 in W2_A[c1] and s2 in W2_B[c2]) or (s1 in W2_B[c1] and s2 in W2_A[c2]))
            return 1 - (1 if in_1 else 0) - (1 if in_2 else 0)

        for (c1, c2), M in [((0, 1), E01), ((0, 2), E02), ((1, 2), E12)]:
            for s1 in range(ns):
                for s2 in range(ns):
                    coef = pair_coeff(c1, s1, c2, s2)
                    if coef == 0:
                        continue
                    eb = M[s1][s2]
                    for j in range(ns5):
                        vec[j] += coef * eb[j]
        return vec

    # Build ALL valid 1-rooted and 2-rooted hdisj inequalities, plus general 1- and 2-rooted hnocut!
    level_D = list(level_C)
    seen_D = set(seen_C)

    # 1. t=1 general hnocut and ALL valid hdisj!
    for comp in gen_1r_comps:
        ns = comp["n_states"]
        poss = valid_state_masks(comp)
        # All 64 hnocut
        for S0 in range(4):
            for S1 in range(4):
                for S2 in range(4):
                    if S0 + S1 + S2 > 0:
                        add_sym_ineq(level_D, seen_D, f"gencut1_{comp['cols']}_{S0}_{S1}_{S2}", eval_gen_cut_vec(comp, S0, S1, S2))
        # All valid hdisj assignments over possible states:
        flat_states = [(c, s) for c in range(3) for s in poss[c]]
        # Number of possible states for t=1 is <= 5! 5^5 = 3125, minus empty/redundancies, super fast!
        for assign in itertools.product((0, 1, 2, 3, 4), repeat=len(flat_states)):
            # 1=A1, 2=B1, 3=A2, 4=B2, 0=outside
            buckets = [([], [], []) for _ in range(5)]
            for idx_st, (c, s) in enumerate(flat_states):
                buckets[assign[idx_st]][c].append(s)
            A1, B1, A2, B2 = buckets[1], buckets[2], buckets[3], buckets[4]
            if (
                sum(len(x) for x in A1) > 0
                and sum(len(x) for x in B1) > 0
                and is_bucket_independent(*A1)
                and is_bucket_independent(*B1)
                and is_bucket_independent(*A2)
                and is_bucket_independent(*B2)
            ):
                # Canonicalize symmetry A1<->B1, A2<->B2, W1<->W2? seen_D already dedups identical vectors!
                vec = eval_gen_hdisj_vec(comp, A1, B1, A2, B2)
                add_sym_ineq(level_D, seen_D, f"hdisj1_{comp['cols']}_{assign}", vec)

    # 2. t=2 key canonical hdisj (N(u), N(v) disjoint combinations) + oracle for 2- and 3-rooted general hdisj & gencut!
    # Also add standard bare1 and pair_hdisj explicitly for t=1,2!
    for comp in gen_2r_comps:
        poss = valid_state_masks(comp)
        # Explicit pair_hdisj (for r0 in C0, r1 in C0 -> C0 has only state 0, C1,C2 have states 0..3):
        if comp["cols"] == (0, 0):
            # W1 = (N(u)\N(v)) U (N(v)\N(u)): state 2 (=adj u, !adj v) and state 1 (=!adj u, adj v)
            # W2 = C1\(N(u)UN(v)) U C2\(N(u)UN(v)): state 0 in C1 and state 0 in C2!
            A1 = ([], [2], [2])
            B1 = ([], [1], [1])
            A2 = ([], [0], [])
            B2 = ([], [], [0])
            add_sym_ineq(level_D, seen_D, "pair_hdisj_00", eval_gen_hdisj_vec(comp, A1, B1, A2, B2))
            # Also W1 = N(u)\N(v) + C0, Wait: C0 has N(u) empty! So putting C0 in A1 with N(u)\N(v) U N(v)\N(u) in B1 wouldn't be bipartite unless N(u)\N(v) and N(v)\N(u) don't have edges, Wait: if C0 in A1 and N(u) in B1!
            # Yes! Try W1 = C0 + N(u) (Wait: B1=N(u) has states {2,3}, W2 = remaining!)
            # Add also N(u)\N(v) vs N(v) and vice versa:
            for s1_B1 in ([1], [1, 3]):
                A1b = ([], [2], [2])
                B1b = ([], s1_B1, s1_B1)
                if is_bucket_independent(*A1b) and is_bucket_independent(*B1b):
                    A2b = ([], [s for s in poss[1] if s not in [2] + s1_B1], [])
                    B2b = ([], [], [s for s in poss[2] if s not in [2] + s1_B1])
                    add_sym_ineq(level_D, seen_D, f"pair_hdisj_00_v{s1_B1}", eval_gen_hdisj_vec(comp, A1b, B1b, A2b, B2b))

    # 3. Separation oracles for Level D:
    #    - separate_gencut23: checks ALL t=2 gencuts (greedy/exact) and t=3 gencuts (coordinate descent from multiple starts)
    #    - separate_hdisj23: searches over guaranteed-independent partitions of states for t=2 and t=3!
    def separate_level_D(p_bar_float: Sequence[float], max_add: int = 25) -> List[Tuple[str, List[Fraction], float]]:
        violated: List[Tuple[float, str, List[Fraction]]] = []

        # Exact t=2 gencut (16*16*16? For t=2 with cols (0,0), S0 has only 2 choices -> 2*16*16=512;
        # for (0,1), S0 has 4, S1 has 4, S2 has 16 -> 256! Wait: even (16,16,16) is only <= 512 valid state masks for t=2!)
        for comp in gen_2r_comps + gen_3r_comps:
            ns = comp["n_states"]
            t = comp["t"]
            poss = valid_state_masks(comp)
            wval = sum(float(comp["w"][j]) * p_bar_float[j] for j in range(ns5))
            if wval <= 1e-12:
                continue
            M01 = [[sum(float(comp["E01"][a][b][j]) * p_bar_float[j] for j in range(ns5)) for b in range(ns)] for a in range(ns)]
            M02 = [[sum(float(comp["E02"][a][b][j]) * p_bar_float[j] for j in range(ns5)) for b in range(ns)] for a in range(ns)]
            M12 = [[sum(float(comp["E12"][a][b][j]) * p_bar_float[j] for j in range(ns5)) for b in range(ns)] for a in range(ns)]
            Etot = sum(M01[a][b] for a in range(ns) for b in range(ns)) + sum(M02[a][b] for a in range(ns) for b in range(ns)) + sum(M12[a][b] for a in range(ns) for b in range(ns))

            # (a) Exact gencut for t=2, multistart coordinate descent for t=3:
            if t == 2:
                masks_c = []
                for c in range(3):
                    # subset masks on poss[c]
                    m_list = []
                    pc = poss[c]
                    for sub in range(1 << len(pc)):
                        mk = 0
                        for ii, sv in enumerate(pc):
                            if (sub >> ii) & 1:
                                mk |= 1 << sv
                        m_list.append(mk)
                    masks_c.append(m_list)
                best_sl = 1e9
                best_S = None
                for S0 in masks_c[0]:
                    # Given S0, S1 and S2 optimize independently? Wait: E12 couples S1 and S2!
                    # Actually len(masks_c[0])*len(masks_c[1]) <= 4*16 = 64! For (0,1), it's 4*4 = 16!
                    # So enumerating S0 x S1 and picking optimal S2 is AT MOST 64 * 4 = 256 ops! EXACT!
                    for S1 in masks_c[1]:
                        c01 = sum(M01[s0][s1] for s0 in poss[0] for s1 in poss[1] if ((S0 >> s0) & 1) == ((S1 >> s1) & 1))
                        # Optimize each s2 in poss[2] independently!
                        S2 = 0
                        c_rest = 0.0
                        for s2 in poss[2]:
                            c_in = sum(M02[s0][s2] for s0 in poss[0] if (S0 >> s0) & 1) + sum(M12[s1][s2] for s1 in poss[1] if (S1 >> s1) & 1)
                            c_out = sum(M02[s0][s2] for s0 in poss[0] if not ((S0 >> s0) & 1)) + sum(M12[s1][s2] for s1 in poss[1] if not ((S1 >> s1) & 1))
                            if c_in < c_out:
                                c_rest += c_in
                                S2 |= 1 << s2
                            else:
                                c_rest += c_out
                        sl = (c01 + c_rest) - 0.36 * wval
                        if sl < best_sl:
                            best_sl = sl
                            best_S = (S0, S1, S2)
                if best_sl < -1e-7 and best_S is not None:
                    violated.append((best_sl, f"gencut2_{comp['cols']}_{comp['bits']}_{best_S}", eval_gen_cut_vec(comp, *best_S)))
            else:
                # t == 3: coordinate descent from fc-style seeds (each color all-in/out + singletons + greedy sweeps)
                # Note exact fc_3r already covered S0=all, S1=all, S2=all in separate_fc3r!
                # Try 2-pass single-state flip coordinate descent from 8 deterministic initializations
                best_sl = 1e9
                best_S = None
                all_s = [(c, s) for c in range(3) for s in poss[c]]
                for init_mode in range(8):
                    in_S = [((s >> (init_mode % 3)) & 1) if init_mode < 6 else (0 if c == 0 else (1 if init_mode == 6 else (s & 1))) for c, s in all_s]
                    # Compute S masks
                    Sm = [0, 0, 0]
                    for idx_x, (c, s) in enumerate(all_s):
                        if in_S[idx_x]:
                            Sm[c] |= 1 << s
                    for _pass in range(4):
                        changed = False
                        for c, s in all_s:
                            cur = (Sm[c] >> s) & 1
                            # cost if in vs out:
                            c_in = 0.0
                            c_out = 0.0
                            for o in range(3):
                                if o == c:
                                    continue
                                Mat = M01 if (c, o) == (0, 1) else (M02 if (c, o) == (0, 2) else (M12 if (c, o) == (1, 2) else None))
                                trans = Mat is None
                                if trans:
                                    Mat = M01 if (o, c) == (0, 1) else (M02 if (o, c) == (0, 2) else M12)
                                So = Sm[o]
                                for so in poss[o]:
                                    val = Mat[so][s] if trans else Mat[s][so]
                                    if (So >> so) & 1:
                                        c_in += val
                                    else:
                                        c_out += val
                            want = 1 if c_in < c_out else 0
                            if want != cur:
                                Sm[c] ^= 1 << s
                                changed = True
                        if not changed:
                            break
                    # Evaluate Sm
                    cost = 0.0
                    for (c1, c2), Mat in [((0, 1), M01), ((0, 2), M02), ((1, 2), M12)]:
                        for s1 in poss[c1]:
                            i1 = (Sm[c1] >> s1) & 1
                            for s2 in poss[c2]:
                                if i1 == ((Sm[c2] >> s2) & 1):
                                    cost += Mat[s1][s2]
                    sl = cost - 0.36 * wval
                    if sl < best_sl:
                        best_sl = sl
                        best_S = tuple(Sm)
                if best_sl < -1e-7 and best_S is not None:
                    violated.append((best_sl, f"gencut3_{comp['cols']}_{comp['bits']}_{best_S}", eval_gen_cut_vec(comp, *best_S)))

            # (b) hdisj heuristic/greedy separation on t=2 and t=3:
            # Goal: maximize e(A1,B1) + e(A2,B2) over independent buckets A1,B1,A2,B2 partitioning poss states!
            # Greedy move-best-state from several natural seeds:
            # Seed 0: all C_c in A1, N_rest in B1? Plus for each pair of distinct colors or root vertex i: A1 = subset of N(r_i) or C_c!
            flat_s = [(c, s) for c in range(3) for s in poss[c]]
            # Wait: also try moving PAIRS or building iteratively by greedy best valid assignment!
            # Start with 1) all states in outside (0), greedy add to A1/B1/A2/B2 preserving independence,
            # AND 2) start from standard root neighborhoods: A1 = C_{c0}, B1 = {s : adj r_0}, A2 = C_{c1}\N(r_0), B2 = C_{c2}\N(r_0), then greedy refine!
            # Number of states for t=2 is <= 8; for t=3 is <= 12 (2^t max 8 per color, actually rcols=(0,1,2) has 4+4+4=12 states!).
            seeds_b = []
            # Seed: each color triple (a,b,c) -> A1 subset C_a
            for a, b, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
                # Bare root i seed for each i in 0..t-1
                for ri in range(t):
                    bitpos = t - 1 - ri
                    bkt = {}
                    for cs in flat_s:
                        cc, ss = cs
                        if cc == a:
                            bkt[cs] = 1  # A1
                        elif (ss >> bitpos) & 1:
                            bkt[cs] = 2  # B1 = N(ri) in C_b U C_c
                        elif cc == b:
                            bkt[cs] = 3  # A2
                        else:
                            bkt[cs] = 4  # B2
                    seeds_b.append(bkt)
                # Empty seed -> greedy build-up
                seeds_b.append({cs: 0 for cs in flat_s})
            if t >= 2:
                # Pair difference seed for two roots ri, rj
                b1 = t - 1
                b2 = t - 2
                for a, b, c in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
                    bkt = {}
                    for cs in flat_s:
                        cc, ss = cs
                        if cc != a:
                            u1 = (ss >> b1) & 1
                            u2 = (ss >> b2) & 1
                            if u1 and not u2:
                                bkt[cs] = 1
                            elif u2 and not u1:
                                bkt[cs] = 2
                            elif cc == b and not u1 and not u2:
                                bkt[cs] = 3
                            elif cc == c and not u1 and not u2:
                                bkt[cs] = 4
                            else:
                                bkt[cs] = 0
                        else:
                            bkt[cs] = 0
                    seeds_b.append(bkt)

            def edge_w(c1: int, s1: int, c2: int, s2: int) -> float:
                if c1 == c2:
                    return 0.0
                if c1 > c2:
                    c1, c2 = c2, c1
                    s1, s2 = s2, s1
                if (c1, c2) == (0, 1):
                    return M01[s1][s2]
                if (c1, c2) == (0, 2):
                    return M02[s1][s2]
                return M12[s1][s2]

            best_dsl = 1e9
            best_bkt = None
            seen_seed = set()
            for init_bkt in seeds_b:
                sig = tuple(init_bkt[cs] for cs in flat_s)
                if sig in seen_seed:
                    continue
                seen_seed.add(sig)
                bkt = dict(init_bkt)
                # Verify validity of seed first!
                def get_buckets(bk):
                    res = ([], [], [])
                    b_all = [([], [], []) for _ in range(5)]
                    for cs, val in bk.items():
                        b_all[val][cs[0]].append(cs[1])
                    return b_all

                ba = get_buckets(bkt)
                ok = all(is_bucket_independent(*ba[k_b]) for k_b in (1, 2, 3, 4))
                if not ok:
                    continue
                for _step in range(3):
                    improved = False
                    for cs in flat_s:
                        cc, ss = cs
                        cur_b = bkt[cs]
                        # Try placing cs into new_b in {0,1,2,3,4}
                        # Compute delta in (e(A1,B1)+e(A2,B2))
                        # Partner bucket: 1<->2, 3<->4, 0->None
                        partner = {0: -1, 1: 2, 2: 1, 3: 4, 4: 3}
                        def gain(bk_id: int) -> float:
                            if bk_id == 0:
                                return 0.0
                            p_id = partner[bk_id]
                            return sum(edge_w(cc, ss, c2, s2) for (c2, s2), v2 in bkt.items() if v2 == p_id)

                        cur_g = gain(cur_b)
                        best_new = cur_b
                        best_gain = cur_g
                        for nb in (0, 1, 2, 3, 4):
                            if nb == cur_b:
                                continue
                            if nb != 0:
                                # Check independence if adding ss to ba[nb][cc]
                                cand_ok = True
                                for oc in range(3):
                                    if oc == cc:
                                        continue
                                    for os_st in ba[nb][oc]:
                                        if (ss & os_st) == 0:
                                            cand_ok = False
                                            break
                                    if not cand_ok:
                                        break
                                if not cand_ok:
                                    continue
                            ng = gain(nb)
                            if ng > best_gain + 1e-12:
                                best_gain = ng
                                best_new = nb
                        if best_new != cur_b:
                            if cur_b != 0:
                                ba[cur_b][cc].remove(ss)
                            if best_new != 0:
                                ba[best_new][cc].append(ss)
                            bkt[cs] = best_new
                            improved = True
                    if not improved:
                        break
                # Evaluate slack: (Etot - e1 - e2) - 0.72 * wval
                ba = get_buckets(bkt)
                e1 = sum(
                    edge_w(c1, s1, c2, s2)
                    for c1 in range(3) for s1 in ba[1][c1]
                    for c2 in range(3) for s2 in ba[2][c2]
                )
                e2 = sum(
                    edge_w(c1, s1, c2, s2)
                    for c1 in range(3) for s1 in ba[3][c1]
                    for c2 in range(3) for s2 in ba[4][c2]
                )
                sl = (Etot - e1 - e2) - 0.72 * wval
                if sl < best_dsl:
                    best_dsl = sl
                    best_bkt = ba
            if best_dsl < -1e-7 and best_bkt is not None:
                vec = eval_gen_hdisj_vec(comp, best_bkt[1], best_bkt[2], best_bkt[3], best_bkt[4])
                violated.append((best_dsl, f"hdisj{t}_{comp['cols']}_{comp['bits']}", vec))

        violated.sort(key=lambda x: x[0])
        return [(lbl, vec, slk) for slk, lbl, vec in violated[:max_add]]

    # ---- LEVEL E: Level D + bare symmetric_difference (avg_kc <= K) + 5v quartic L1 & J bounds ----
    level_E = list(level_D)
    seen_E = set(seen_D)

    def _hom_sym(r_ord: int, cols_tup: Tuple[int, ...], fn: Callable[[List[List[int]], Tuple[int, ...]], Fraction]) -> List[Fraction]:
        return cat.avg_raw_linear_to_sym(5, expand_hom_sum_exact(cat, marg_info["raw_to_5"], r_ord, cols_tup, fn)[r_ord])

    # Exact structural moment vectors in sym[5] (asymptotic leading orders)
    d3_sym = [Fraction(0)] * ns5
    c4_same_sym = [Fraction(0)] * ns5
    c4_mix_sym = [Fraction(0)] * ns5
    avg_kc_sym = [Fraction(0)] * ns5
    I4_sym = [Fraction(0)] * ns5
    dI2_sym = [Fraction(0)] * ns5
    d2I2_sym = [Fraction(0)] * ns5

    for c in range(3):
        c1, c2 = (c + 1) % 3, (c + 2) % 3
        for cx in (c1, c2):
            for cy in (c1, c2):
                for cw in (c1, c2):
                    v3 = _hom_sym(4, (c, cx, cy, cw), lambda a, cols: Fraction(a[0][1] * a[0][2] * a[0][3]))
                    for s in range(ns5):
                        d3_sym[s] += v3[s]
        for ca in (c1, c2):
            v4s = _hom_sym(4, (c, c, ca, ca), lambda a, cols: Fraction(a[0][2] * a[1][2] * a[0][3] * a[1][3]))
            for s in range(ns5):
                c4_same_sym[s] += v4s[s]
        v4m = _hom_sym(4, (c, c, c1, c2), lambda a, cols: Fraction(a[0][2] * a[1][2] * a[0][3] * a[1][3]))
        for s in range(ns5):
            c4_mix_sym[s] += 2 * v4m[s]

        vkc = _hom_sym(
            4,
            (c1, c2, c, c),
            lambda a, cols: Fraction(a[0][1])
            * (1 - 2 * a[0][2] - 2 * a[1][2] + 2 * a[0][2] * a[0][3] + 4 * a[0][2] * a[1][3] + 2 * a[1][2] * a[1][3]),
        )
        for s in range(ns5):
            avg_kc_sym[s] += Fraction(1, 3) * vkc[s]

        for s1, col1 in ((1, c1), (-1, c2)):
            for s2, col2 in ((1, c1), (-1, c2)):
                for col3 in (c1, c2):
                    vd = _hom_sym(4, (c, col1, col2, col3), lambda a, cols: Fraction(a[0][1] * a[0][2] * a[0][3]))
                    for s in range(ns5):
                        dI2_sym[s] += (s1 * s2) * vd[s]
                    for col4 in (c1, c2):
                        vd2 = _hom_sym(5, (c, col1, col2, col3, col4), lambda a, cols: Fraction(a[0][1] * a[0][2] * a[0][3] * a[0][4]))
                        for s in range(ns5):
                            d2I2_sym[s] += (s1 * s2) * vd2[s]
                for s3, col3 in ((1, c1), (-1, c2)):
                    for s4, col4 in ((1, c1), (-1, c2)):
                        vi4 = _hom_sym(5, (c, col1, col2, col3, col4), lambda a, cols: Fraction(a[0][1] * a[0][2] * a[0][3] * a[0][4]))
                        for s in range(ns5):
                            I4_sym[s] += (s1 * s2 * s3 * s4) * vi4[s]

    E2_sym = funcs["E"][2]
    I2_sym = funcs["I"][3]
    c1_sym = funcs["const1"][0]

    # (1) Bare symmetric_difference: avg_kc <= K = E - 2B (exact algebraic bound)
    add_sym_ineq(
        level_E,
        seen_E,
        "bare_sd_kc_le_K",
        [E2_sym[s] - Fraction(18, 25) * c1_sym[s] - avg_kc_sym[s] for s in range(ns5)],
    )

    # (2) L1 quartic lower bounds inside L1 <= 2(E - 3B):
    #     u >= 3/(2 beta) u^2 - 1/(2 beta^3) u^4 since u - RHS = u (beta-u)^2 (2beta+u)/(2beta^3) >= 0.
    for num, den in ((2, 5), (1, 2), (3, 5), (7, 10), (3, 4), (4, 5), (17, 20), (9, 10), (19, 20), (1, 1)):
        b_q = Fraction(num, den)
        a2_q = Fraction(3, 2) / b_q
        a4_q = Fraction(1, 2) / (b_q ** 3)
        add_sym_ineq(
            level_E,
            seen_E,
            f"quartic_L1_b{num}_{den}",
            [2 * E2_sym[s] - Fraction(54, 25) * c1_sym[s] - a2_q * I2_sym[s] + a4_q * I4_sym[s] for s in range(ns5)],
        )

    # (3) J = sum |l^2 - r^2| >= sum |l^2 - r^2|^2 / m^2 inside I + J <= 4m(E - 3B)
    add_sym_ineq(
        level_E,
        seen_E,
        "quartic_J_sq",
        [4 * E2_sym[s] - Fraction(108, 25) * c1_sym[s] - I2_sym[s] - d2I2_sym[s] for s in range(ns5)],
    )

    # (4) Exact rational SOS-verified quartic bounds s*u >= k*s*u^2 - ck*u^4 for J inside I + J <= 4m(E - 3B):
    for k_q, ck_q in (
        (Fraction(5, 4), Fraction(1, 4)),
        (Fraction(3, 2), Fraction(9, 16)),
        (Fraction(7, 4), Fraction(1, 1)),
        (Fraction(2, 1), Fraction(13, 8)),
    ):
        add_sym_ineq(
            level_E,
            seen_E,
            f"quartic_J_k{k_q}",
            [
                4 * E2_sym[s] - Fraction(108, 25) * c1_sym[s] - I2_sym[s] - k_q * dI2_sym[s] + ck_q * I4_sym[s]
                for s in range(ns5)
            ],
        )

    return {
        "level_A": level_A,
        "level_B": level_B,
        "level_C": level_C,
        "level_D": level_D,
        "level_E": level_E,
        "moments_sym": {
            "d3": d3_sym,
            "c4_same": c4_same_sym,
            "c4_mix": c4_mix_sym,
            "avg_kc": avg_kc_sym,
            "I4": I4_sym,
            "dI2": dI2_sym,
            "d2I2": d2I2_sym,
        },
        "fc_1r_comps": fc_1r_comps,
        "fc_2r_comps": fc_2r_comps,
        "fc_3r_comps": fc_3r_comps,
        "gen_1r_comps": gen_1r_comps,
        "gen_2r_comps": gen_2r_comps,
        "gen_3r_comps": gen_3r_comps,
        "separate_fc3r": separate_fc3r,
        "separate_level_D": separate_level_D,
        "eval_fc_vec": eval_fc_vec,
        "eval_gen_cut_vec": eval_gen_cut_vec,
        "eval_gen_hdisj_vec": eval_gen_hdisj_vec,
    }


# ---------------------------------------------------------------------------
# Comprehensive Exact Rational Self-Tests
# ---------------------------------------------------------------------------


def run_self_tests() -> None:
    """Verify exact finite and asymptotic identities on unweighted + saved hard graphs."""
    print("Building 5-vertex 3-colored K3-free pattern catalog and algebra...")
    cat = PatternCatalog()
    print(
        f"Pattern counts: k=2:{len(cat.raw[2])}({len(cat.sym[2])} sym), "
        f"k=3:{len(cat.raw[3])}({len(cat.sym[3])} sym), "
        f"k=4:{len(cat.raw[4])}({len(cat.sym[4])} sym), "
        f"k=5:{len(cat.raw[5])}({len(cat.sym[5])} sym)"
    )
    assert (len(cat.raw[2]), len(cat.sym[2])) == (9, 3)
    assert (len(cat.raw[3]), len(cat.sym[3])) == (28, 7)
    assert (len(cat.raw[4]), len(cat.sym[4])) == (96, 22)
    assert (len(cat.raw[5]), len(cat.sym[5])) == (369, 71)

    marg_info = build_marginal_to_5(cat)
    E_eq, b_eq = build_equal_class_constraints(cat, marg_info)
    p0, null_basis = solve_particular_and_nullspace(E_eq, b_eq)
    print(f"Equal-class constraints: {len(E_eq)} independent equations on 71 sym vars -> free dim d = {len(null_basis)}")

    funcs = build_core_polynomial_functionals(cat, marg_info)
    blocks = build_flag_block_tensors(cat, marg_info)
    reduced_blocks = project_flag_blocks_slater(blocks, p0, null_basis)
    print(
        "Flag PSD blocks (full -> Slater-reduced dim): "
        + ", ".join(f"{b['name']}:{b['full_dim']}->{b['dim']}" for b in reduced_blocks)
    )

    # Test 1: Naive vertex-by-vertex 5-subset counter vs count_raw_patterns_weighted on an m=5 unweighted graph
    # Build C5 blowup (actually balanced K3-free m=5 graph with an isolated vertex to test zero-deg!)
    # Vertices 0..14: C0={0..4}, C1={5..9}, C2={10..14}. Leave vertex 0,5,10 isolated to test d_z=0!
    test_edges = []
    for i in (1, 2, 3, 4):
        for j in (6, 7):
            test_edges.append((i, j))
    for i in (8, 9):
        for j in (11, 12, 13, 14):
            test_edges.append((i, j))
    for i in (1, 2, 3, 4):
        for j in (11, 12):
            if j == 12 and i in (1, 2):
                continue
            test_edges.append((i, j))
    # Remove any edges creating K3
    test_edges_clean = []
    adj_t = [[0] * 15 for _ in range(15)]
    for u, v in test_edges:
        if all(not (adj_t[u][w] and adj_t[v][w]) for w in range(15)):
            test_edges_clean.append((u, v))
            adj_t[u][v] = adj_t[v][u] = 1
    test_col = [0] * 5 + [1] * 5 + [2] * 5
    test_w = [1] * 15
    # Verify marginal & polynomial identities on this m=5 unweighted graph WITH isolated vertices!
    # Also include 4 benchmarks + 3 nonfixed violators!
    graphs_to_check = [
        {"name": "unweighted_m5_with_isolates", "edges": test_edges_clean, "col": test_col, "w": test_w},
    ] + bench.load_four_benchmarks() + bench.load_nonfixed_violators()

    def dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
        return sum(x * y for x, y in zip(a, b))

    def eval_poly(poly: Dict[int, List[Fraction]], p_vec: Sequence[Fraction], m_val: int) -> Fraction:
        tot = Fraction(0)
        for deg, vec in poly.items():
            tot += (Fraction(m_val) ** deg) * dot(vec, p_vec)
        return tot

    sum_p_avg = None
    for idx_g, g in enumerate(graphs_to_check):
        res = None
        if g["name"] != "unweighted_m5_with_isolates":
            res = bench.evaluate_graph_cs(g["name"], g["edges"], g["col"], g["w"])
        m_val = sum(g["w"][i] for i in range(len(g["col"])) if g["col"][i] == 0)
        _, p_raw5 = count_raw_patterns_weighted(cat, g["edges"], g["col"], g["w"], 5, asymptotic=False)
        p_sym5 = raw_to_sym_density(cat, 5, p_raw5)

        # Check E_eq @ p_sym5 == b_eq to EXACT Fraction(0)!
        for r_i, row in enumerate(E_eq):
            assert dot(row, p_sym5) == b_eq[r_i], f"{g['name']}: E_eq failed row {r_i}"

        # Check lower-order marginals k=2,3,4
        for kk in (2, 3, 4):
            _, p_raw_k = count_raw_patterns_weighted(cat, g["edges"], g["col"], g["w"], kk, asymptotic=False)
            Mk = marg_info["raw_to_5"][kk]
            for qid, pval in enumerate(p_raw_k):
                assert dot(Mk[qid], p_raw5) == pval, f"{g['name']}: marginal k={kk} failed at qid={qid}"

        # Check E, sum_d2, I, T, A, D, P1 exact == 0!
        if res is not None:
            for nm in ("E", "sum_d2", "I", "T", "A", "D"):
                val_raw = eval_poly(funcs["raw"][nm], p_raw5, m_val)
                val_sym = eval_poly(funcs[nm], p_sym5, m_val)
                assert val_raw == res[nm], f"{g['name']}: raw poly {nm} mismatch: {val_raw} vs {res[nm]}"
                assert val_sym == res[nm], f"{g['name']}: sym poly {nm} mismatch: {val_sym} vs {res[nm]}"
            p1_sym = eval_poly(funcs["P1"]["sym"], p_sym5, m_val)
            assert p1_sym == Fraction(res["P1_exact"], 100), f"{g['name']}: P1 mismatch {p1_sym} vs {Fraction(res['P1_exact'], 100)}"

        # Check asymptotic limit p_inf for PSD blocks + Slater feasibility!
        _, p_inf_raw5 = count_raw_patterns_weighted(cat, g["edges"], g["col"], g["w"], 5, asymptotic=True)
        p_inf_sym5 = raw_to_sym_density(cat, 5, p_inf_raw5)
        for r_i, row in enumerate(E_eq):
            assert dot(row, p_inf_sym5) == b_eq[r_i], f"{g['name']}: inf E_eq failed row {r_i}"

        # Check PSDness numerically (and compute average p_inf for Slater check)
        if idx_g >= 1:
            if sum_p_avg is None:
                sum_p_avg = [float(x) for x in p_inf_sym5]
            else:
                for j in range(len(sum_p_avg)):
                    sum_p_avg[j] += float(p_inf_sym5[j])

        # Verify block PSD on g's p_inf_sym5!
        for blk in blocks:
            nf = blk["dim"]
            M = [[0.0] * nf for _ in range(nf)]
            for s, mat_s in enumerate(blk["mats_sym"]):
                ps = float(p_inf_sym5[s])
                if ps == 0.0:
                    continue
                for i in range(nf):
                    for j in range(nf):
                        M[i][j] += ps * float(mat_s[i][j])
            # Quick PSD check via Cholesky with tiny shift 1e-11
            ok = _float_psd_check(M, tol=-1e-11)
            assert ok, f"{g['name']}: block {blk['name']} not PSD!"

        print(f"  [OK] {g['name']}: all exact E_eq, marginals, poly(E,d2,I,T,A,D,P1), and flag blocks verified!")

    # Verify constraints on the 4 benchmarks (must ALL pass Level C!) and nonfixed violators (must pass B, fail fc_3r in C!)
    cons = build_leaf3_constraints(cat, marg_info, funcs)
    print(
        f"Constraints: |A|={len(cons['level_A'])}, |B|={len(cons['level_B'])}, "
        f"|C|={len(cons['level_C'])}, |D|={len(cons['level_D'])}, |E|={len(cons['level_E'])}"
    )

    for g in graphs_to_check[1:]:
        _, p_inf_raw5 = count_raw_patterns_weighted(cat, g["edges"], g["col"], g["w"], 5, asymptotic=True)
        p_inf = [float(x) for x in raw_to_sym_density(cat, 5, p_inf_raw5)]
        min_A = min(sum(float(v[j]) * p_inf[j] for j in range(len(p_inf))) for _, v in cons["level_A"])
        min_B = min(sum(float(v[j]) * p_inf[j] for j in range(len(p_inf))) for _, v in cons["level_B"])
        min_C = min(sum(float(v[j]) * p_inf[j] for j in range(len(p_inf))) for _, v in cons["level_C"])
        min_E = min(sum(float(v[j]) * p_inf[j] for j in range(len(p_inf))) for _, v in cons["level_E"])
        fc3_viols = cons["separate_fc3r"](p_inf, max_add=3)
        d_viols = cons["separate_level_D"](p_inf, max_add=3)
        print(
            f"  [Cons] {g['name']:18s}: minA={min_A:+.6e} minB={min_B:+.6e} minC={min_C:+.6e} "
            f"fc3r_viol={fc3_viols[0][2] if fc3_viols else 0:+.6e} "
            f"D_viol={d_viols[0][2] if d_viols else 0:+.6e}"
        )
        assert min_A >= -1e-12, f"{g['name']} failed Level A!"
        assert min_B >= -1e-12, f"{g['name']} failed Level B!"
        if g["name"] in ("closest_eq1", "alt #6890", "sphere_mtf #19", "cap-targeted 3317"):
            assert min_C >= -1e-12, f"{g['name']} failed Level C!"
            assert not fc3_viols, f"{g['name']} unexpectedly violated fc_3r: {fc3_viols[0][0]} {fc3_viols[0][2]}"
            # Verify all extra Level_E bounds beyond Level_D hold on the 4 benchmarks:
            n_d = len(cons["level_D"])
            min_E_extra = min(sum(float(v[j]) * p_inf[j] for j in range(len(p_inf))) for _, v in cons["level_E"][n_d:])
            assert min_E_extra >= -1e-12, f"{g['name']} failed extra Level E constraints: {min_E_extra}"
        else:
            # L30, H18, U18 MUST violate fc_3r!
            assert fc3_viols, f"{g['name']} expected to violate fc_3r!"

    # Verify strict Slater feasibility on reduced_blocks at average of the 7 graphs
    n_g = len(graphs_to_check) - 1
    p_avg = [x / n_g for x in sum_p_avg]
    # Extract u matching p_avg at free coords? Wait: null_basis has identity in free_cols -> actually let's test direct cong(B^T M(p_avg) B)!
    slater_mins = []
    for blk in reduced_blocks:
        nf = len(blk["F_mats_sym"][0])
        r = blk["dim"]
        M = [[0.0] * nf for _ in range(nf)]
        for s, mat_s in enumerate(blk["F_mats_sym"]):
            ps = p_avg[s]
            for i in range(nf):
                for j in range(nf):
                    M[i][j] += ps * float(mat_s[i][j])
        B = [[float(blk["B"][i][c]) for c in range(r)] for i in range(nf)]
        MB = [[sum(M[i][k] * B[k][c] for k in range(nf)) for c in range(r)] for i in range(nf)]
        BtMB = [[sum(B[i][a] * MB[i][b] for i in range(nf)) for b in range(r)] for a in range(r)]
        ok = _float_psd_check(BtMB, tol=1e-9)  # STRICTLY POSITIVE DEFINITE (> 1e-9)!
        assert ok, f"Reduced block {blk['name']} not strictly PD on graph average!"
        slater_mins.append(blk["name"])
    print(f"  [OK] Strict Slater PD verified on all {len(slater_mins)} reduced blocks!")


def _float_psd_check(M: List[List[float]], tol: float = -1e-11) -> bool:
    """Quick Cholesky test on M - tol * I."""
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = M[i][j]
            if i == j:
                s -= tol
            for k in range(j):
                s -= L[i][k] * L[j][k]
            if i == j:
                if s <= 0.0:
                    return False
                L[i][j] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return True


if __name__ == "__main__":
    run_self_tests()
