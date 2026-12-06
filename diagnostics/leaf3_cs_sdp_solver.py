"""Pure-Python primal-dual interior-point SDP solver (HRVW/KSH/M predictor-corrector).

Solves the LMI-standard conic optimization problem:
    min_{u in R^d}   c^T u
    subject to       F_k(u) = F_{k,0} + sum_{j=1}^d u_j F_{k,j}  succeq 0   (k = 1..K)
                     s_r(u) = b_r     + sum_{j=1}^d u_j A_{r,j}  >= 0       (r = 1..R)

Returns both primal (u, {S_k}, s) and dual ({Z_k >= 0}, lam >= 0), dual objective,
duality gap, and primal/dual feasibility residuals.

Implemented in pure Python 3 with Mehrotra predictor-corrector, exact Cholesky
step-size fraction-to-boundary tests, and Schur complement regularization.
"""

from __future__ import annotations

import math
from typing import Any, Dict, List, Optional, Sequence, Tuple


def _cholesky(A: List[List[float]]) -> Optional[List[List[float]]]:
    """Return lower-triangular Cholesky factor L (A = L L^T) or None if not SPD."""
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Li = L[i]
        for j in range(i):
            Lj = L[j]
            s = Ai[j]
            for k in range(j):
                s -= Li[k] * Lj[k]
            Li[j] = s / Lj[j]
        s = Ai[i]
        for k in range(i):
            s -= Li[k] * Li[k]
        if s <= 0.0:
            return None
        Li[i] = math.sqrt(s)
    return L


def _chol_solve(L: List[List[float]], b: List[float]) -> List[float]:
    """Solve (L L^T) x = b given lower-triangular Cholesky factor L."""
    n = len(L)
    y = [0.0] * n
    for i in range(n):
        Li = L[i]
        s = b[i]
        for k in range(i):
            s -= Li[k] * y[k]
        y[i] = s / Li[i]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = y[i]
        for k in range(i + 1, n):
            s -= L[k][i] * x[k]
        x[i] = s / L[i][i]
    return x


def _chol_inv(L: List[List[float]]) -> List[List[float]]:
    """Invert SPD matrix A = L L^T cleanly via forward/back substitution."""
    n = len(L)
    # First invert L into Linv
    Linv = [[0.0] * n for _ in range(n)]
    for i in range(n):
        inv_ii = 1.0 / L[i][i]
        Linv[i][i] = inv_ii
        for j in range(i):
            s = 0.0
            Li = L[i]
            for k in range(j, i):
                s -= Li[k] * Linv[k][j]
            Linv[i][j] = s * inv_ii
    # A^{-1} = Linv^T Linv
    Ainv = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = 0.0
            for k in range(i, n):
                s += Linv[k][i] * Linv[k][j]
            Ainv[i][j] = s
            Ainv[j][i] = s
    return Ainv


def _solve_symmetric_regularized(H: List[List[float]], g: List[float], reg_base: float = 1e-12) -> List[float]:
    """Solve H x = g with progressive diagonal Cholesky regularization if nearly singular."""
    d = len(g)
    reg = 0.0
    for attempt in range(12):
        H_try = [row[:] for row in H]
        if reg > 0.0:
            for i in range(d):
                H_try[i][i] += reg
        L = _cholesky(H_try)
        if L is not None:
            return _chol_solve(L, g)
        reg = reg_base if reg == 0.0 else reg * 10.0
    # Fallback: Gaussian elimination with partial pivoting + small ridge
    M = [H[i][:] + [g[i]] for i in range(d)]
    for i in range(d):
        M[i][i] += 1e-8
    for c in range(d):
        piv = max(range(c, d), key=lambda r: abs(M[r][c]))
        M[c], M[piv] = M[piv], M[c]
        if abs(M[c][c]) < 1e-15:
            M[c][c] = 1e-12
        inv_p = 1.0 / M[c][c]
        for r in range(c + 1, d):
            f = M[r][c] * inv_p
            if f != 0.0:
                for k in range(c, d + 1):
                    M[r][k] -= f * M[c][k]
    x = [0.0] * d
    for r in range(d - 1, -1, -1):
        s = M[r][d]
        for c in range(r + 1, d):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def _matmul(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    n = len(A)
    C = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik == 0.0:
                continue
            Bk = B[k]
            for j in range(n):
                Ci[j] += aik * Bk[j]
    return C


def _trace_prod(A: List[List[float]], B: List[List[float]]) -> float:
    n = len(A)
    s = 0.0
    for i in range(n):
        Ai = A[i]
        Bi = B[i]
        for j in range(n):
            s += Ai[j] * Bi[j]
    return s


def _max_step_psd(M: List[List[float]], dM: List[List[float]]) -> float:
    """Find max alpha in (0, 1] such that M + alpha dM is SPD (via line search + Cholesky, or eig)."""
    # First check alpha = 1.0!
    n = len(M)
    cand = [[M[i][j] + dM[i][j] for j in range(n)] for i in range(n)]
    if _cholesky(cand) is not None:
        return 1.0
    # Binary search on [0, 1] (since M is SPD, feasible interval [0, alpha_max) is convex!)
    lo = 0.0
    hi = 1.0
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        cand = [[M[i][j] + mid * dM[i][j] for j in range(n)] for i in range(n)]
        if _cholesky(cand) is not None:
            lo = mid
        else:
            hi = mid
    return lo


def _min_eig_jacobi(A_in: List[List[float]], max_sweeps: int = 40) -> float:
    """Return smallest eigenvalue of symmetric matrix A_in via cyclic Jacobi."""
    n = len(A_in)
    if n == 0:
        return 0.0
    if n == 1:
        return A_in[0][0]
    A = [row[:] for row in A_in]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                v = abs(A[p][q])
                if v > max_off:
                    max_off = v
        if max_off < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) <= 1e-15:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = 1.0 / (tau + math.sqrt(1.0 + tau * tau)) if tau >= 0 else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        np = c * arp - s * arq
                        nq = s * arp + c * arq
                        A[r][p] = A[p][r] = np
                        A[r][q] = A[q][r] = nq
    return min(A[i][i] for i in range(n))


def solve_lmi_sdp(
    c: Sequence[float],
    blocks: Sequence[Dict[str, Any]],
    lin_A: Optional[Sequence[Sequence[float]]] = None,
    lin_b: Optional[Sequence[float]] = None,
    u_init: Optional[Sequence[float]] = None,
    max_iter: int = 80,
    tol: float = 1e-8,
    verbose: bool = False,
) -> Dict[str, Any]:
    """Solve min c^T u s.t. F_k(u) >= 0 and lin_A u + lin_b >= 0.

    Each entry of `blocks` has:
      - 'name': str
      - 'F0': n_k x n_k symmetric float matrix
      - 'Fj': list of d symmetric n_k x n_k float matrices
    Wait: can also pass sparse nonzero-j indices automatically computed here for speed!
    """
    d = len(c)
    K = len(blocks)
    lin_A_f = [list(map(float, row)) for row in (lin_A or [])]
    lin_b_f = [float(x) for x in (lin_b or [])]
    R = len(lin_A_f)

    # Pre-normalize block data & find nonzero Fj per block
    blk_data = []
    tot_dim = R
    for blk in blocks:
        n = len(blk["F0"])
        tot_dim += n
        F0 = [[float(x) for x in row] for row in blk["F0"]]
        Fj = [[[float(x) for x in row] for row in M] for M in blk["Fj"]]
        nz_j = []
        for j in range(d):
            Mj = Fj[j]
            if any(abs(Mj[a][b]) > 0.0 for a in range(n) for b in range(a, n)):
                nz_j.append(j)
        blk_data.append({"name": blk["name"], "n": n, "F0": F0, "Fj": Fj, "nz_j": nz_j})

    # Precompute nonzero indices of lin_A for fast matvec
    lin_nz = [[j for j in range(d) if lin_A_f[r][j] != 0.0] for r in range(R)]

    # Initialize (u, S, Z, s, lam)
    if u_init is not None:
        u = [float(x) for x in u_init]
    else:
        u = [0.0] * d

    # Scale initial dual/slacks sensibly relative to problem norm
    c_norm = max(1.0, math.sqrt(sum(ci * ci for ci in c)))
    S: List[List[List[float]]] = []
    Z: List[List[List[float]]] = []
    for bd in blk_data:
        n = bd["n"]
        # Evaluate F_k(u)
        Fk = [row[:] for row in bd["F0"]]
        for j in bd["nz_j"]:
            uj = u[j]
            if uj != 0.0:
                Mj = bd["Fj"][j]
                for a in range(n):
                    for b in range(n):
                        Fk[a][b] += uj * Mj[a][b]
        # Shift to ensure strict PD initialization
        me = _min_eig_jacobi(Fk)
        shift_S = max(1.0, -me + 1.0) if me < 0.2 else 0.0
        if shift_S > 0.0:
            for a in range(n):
                Fk[a][a] += shift_S
        S.append(Fk)
        scale_Z = max(1.0, c_norm / max(1, tot_dim))
        Z.append([[scale_Z if a == b else 0.0 for b in range(n)] for a in range(n)])

    s_vec = [0.0] * R
    lam = [0.0] * R
    scale_lam = max(1.0, c_norm / max(1, tot_dim))
    for r in range(R):
        val = lin_b_f[r] + sum(lin_A_f[r][j] * u[j] for j in lin_nz[r])
        s_vec[r] = val if val > 0.2 else max(1.0, abs(val) + 1.0)
        lam[r] = scale_lam

    status = "max_iter"
    obj_P = 0.0
    obj_D = 0.0
    best_res = {}

    for it in range(max_iter):
        # 1. Compute residuals:
        # R_P[k] = F_k(u) - S[k]   (want 0)
        # Wait CAREFUL WITH SIGN!
        # We want F_k(u + du) = S_k + dS_k => F_k(u) + F_k^{lin}(du) = S_k + dS_k => dS_k = F_k^{lin}(du) + (F_k(u) - S_k)!
        # Let R_P[k] := F_k(u) - S_k, and r_P[r] := b_r + A_r u - s_r.
        R_P = []
        primal_err_S = 0.0
        for k_idx, bd in enumerate(blk_data):
            n = bd["n"]
            Fk = [row[:] for row in bd["F0"]]
            for j in bd["nz_j"]:
                uj = u[j]
                Mj = bd["Fj"][j]
                for a in range(n):
                    for b in range(n):
                        Fk[a][b] += uj * Mj[a][b]
            Sk = S[k_idx]
            RPk = [[Fk[a][b] - Sk[a][b] for b in range(n)] for a in range(n)]
            R_P.append(RPk)
            for a in range(n):
                for b in range(a, n):
                    v = abs(RPk[a][b])
                    if v > primal_err_S:
                        primal_err_S = v

        r_P = [0.0] * R
        for r in range(R):
            val = lin_b_f[r] + sum(lin_A_f[r][j] * u[j] for j in lin_nz[r]) - s_vec[r]
            r_P[r] = val
            if abs(val) > primal_err_S:
                primal_err_S = abs(val)

        # Dual residual: r_D[j] = c[j] - sum_k <F_{k,j}, Z_k> - sum_r lam[r] A_{r,j}
        r_D = [float(x) for x in c]
        for k_idx, bd in enumerate(blk_data):
            Zk = Z[k_idx]
            Fj = bd["Fj"]
            for j in bd["nz_j"]:
                r_D[j] -= _trace_prod(Fj[j], Zk)
        for r in range(R):
            lr = lam[r]
            Ar = lin_A_f[r]
            for j in lin_nz[r]:
                r_D[j] -= lr * Ar[j]
        dual_err = max((abs(x) for x in r_D), default=0.0)

        # Objectives and duality gap <S, Z> + s^T lam
        obj_P = sum(c[j] * u[j] for j in range(d))
        obj_D = -sum(_trace_prod(blk_data[k]["F0"], Z[k]) for k in range(K)) - sum(
            lin_b_f[r] * lam[r] for r in range(R)
        )
        sz_sum = sum(_trace_prod(S[k], Z[k]) for k in range(K)) + sum(s_vec[r] * lam[r] for r in range(R))
        mu = sz_sum / max(1, tot_dim)
        rel_gap = abs(obj_P - obj_D) / (1.0 + abs(obj_P) + abs(obj_D))
        p_norm = primal_err_S / (1.0 + max(1.0, max((abs(b) for b in lin_b_f), default=1.0)))
        d_norm = dual_err / c_norm

        if verbose and (it % 5 == 0 or it < 3):
            print(
                f"  it={it:2d}: objP={obj_P:+.8e} objD={obj_D:+.8e} "
                f"gap={rel_gap:.2e} mu={mu:.2e} rP={p_norm:.2e} rD={d_norm:.2e}"
            )

        best_res = {
            "status": status,
            "iters": it,
            "u": u[:],
            "S": S,
            "Z": Z,
            "s": s_vec[:],
            "lam": lam[:],
            "obj_P": obj_P,
            "obj_D": obj_D,
            "mu": mu,
            "rel_gap": rel_gap,
            "primal_res": p_norm,
            "dual_res": d_norm,
        }
        if max(rel_gap, p_norm, d_norm) < tol:
            best_res["status"] = "optimal"
            return best_res

        # 2. Factorize S_k and build Schur complement matrix H (d x d):
        # Equation:
        #   F_k(du) - dS_k = -R_P[k]   => dS_k = R_P[k] + sum_j du_j F_{k,j}
        #   sum_k <F_{k,i}, dZ_k> + sum_r A_{r,i} dlam_r = r_D[i]
        #   dZ_k = -sym(S_k^{-1} dS_k Z_k) + sym(S_k^{-1} T_k)
        #        = -sym(S_k^{-1} (sum_j du_j F_{k,j}) Z_k) + sym(S_k^{-1} (T_k - R_P[k] Z_k))
        #   where T_k = sigma*mu*I - S_k Z_k - dS_aff dZ_aff!
        # Substituting into dual equation:
        #   sum_j du_j [ sum_k tr(F_{k,i} S_k^{-1} F_{k,j} Z_k) + sum_r (lam_r/s_r) A_{r,i} A_{r,j} ]
        #   = -r_D[i] + sum_k <F_{k,i}, sym(S_k^{-1} (T_k - R_P[k] Z_k))> + sum_r A_{r,i} (t_r - lam_r r_P[r]) / s_r
        # CHECK SIGNS!!
        # Dual eq: sum_k <F_{k,i}, dZ_k> + sum_r A_{r,i} dlam_r = r_D[i].
        # Wait: -dZ_k = +sym(S_k^{-1} dS^{lin} Z_k) - sym(S_k^{-1}(T_k - R_P Z_k)).
        # Moving dZ_k and dlam_r's du-part to the LEFT side:
        #   sum_k <F_{k,i}, sym(S_k^{-1} F_k(du) Z_k)> + sum_r A_{r,i} (lam_r/s_r) (A_r du)
        #   = -r_D[i] + sum_k <F_{k,i}, sym(S_k^{-1} (T_k - R_P Z_k))> + sum_r A_{r,i} (t_r - lam_r r_P[r]) / s_r !
        # Double check scalar term!
        #   s_r dlam_r + lam_r ds_r = t_r  (where t_r = sigma*mu - s_r lam_r - ds_aff dlam_aff).
        #   ds_r = r_P[r] + A_r du.
        #   => dlam_r = -(lam_r/s_r) (A_r du) + (t_r - lam_r r_P[r]) / s_r.
        # Substitute into sum_r A_{r,i} dlam_r + ... = r_D[i]:
        #   -(sum_r (lam_r/s_r) A_{r,i} A_r) du + sum_r A_{r,i}(...) - H_blk du + rhs_blk = r_D[i]
        # Rearrange to put H du on LHS:
        #   (H_blk + H_lin) du = -r_D[i] + rhs_blk + rhs_lin!  SIGNS MATCH 100%!!

        H = [[0.0] * d for _ in range(d)]
        Sinv_list: List[List[List[float]]] = []
        SinvF_list: List[Dict[int, List[List[float]]]] = []
        for k_idx, bd in enumerate(blk_data):
            n = bd["n"]
            Ls = _cholesky(S[k_idx])
            if Ls is None:
                # Try tiny nudge if numerical jitter happened
                Sk_nudge = [row[:] for row in S[k_idx]]
                for a in range(n):
                    Sk_nudge[a][a] += 1e-10
                Ls = _cholesky(Sk_nudge)
                if Ls is None:
                    return best_res
            Sinv = _chol_inv(Ls)
            Sinv_list.append(Sinv)
            Zk = Z[k_idx]
            Fj = bd["Fj"]
            nz_j = bd["nz_j"]
            SinvF_k: Dict[int, List[List[float]]] = {}
            SinvFZ_k: Dict[int, List[List[float]]] = {}
            for j in nz_j:
                sf = _matmul(Sinv, Fj[j])
                SinvF_k[j] = sf
                # Note tr(F_i S^{-1} F_j Z) = tr(F_i (S^{-1} F_j Z))!
                SinvFZ_k[j] = _matmul(sf, Zk)
            SinvF_list.append(SinvF_k)
            for idx_a, j in enumerate(nz_j):
                sfz_j = SinvFZ_k[j]
                Hj = H[j]
                for idx_b in range(idx_a, len(nz_j)):
                    i = nz_j[idx_b]
                    val = _trace_prod(Fj[i], sfz_j)
                    H[i][j] += val
                    if i != j:
                        Hj[i] += val

        # Scalar contribution to H:
        inv_s = [1.0 / s_vec[r] for r in range(R)]
        lam_inv_s = [lam[r] * inv_s[r] for r in range(R)]
        for r in range(R):
            w = lam_inv_s[r]
            Ar = lin_A_f[r]
            nzr = lin_nz[r]
            for idx_a, j in enumerate(nzr):
                wj = w * Ar[j]
                for idx_b in range(idx_a, len(nzr)):
                    i = nzr[idx_b]
                    val = wj * Ar[i]
                    H[i][j] += val
                    if i != j:
                        H[j][i] += val

        # Factor H once for both predictor and corrector!
        L_H = None
        H_reg = 0.0
        for _ in range(10):
            H_try = [row[:] for row in H]
            if H_reg > 0.0:
                for i in range(d):
                    H_try[i][i] += H_reg
            L_H = _cholesky(H_try)
            if L_H is not None:
                break
            H_reg = 1e-12 if H_reg == 0.0 else H_reg * 10.0

        def build_rhs_and_solve(
            sigma_mu: float,
            dS_aff: Optional[List[List[List[float]]]] = None,
            dZ_aff: Optional[List[List[List[float]]]] = None,
            ds_aff: Optional[List[float]] = None,
            dlam_aff: Optional[List[float]] = None,
        ) -> Tuple[List[float], List[List[List[float]]], List[List[List[float]]], List[float], List[float]]:
            rhs = [-x for x in r_D]
            Q_mats: List[List[List[float]]] = []
            for k_idx, bd in enumerate(blk_data):
                n = bd["n"]
                Sk = S[k_idx]
                Zk = Z[k_idx]
                Sinv = Sinv_list[k_idx]
                RPk = R_P[k_idx]
                # T_k - RPk Zk = sigma_mu * I - (Sk + RPk) Zk [- dS_aff dZ_aff]
                # Note Sk + RPk == F_k(u)!
                SZ = _matmul(Sk, Zk)
                RPZ = _matmul(RPk, Zk)
                M_in = [[-SZ[a][b] - RPZ[a][b] for b in range(n)] for a in range(n)]
                for a in range(n):
                    M_in[a][a] += sigma_mu
                if dS_aff is not None and dZ_aff is not None:
                    corr = _matmul(dS_aff[k_idx], dZ_aff[k_idx])
                    for a in range(n):
                        for b in range(n):
                            M_in[a][b] -= corr[a][b]
                SinvM = _matmul(Sinv, M_in)
                Qk = [[0.5 * (SinvM[a][b] + SinvM[b][a]) for b in range(n)] for a in range(n)]
                Q_mats.append(Qk)
                Fj = bd["Fj"]
                for j in bd["nz_j"]:
                    rhs[j] += _trace_prod(Fj[j], Qk)

            tr_vec = [0.0] * R
            for r in range(R):
                t_r = sigma_mu - s_vec[r] * lam[r]
                if ds_aff is not None and dlam_aff is not None:
                    t_r -= ds_aff[r] * dlam_aff[r]
                tr_vec[r] = t_r
                w = (t_r - lam[r] * r_P[r]) * inv_s[r]
                Ar = lin_A_f[r]
                for j in lin_nz[r]:
                    rhs[j] += Ar[j] * w

            if L_H is not None:
                du = _chol_solve(L_H, rhs)
            else:
                du = _solve_symmetric_regularized(H, rhs)

            # Recover dS, dZ, ds, dlam
            dS_out = []
            dZ_out = []
            for k_idx, bd in enumerate(blk_data):
                n = bd["n"]
                dSk = [row[:] for row in R_P[k_idx]]
                for j in bd["nz_j"]:
                    duj = du[j]
                    Mj = bd["Fj"][j]
                    for a in range(n):
                        for b in range(n):
                            dSk[a][b] += duj * Mj[a][b]
                dS_out.append(dSk)
                # dZ_k = Qk - sum_j du_j * sym(S^{-1} F_j Z)
                dZk = [row[:] for row in Q_mats[k_idx]]
                # Actually compute directly: sym(Sinv * F^{lin}(du) * Zk)
                Flin = [[0.0] * n for _ in range(n)]
                for j in bd["nz_j"]:
                    duj = du[j]
                    Mj = bd["Fj"][j]
                    for a in range(n):
                        for b in range(n):
                            Flin[a][b] += duj * Mj[a][b]
                sinv_flin_z = _matmul(_matmul(Sinv_list[k_idx], Flin), Z[k_idx])
                for a in range(n):
                    for b in range(n):
                        dZk[a][b] -= 0.5 * (sinv_flin_z[a][b] + sinv_flin_z[b][a])
                dZ_out.append(dZk)

            ds_out = [0.0] * R
            dlam_out = [0.0] * R
            for r in range(R):
                lin_du = sum(lin_A_f[r][j] * du[j] for j in lin_nz[r])
                ds_out[r] = r_P[r] + lin_du
                dlam_out[r] = -lam_inv_s[r] * lin_du + (tr_vec[r] - lam[r] * r_P[r]) * inv_s[r]

            return du, dS_out, dZ_out, ds_out, dlam_out

        # 3. Predictor (affine scaling) step: sigma = 0
        du_a, dS_a, dZ_a, ds_a, dlam_a = build_rhs_and_solve(0.0)

        def step_lengths(dS_v, dZ_v, ds_v, dlam_v) -> Tuple[float, float]:
            ap = 1.0
            ad = 1.0
            for k_idx in range(K):
                ap = min(ap, _max_step_psd(S[k_idx], dS_v[k_idx]))
                ad = min(ad, _max_step_psd(Z[k_idx], dZ_v[k_idx]))
            for r in range(R):
                if ds_v[r] < 0.0:
                    cand = -s_vec[r] / ds_v[r]
                    if cand < ap:
                        ap = cand
                if dlam_v[r] < 0.0:
                    cand = -lam[r] / dlam_v[r]
                    if cand < ad:
                        ad = cand
            return ap, ad

        ap_a, ad_a = step_lengths(dS_a, dZ_a, ds_a, dlam_a)
        # Affine complementarity gap ratio -> Mehrotra sigma
        sz_aff = 0.0
        for k_idx in range(K):
            n = blk_data[k_idx]["n"]
            Sa = [[S[k_idx][i][j] + ap_a * dS_a[k_idx][i][j] for j in range(n)] for i in range(n)]
            Za = [[Z[k_idx][i][j] + ad_a * dZ_a[k_idx][i][j] for j in range(n)] for i in range(n)]
            sz_aff += _trace_prod(Sa, Za)
        for r in range(R):
            sz_aff += (s_vec[r] + ap_a * ds_a[r]) * (lam[r] + ad_a * dlam_a[r])
        mu_aff = max(0.0, sz_aff) / max(1, tot_dim)
        sigma = min(1.0, (mu_aff / max(mu, 1e-30)) ** 3) if sz_sum > 0 else 0.25

        # 4. Corrector step
        du, dS, dZ, ds, dlam = build_rhs_and_solve(sigma * mu, dS_a, dZ_a, ds_a, dlam_a)
        ap_max, ad_max = step_lengths(dS, dZ, ds, dlam)
        tau = 0.98 if min(ap_max, ad_max) > 0.1 else 0.92
        ap = min(1.0, tau * ap_max)
        ad = min(1.0, tau * ad_max)

        # Wait: ensure step strictly makes S and Z PD even after rounding
        while ap > 1e-12:
            all_ok = True
            for k_idx in range(K):
                n = blk_data[k_idx]["n"]
                if _cholesky([[S[k_idx][i][j] + ap * dS[k_idx][i][j] for j in range(n)] for i in range(n)]) is None:
                    all_ok = False
                    break
            if all_ok:
                break
            ap *= 0.8
        while ad > 1e-12:
            all_ok = True
            for k_idx in range(K):
                n = blk_data[k_idx]["n"]
                if _cholesky([[Z[k_idx][i][j] + ad * dZ[k_idx][i][j] for j in range(n)] for i in range(n)]) is None:
                    all_ok = False
                    break
            if all_ok:
                break
            ad *= 0.8

        # Update primal with ap, dual with ad!
        for j in range(d):
            u[j] += ap * du[j]
        for k_idx in range(K):
            n = blk_data[k_idx]["n"]
            for a in range(n):
                for b in range(n):
                    S[k_idx][a][b] += ap * dS[k_idx][a][b]
                    Z[k_idx][a][b] += ad * dZ[k_idx][a][b]
                # Enforce exact symmetry
                for b in range(a):
                    S[k_idx][a][b] = S[k_idx][b][a] = 0.5 * (S[k_idx][a][b] + S[k_idx][b][a])
                    Z[k_idx][a][b] = Z[k_idx][b][a] = 0.5 * (Z[k_idx][a][b] + Z[k_idx][b][a])
        for r in range(R):
            s_vec[r] = max(1e-15, s_vec[r] + ap * ds[r])
            lam[r] = max(1e-15, lam[r] + ad * dlam[r])

        if max(ap, ad) < 1e-10 and it > 10:
            break

    return best_res


# ---------------------------------------------------------------------------
# Mandatory Unit Tests (Synthetic SDP + Exact E/m^2 <= 2 Flag Algebra Test)
# ---------------------------------------------------------------------------


def run_solver_unit_tests() -> None:
    """Verify SDP solver accuracy on synthetic and 5-vertex balanced 3-col K3-free test."""
    print("Running pure-Python SDP solver unit tests...")

    # Test 1: Synthetic 2-block + linear inequality SDP with known exact optimum:
    # min u0 + 2 u1  s.t.
    #   F1(u) = [[1+u0, u1], [u1, 1-u0]] >= 0   (=> u0^2 + u1^2 <= 1)
    #   u0 >= -0.5, u1 >= -0.5, u0 + u1 >= -1
    # Minimum on unit disk is -(1, 2)/sqrt(5) = (-0.447213595, -0.894427191),
    # WAIT: with u1 >= -0.5, optimal u1 = -0.5, then F1 >= 0 => u0 >= -sqrt(1 - 0.25) = -sqrt(3)/2!
    # Wait: u0 = -sqrt(3)/2 = -0.8660254 violates u0 >= -0.5!
    # So BOTH constraints u0 >= -0.5 and u1 >= -0.5 can be tight: at u = (-0.5, -0.5),
    # 0.5^2 + 0.5^2 = 0.5 <= 1 (inside disk!) and obj = -1.5!
    # Let's make F1 tight at an interior linear point: take u0 >= -0.8, u1 >= -0.6:
    # Optimal is (u0 = -0.8, u1 = -0.6), obj = -0.8 - 1.2 = -2.0, where u0^2 + u1^2 = 0.64 + 0.36 = 1!
    c1 = [1.0, 2.0]
    b1 = [
        {
            "name": "disk",
            "F0": [[1.0, 0.0], [0.0, 1.0]],
            "Fj": [
                [[1.0, 0.0], [0.0, -1.0]],
                [[0.0, 1.0], [1.0, 0.0]],
            ],
        }
    ]
    res1 = solve_lmi_sdp(c1, b1, lin_A=[[1.0, 0.0], [0.0, 1.0]], lin_b=[0.8, 0.6], verbose=False)
    print(f"  [Test 1: Disk+box] status={res1['status']} objP={res1['obj_P']:.9f} objD={res1['obj_D']:.9f} (expected -2.0)")
    assert abs(res1["obj_P"] - (-2.0)) < 1e-7
    assert abs(res1["obj_D"] - (-2.0)) < 1e-7
    assert res1["rel_gap"] < 1e-8

    # Test 2: Closed-form nontrivial SDP boundary: min c^T u on disk alone (F1 >= 0, c = (3, 4)) => opt = -5.0!
    res2 = solve_lmi_sdp([3.0, 4.0], b1, verbose=False)
    print(f"  [Test 2: Disk pure SDP] status={res2['status']} objP={res2['obj_P']:.9f} objD={res2['obj_D']:.9f} (expected -5.0)")
    assert abs(res2["obj_P"] - (-5.0)) < 1e-7
    assert abs(res2["obj_D"] - (-5.0)) < 1e-7

    # Test 3: Flag-algebra benchmark on our 5-vertex balanced 3-colored K3-free algebra!
    # Maximize E / m^2 (equivalently minimize -E / m^2) over balanced 3-colored K3-free graphs.
    # Note: K_{m, 2m} (C0 \cup C1 complete bipartite to C2) has E = 2 m^2 -> E/m^2 = 2.00000000!
    import leaf3_cs_sos_lib as sos_lib

    cat = sos_lib.PatternCatalog()
    marg_info = sos_lib.build_marginal_to_5(cat)
    E_eq, b_eq = sos_lib.build_equal_class_constraints(cat, marg_info)
    p0, null_basis = sos_lib.solve_particular_and_nullspace(E_eq, b_eq)
    funcs = sos_lib.build_core_polynomial_functionals(cat, marg_info)
    blocks_raw = sos_lib.build_flag_block_tensors(cat, marg_info)
    blocks_red = sos_lib.project_flag_blocks_slater(blocks_raw, p0, null_basis)

    d = len(null_basis)
    ns5 = len(p0)
    E_lead = funcs["E"][2]  # vector in sym[5] of E/m^2
    # Minimize (-E/m^2) = c0 - c^T u? Wait: p_bar = p0 + sum_j u_j N_j
    c0_E = sum(float(E_lead[s]) * float(p0[s]) for s in range(ns5))
    c_E = [-sum(float(E_lead[s]) * float(null_basis[j][s]) for s in range(ns5)) for j in range(d)]
    lin_A_nonneg = [[float(null_basis[j][s]) for j in range(d)] for s in range(ns5)]
    lin_b_nonneg = [float(p0[s]) for s in range(ns5)]

    res3 = solve_lmi_sdp(c_E, blocks_red, lin_A=lin_A_nonneg, lin_b=lin_b_nonneg, verbose=True)
    max_E_P = -(res3["obj_P"] - c0_E)
    max_E_D = -(res3["obj_D"] - c0_E)
    print(
        f"  [Test 3: max E/m^2 flag SOS] status={res3['status']} "
        f"primal_max_E/m^2={max_E_P:.8f} dual_bound={max_E_D:.8f} (expected 2.0)"
    )
    assert abs(max_E_P - 2.0) < 1e-6
    assert abs(max_E_D - 2.0) < 1e-6


if __name__ == "__main__":
    run_solver_unit_tests()
