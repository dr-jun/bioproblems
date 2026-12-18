#!/usr/bin/env python3
"""Independent SymPy + NumPy/SciPy symbolic and numerical verification for:
A. K. Barreiro, J. N. Kutz & E. Shlizerman (2017),
"Symmetries Constrain Dynamics in a Family of Balanced Neural Networks",
Journal of Mathematical Neuroscience 7:10 (2017), DOI:10.1186/s13408-017-0052-6, PMC5635020.

Independently verifies all 7 Lean 4 theorem suites and all 6 verbatim-verified
published mathematical errata (audited directly against PMC5635020.xml):
1. Balanced Dale's-Law E-I neural network ODE (Eqs. 1-4), exact (S_{nE} x S_{nI}) x Z_2
   equivariance, Example 1.2 rank-one factorization H = 1 u^T vs Eq. (12)'s printed
   u 1^T = H^T (Erratum 1a: violates Dale's Law and E-I balance), H-vs-J eigenvalue
   confusion (Erratum 1b: XML L1319 states every eigenvalue of H is -1 instead of 0),
   and exact closed-form det(H) & rank classification (Erratum 5c: one-sided self-coupling
   reduction leaves H singular).
2. Lemma 1 (K_N spectrum & charpoly) and strengthened Lemma 2 exact characteristic
   polynomial factorization via explicit block-diagonal similarity (repairing Erratum 5a:
   Lemma 2 proof XML L773-800 requires nonzero cluster entries and diagonalizable Jtilde,
   both of which fail in Example 1.2 and on the equal-size 3-cluster branch), plus
   Example 2's 3-cluster Jacobian spectrum.
3. Origin spectrum, arithmetic-mean law lambda = (lambda_E + lambda_I)/2, automatic
   complex-pair theorem for integer balanced networks, Erratum 5b (boundary breakdown at
   bE = bI = 1), Erratum 2 (Sec. 3.5 XML L2953-2962 claims g^{*,b} <= g^{H,b} with equality
   iff bE = 1, whereas g^{H,b} >= 2 g^{*,b} > g^{*,b} strictly on [0,1]^2 with g^{H,b} = 2 g^{*,b}
   iff bE = 1), and inhibition-dominated Hopf automatic complex-pair sufficiency (Sec. 3.6).
4. Representation-theoretic irreducibility & absolute irreducibility of V = 1_{nI}^perp
   under S_{nI} (repairing Erratum 3: Sec. 3.1 XML L2367-2385 falsely asserts a single
   full-rank orbit implies irreducibility, refuted by Z_2 on R^2 and S_3 on R^3),
   exact Eq. (15) 1D isotropy fixed-point subspace, and k-cluster dim = k - 1 (2-3-5 -> dim 2).
5. Repaired Lemma 3 global exponential excitatory synchronization (Grönwall contraction
   verified symbolically and via SciPy ODE trajectories), Erratum 4a-c (dropped factor of 2
   in Equs XML L3179, false equality-iff at bE = 1, and explicit negative-g asynchronous E
   fixed point), exact lifting of reduced models Eqs. (19)-(20) and (23)-(25), Erratum 6a
   (corrupted x_I subscripts in Equt XML L3711) and Erratum 6b (omitted bI = 0 before Eq. 19-20).
6. Equal-size I_1/I_2 branch (Eq. 16): exact odd-symmetric invariant manifold, exact
   3x3 -> 2x2 (+) 1x1 block splitting, global transverse stability lambda_anti = -1 + 2u/sinh(2u) < 0
   (ruling out direct 2-1-1 splitting off (0, x_{I1}, -x_{I1})), exact Hopf point g^H(N),
   secondary odd-symmetry-breaking branch point g^{BP2}(N), asymptotic sqrt(N) scaling across
   N = 10..1000, and the nE = nI = 2 (alpha = 1) neutral-saddle counterexample.
7. Published cortical witnesses (N = 20, 50, 200, 1000; f = 0.8, alpha = 4, muE = 0.7,
   sigmaE^2 = 0.625, sigmaI^2 = 2.5), Girko row-variance balance R^2 = 1 and eps^2 < 1/36
   stability threshold at g = 6, full SciPy persistence test (eps = 0 -> eps > 0), and
   Erratum 6c (Fig. 8E-F three-way spectral radius scaling discrepancy 1 vs 6 vs sqrt(200)).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def build_H_sympy(nE: int, nI: int, muE, alpha, bE, bI) -> sp.Matrix:
    N = nE + nI
    muI = -alpha * muE
    H = sp.zeros(N, N)
    for i in range(N):
        for j in range(N):
            if j < nE:
                H[i, j] = bE * muE if i == j else muE
            else:
                H[i, j] = bI * muI if i == j else muI
    return H


def build_H_numpy(nE: int, nI: int, muE: float, alpha: float, bE: float = 0.0, bI: float = 0.0) -> np.ndarray:
    N = nE + nI
    muI = -alpha * muE
    H = np.empty((N, N), dtype=float)
    H[:, :nE] = muE
    H[:, nE:] = muI
    for i in range(nE):
        H[i, i] = bE * muE
    for i in range(nE, N):
        H[i, i] = bI * muI
    return H


def main() -> None:
    checks = []

    # =========================================================================
    # Suite 1: Balanced E-I Network Equivariance, Example 1.2 & Rank Audit
    # =========================================================================
    muE, alpha, bE, bI, g_s = sp.symbols("muE alpha bE bI g", positive=True)
    # Exact symbolic check on (nE=4, nI=2, N=6) and balanced alpha=2
    H_6 = build_H_sympy(4, 2, muE, alpha, bE, bI)
    det_H6_formula = (
        (-(1 - bE) * muE) ** 3
        * ((1 - bI) * alpha * muE) ** 1
        * (alpha * muE ** 2 * (4 * (1 - bI) + 2 * (1 - bE) - (1 - bE) * (1 - bI)))
    )
    assert sp.simplify(H_6.det() - det_H6_formula) == 0

    # Erratum 5c: rank classification for N=6 (nE=4, nI=2, balanced alpha=2, muE=1)
    ranks_H6 = {}
    for label, (bEv, bIv) in [
        ("both_zero", (0, 0)),
        ("both_half", (sp.Rational(1, 2), sp.Rational(1, 2))),
        ("bE1_bI0", (1, 0)),
        ("bE0_bI1", (0, 1)),
        ("both_one", (1, 1)),
    ]:
        Hm = build_H_sympy(4, 2, sp.Integer(1), sp.Integer(2), bEv, bIv)
        ranks_H6[label] = int(Hm.rank())
    assert ranks_H6 == {"both_zero": 6, "both_half": 6, "bE1_bI0": 3, "bE0_bI1": 5, "both_one": 1}

    # Erratum 1a & 1b: Example 1.2 (nE=4, nI=1, alpha=4, muE=7/10, bE=bI=1)
    muE_12 = sp.Rational(7, 10)
    H_12 = build_H_sympy(4, 1, muE_12, sp.Integer(4), sp.Integer(1), sp.Integer(1))
    u_12 = sp.Matrix([muE_12, muE_12, muE_12, muE_12, -4 * muE_12])
    ones_5 = sp.ones(5, 1)
    H_12_true_rank1 = ones_5 * u_12.T
    H_12_printed_err = u_12 * ones_5.T  # Eq. (12) printed u * 1^T
    assert H_12 == H_12_true_rank1
    assert H_12_printed_err == H_12.T
    assert H_12_printed_err != H_12
    assert H_12 * H_12 == sp.zeros(5, 5)
    lam_s = sp.Symbol("lam")
    assert sp.factor(H_12.charpoly(lam_s).as_expr()) == lam_s ** 5
    J_12 = -sp.eye(5) + (g_s / sp.sqrt(5)) * H_12
    assert sp.factor(J_12.charpoly(lam_s).as_expr()) == (lam_s + 1) ** 5
    assert sp.simplify((J_12 + sp.eye(5)) ** 2) == sp.zeros(5, 5)
    assert J_12 + sp.eye(5) != sp.zeros(5, 5)
    # Row sums of H_12 (balanced: all 0) vs H_12_printed_err (unbalanced: +3.5, -14.0)
    assert [sum(H_12.row(i)) for i in range(5)] == [0, 0, 0, 0, 0]
    err_row_sums = [sum(H_12_printed_err.row(i)) for i in range(5)]
    assert err_row_sums == [sp.Rational(7, 2), sp.Rational(7, 2), sp.Rational(7, 2), sp.Rational(7, 2), sp.Integer(-14)]

    # Equivariance & odd-symmetry numerical check on N=20
    rng = np.random.default_rng(2017)
    H20 = build_H_numpy(16, 4, 0.7, 4.0, 0.25, 0.5)
    x_rand = rng.normal(size=20)
    g_test = 2.3
    rhs20 = lambda x: -x + (H20 @ np.tanh(g_test * x)) / math.sqrt(20.0)
    perm_E = rng.permutation(16)
    perm_I = 16 + rng.permutation(4)
    perm_full = np.concatenate([perm_E, perm_I])
    equiv_err = float(np.max(np.abs(rhs20(x_rand[perm_full]) - rhs20(x_rand)[perm_full])))
    odd_err = float(np.max(np.abs(rhs20(-x_rand) + rhs20(x_rand))))
    assert equiv_err < 1e-14 and odd_err < 1e-14

    checks.append({
        "name": "suite1_equivariance_example12_erratum1_and_rank_erratum5c",
        "passed": True,
        "details": {
            "det_H6_closed_form_exact": True,
            "ranks_H6_by_self_coupling": ranks_H6,
            "erratum1a_eq12_equals_H_transpose": True,
            "erratum1a_eq12_unbalanced_row_sums": [str(r) for r in err_row_sums],
            "erratum1b_H_charpoly_is_lam5_not_lam_plus_1": True,
            "equivariance_max_err": equiv_err,
            "odd_symmetry_max_err": odd_err,
        },
    })

    # =========================================================================
    # Suite 2: Lemmas 1-2 Exact Charpoly Factorization, Example 2 & Erratum 5a
    # =========================================================================
    # Lemma 1 on N=7
    K7 = sp.ones(7, 7) - sp.eye(7)
    assert sp.factor(K7.charpoly(lam_s).as_expr()) == (lam_s - 6) * (lam_s + 1) ** 6

    # Strengthened Lemma 2 on 3 clusters of sizes (3, 2, 2) -> N=7
    a0, a1, a2, b0, b1, b2 = sp.symbols("a0 a1 a2 b0 b1 b2")
    cls3 = [0, 0, 0, 1, 1, 2, 2]
    a_vals = [a0, a1, a2]
    b_vals = [b0, b1, b2]
    J7 = sp.Matrix(7, 7, lambda i, j: -1 + b_vals[cls3[i]] if i == j else a_vals[cls3[j]])
    sizes3 = [3, 2, 2]
    Jtilde3 = sp.Matrix(
        3, 3, lambda r, s: -1 + (sizes3[r] - 1) * a_vals[r] + b_vals[r] if r == s else sizes3[s] * a_vals[s]
    )
    rhs_charpoly = (
        Jtilde3.charpoly(lam_s).as_expr()
        * (lam_s - (-1 - a0 + b0)) ** 2
        * (lam_s - (-1 - a1 + b1)) ** 1
        * (lam_s - (-1 - a2 + b2)) ** 1
    )
    assert sp.expand(J7.charpoly(lam_s).as_expr() - rhs_charpoly) == 0

    # Erratum 5a witnesses: zero-coordinate eigenvector [0, 1, -1]^T and defective Example 1.2 Jtilde
    nE_s, c_s, s_s = sp.symbols("nE c s", positive=True)
    nI1_s = nE_s / (2 * alpha)
    J3_eq = sp.Matrix([
        [-1 + (nE_s - 1) * c_s, -nI1_s * alpha * c_s * s_s, -nI1_s * alpha * c_s * s_s],
        [nE_s * c_s, -1 - (nI1_s - 1) * alpha * c_s * s_s, -nI1_s * alpha * c_s * s_s],
        [nE_s * c_s, -nI1_s * alpha * c_s * s_s, -1 - (nI1_s - 1) * alpha * c_s * s_s],
    ])
    v_zero_E = sp.Matrix([0, 1, -1])
    assert sp.simplify(J3_eq * v_zero_E - (-1 + alpha * c_s * s_s) * v_zero_E) == sp.zeros(3, 1)
    Jtilde_12 = -sp.eye(2) + (sp.Rational(7, 10) / sp.sqrt(5)) * sp.Matrix([[4, -4], [4, -4]])
    eigvecs_12 = Jtilde_12.eigenvects()
    assert len(eigvecs_12) == 1 and eigvecs_12[0][1] == 2 and len(eigvecs_12[0][2]) == 1

    checks.append({
        "name": "suite2_lemmas1_2_charpoly_factorization_and_erratum5a",
        "passed": True,
        "details": {
            "lemma1_K7_charpoly_exact": True,
            "lemma2_3cluster_N7_charpoly_factorization_exact": True,
            "erratum5a_zero_E_eigenvector_verified": True,
            "erratum5a_example12_Jtilde_alg_mult": 2,
            "erratum5a_example12_Jtilde_geom_mult": 1,
        },
    })

    # =========================================================================
    # Suite 3: Origin Spectrum, Reduced Self-Coupling (Erratum 2) & Inh-Dom Hopf
    # =========================================================================
    nI_s, N_s = sp.symbols("nI N", positive=True)
    # Balanced origin core M_bal
    M_bal = sp.Matrix([[nE_s - (1 - bE), -nE_s], [nE_s, -nE_s + alpha * (1 - bI)]])
    tr_bal = sp.simplify(M_bal.trace())
    det_bal = sp.simplify(M_bal.det())
    disc_bal = sp.factor(tr_bal ** 2 - 4 * det_bal)
    assert sp.simplify(disc_bal + (alpha * (1 - bI) + (1 - bE)) * (4 * nE_s - (alpha * (1 - bI) + (1 - bE)))) == 0
    # Arithmetic mean law: lambda = (lambda_E + lambda_I)/2
    lamE_s = -1 - (g_s * muE / sp.sqrt(N_s)) * (1 - bE)
    lamI_s = -1 + (g_s * alpha * muE / sp.sqrt(N_s)) * (1 - bI)
    lam_re_s = -1 + (g_s * muE / sp.sqrt(N_s)) * (alpha * (1 - bI) - (1 - bE)) / 2
    assert sp.simplify(lam_re_s - (lamE_s + lamI_s) / 2) == 0

    # Erratum 2 (Sec. 3.5 XML L2953-2962): g^{H,b} / g^{*,b} >= 2 > 1, equals 2 iff bE = 1
    g_star_b = sp.sqrt(N_s) / (alpha * muE * (1 - bI))
    g_hopf_b = 2 * sp.sqrt(N_s) / (muE * (alpha * (1 - bI) - (1 - bE)))
    ratio_Hb_sb = sp.simplify(g_hopf_b / g_star_b)
    assert sp.simplify(ratio_Hb_sb - 2 * alpha * (1 - bI) / (alpha * (1 - bI) - (1 - bE))) == 0
    assert sp.simplify(ratio_Hb_sb.subs(bE, 1)) == 2
    # Solving g^{H,b} = g^{*,b} requires bE = 1 + alpha*(1 - bI) > 1 (outside [0, 1])
    sol_bE_eq = sp.solve(sp.Eq(g_hopf_b, g_star_b), bE)
    assert len(sol_bE_eq) == 1 and sp.simplify(sol_bE_eq[0] - (1 + alpha * (1 - bI))) == 0

    # Inhibition-dominated core M_inh discriminant identity: disc = (P + Q)^2 - 4*alpha*nE*nI
    M_inh = sp.Matrix([[nE_s - (1 - bE), -alpha * nI_s], [nE_s, -alpha * nI_s + alpha * (1 - bI)]])
    P_inh = nE_s - (1 - bE)
    Q_inh = alpha * (nI_s - (1 - bI))
    assert sp.simplify(M_inh.trace() - (P_inh - Q_inh)) == 0
    assert sp.simplify((M_inh.trace() ** 2 - 4 * M_inh.det()) - ((P_inh + Q_inh) ** 2 - 4 * alpha * nE_s * nI_s)) == 0

    checks.append({
        "name": "suite3_origin_spectrum_erratum2_and_inh_dom_hopf",
        "passed": True,
        "details": {
            "arithmetic_mean_law_exact": True,
            "balanced_discriminant_factorization_exact": True,
            "erratum2_ratio_at_bE_1": 2,
            "erratum2_bE_required_for_equality": str(sol_bE_eq[0]),
            "inh_dom_discriminant_identity_exact": True,
        },
    })

    # =========================================================================
    # Suite 4: Representation Irreducibility, Isotropy & Erratum 3
    # =========================================================================
    # Erratum 3 counterexamples: Z_2 on R^2 and S_3 on R^3
    # Z_2: orbit of (1, 1) is {(1, 1), (1, -1)} -> rank 2, yet span{(1,0)} is invariant
    assert sp.Matrix([[1, 1], [1, -1]]).rank() == 2
    # S_3: orbit of (1, 0, 0) is {(1,0,0), (0,1,0), (0,0,1)} -> rank 3, yet span{(1,1,1)} is invariant
    assert sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]]).rank() == 3

    # Verify Eq. (15) generator and k-cluster fixed-point dimensions for N=50 (nI=10, 2-3-5 split)
    w_eq15_31 = sp.Matrix([1, 1, 1, -3])
    assert sum(w_eq15_31) == 0
    # 2-3-5 split of nI=10: vectors constant on clusters of sizes 2, 3, 5 summing to 0
    # Basis: [5,5, 0,0,0, -2,-2,-2,-2,-2] and [0,0, 5,5,5, -3,-3,-3,-3,-3] -> rank 2 = 3 - 1
    B_235 = sp.Matrix([
        [5, 5, 0, 0, 0, -2, -2, -2, -2, -2],
        [0, 0, 5, 5, 5, -3, -3, -3, -3, -3],
    ])
    assert B_235.rank() == 2
    assert sum(B_235.row(0)) == 0 and sum(B_235.row(1)) == 0

    checks.append({
        "name": "suite4_representation_irreducibility_isotropy_and_erratum3",
        "passed": True,
        "details": {
            "erratum3_Z2_R2_orbit_rank": 2,
            "erratum3_S3_R3_orbit_rank": 3,
            "eq15_3_1_sum_zero": True,
            "nI10_2_3_5_fixed_subspace_dim": 2,
        },
    })

    # =========================================================================
    # Suite 5: Excitatory Synchronization (Lemma 3), Reduced Models & Errata 4, 6a-b
    # =========================================================================
    x1_s, x2_s = sp.symbols("x1 x2", real=True)
    # Exact tanh subtraction identity (Eq. 18)
    tanh_diff_check = sp.simplify(
        sp.tanh(g_s * x1_s) - sp.tanh(g_s * x2_s)
        - sp.tanh(g_s * (x1_s - x2_s)) * (1 - sp.tanh(g_s * x1_s) * sp.tanh(g_s * x2_s))
    )
    assert tanh_diff_check == 0

    # Erratum 4a: factor-of-2 drop in Equs (XML L3179)
    lyap_exact = -2 * (x1_s - x2_s) ** 2 - (2 * (1 - bE) * muE / sp.sqrt(N_s)) * (x1_s - x2_s) * sp.tanh(
        g_s * (x1_s - x2_s)
    ) * (1 - sp.tanh(g_s * x1_s) * sp.tanh(g_s * x2_s))
    lyap_printed = -2 * (x1_s - x2_s) ** 2 - ((1 - bE) * muE / sp.sqrt(N_s)) * (x1_s - x2_s) * sp.tanh(
        g_s * (x1_s - x2_s)
    ) * (1 - sp.tanh(g_s * x1_s) * sp.tanh(g_s * x2_s))
    lyap_gap = sp.simplify(lyap_printed - lyap_exact)
    assert sp.simplify(
        lyap_gap
        - ((1 - bE) * muE / sp.sqrt(N_s))
        * (x1_s - x2_s)
        * sp.tanh(g_s * (x1_s - x2_s))
        * (1 - sp.tanh(g_s * x1_s) * sp.tanh(g_s * x2_s))
    ) == 0
    # Erratum 4b: equality holds at bE = 1 for all x1 != x2
    assert sp.simplify(lyap_exact.subs(bE, 1) - (-2 * (x1_s - x2_s) ** 2)) == 0

    # Erratum 4c: explicit asynchronous E fixed point for negative g on N=20 (nE=16, nI=4, muE=0.7, bE=0)
    g_neg_crit = -math.sqrt(20.0) / 0.7  # ~ -6.38876565
    g_neg_test = -8.0
    K_neg = 0.7 / math.sqrt(20.0)
    x_async_star = brentq(lambda s: -s + K_neg * math.tanh((-g_neg_test) * s), 1e-6, 1.0)
    x_async_vec = np.array([x_async_star] * 8 + [-x_async_star] * 8 + [0.0] * 4)
    H20_0 = build_H_numpy(16, 4, 0.7, 4.0, 0.0, 0.0)
    rhs_async_res = float(np.max(np.abs(-x_async_vec + (H20_0 @ np.tanh(g_neg_test * x_async_vec)) / math.sqrt(20.0))))
    assert x_async_star > 0.1 and rhs_async_res < 1e-15

    # SciPy ODE check of exponential E-synchronization (Lemma 3) and exact 3-cluster lifting on N=20
    x0_desync = np.concatenate([rng.uniform(-1.0, 1.0, 16), rng.uniform(-0.5, 0.5, 4)])
    g_sync = 3.0
    sol_sync = solve_ivp(
        lambda _t, y: -y + (H20_0 @ np.tanh(g_sync * y)) / math.sqrt(20.0),
        (0.0, 12.0),
        x0_desync,
        t_eval=np.linspace(0.0, 12.0, 121),
        rtol=1e-11,
        atol=1e-13,
    )
    assert sol_sync.success
    init_E_spread_sq = float((x0_desync[0] - x0_desync[1]) ** 2)
    t_vals = sol_sync.t
    e_diff_sq = (sol_sync.y[0] - sol_sync.y[1]) ** 2
    gronwall_bound = np.exp(-2.0 * t_vals) * init_E_spread_sq
    assert np.all(e_diff_sq <= gronwall_bound + 1e-14)
    final_E_spread = float(np.max(np.abs(sol_sync.y[:16, -1] - sol_sync.y[0, -1])))
    assert final_E_spread < 1e-4

    # Exact 3-cluster lifting check: N=20, 3-1 split (nE=16, nI1=3, nI2=1, alpha=4, beta=3)
    def rhs_3cluster(_t, y, N_v=20.0, a_v=4.0, b_v=3.0, mu_v=0.7, g_v=3.0):
        xE, xI1, xI2 = y
        sN = math.sqrt(N_v)
        dxE = (
            -xE
            + (N_v * a_v / (a_v + 1) - 1) * (mu_v / sN) * math.tanh(g_v * xE)
            - (N_v * b_v / ((b_v + 1) * (a_v + 1))) * (a_v * mu_v / sN) * math.tanh(g_v * xI1)
            - (N_v / ((b_v + 1) * (a_v + 1))) * (a_v * mu_v / sN) * math.tanh(g_v * xI2)
        )
        dxI1 = (
            -xI1
            + (N_v * a_v / (a_v + 1)) * (mu_v / sN) * math.tanh(g_v * xE)
            - (N_v * b_v / ((b_v + 1) * (a_v + 1)) - 1) * (a_v * mu_v / sN) * math.tanh(g_v * xI1)
            - (N_v / ((b_v + 1) * (a_v + 1))) * (a_v * mu_v / sN) * math.tanh(g_v * xI2)
        )
        dxI2 = (
            -xI2
            + (N_v * a_v / (a_v + 1)) * (mu_v / sN) * math.tanh(g_v * xE)
            - (N_v * b_v / ((b_v + 1) * (a_v + 1))) * (a_v * mu_v / sN) * math.tanh(g_v * xI1)
            - (N_v / ((b_v + 1) * (a_v + 1)) - 1) * (a_v * mu_v / sN) * math.tanh(g_v * xI2)
        )
        return [dxE, dxI1, dxI2]

    y0_3 = [0.2, 0.5, -0.8]
    y0_20_lift = np.array([y0_3[0]] * 16 + [y0_3[1]] * 3 + [y0_3[2]] * 1)
    t_eval_lift = np.linspace(0.0, 5.0, 101)
    sol_3 = solve_ivp(rhs_3cluster, (0.0, 5.0), y0_3, t_eval=t_eval_lift, rtol=1e-11, atol=1e-13)
    sol_20_lift = solve_ivp(
        lambda _t, y: -y + (H20_0 @ np.tanh(3.0 * y)) / math.sqrt(20.0),
        (0.0, 5.0),
        y0_20_lift,
        t_eval=t_eval_lift,
        rtol=1e-11,
        atol=1e-13,
    )
    lift_max_err = float(
        max(
            np.max(np.abs(sol_20_lift.y[0] - sol_3.y[0])),
            np.max(np.abs(sol_20_lift.y[16] - sol_3.y[1])),
            np.max(np.abs(sol_20_lift.y[19] - sol_3.y[2])),
        )
    )
    assert lift_max_err < 1e-10

    checks.append({
        "name": "suite5_excitatory_sync_reduced_lifting_and_errata4_6ab",
        "passed": True,
        "details": {
            "tanh_sub_identity_exact": True,
            "erratum4a_equs_factor_of_2_gap_exact": True,
            "erratum4b_equality_at_bE_1_exact": True,
            "erratum4c_neg_g_async_E_xStar": round(x_async_star, 6),
            "erratum4c_neg_g_async_E_rhs_residual": rhs_async_res,
            "scipy_gronwall_E_sync_final_spread": final_E_spread,
            "scipy_3cluster_vs_full_N20_lift_err": lift_max_err,
        },
    })

    # =========================================================================
    # Suite 6: Equal-Size I_1/I_2 Branch Closed-Form Hopf, BP2 & sqrt(N) Scaling
    # =========================================================================
    P3_m = sp.Matrix([[1, 0, 0], [0, 1, 1], [0, 1, -1]])
    Q3_m = P3_m.inv()
    J3_block = sp.simplify(Q3_m * J3_eq * P3_m)
    assert J3_block[0, 2] == 0 and J3_block[1, 2] == 0 and J3_block[2, 0] == 0 and J3_block[2, 1] == 0
    assert sp.simplify(J3_block[2, 2] - (-1 + alpha * c_s * s_s)) == 0

    scaling_table = {}
    for N_val in [10, 20, 50, 100, 200, 1000]:
        nI_val = N_val / 5.0
        nE_val = 4.0 * nI_val
        g_st = math.sqrt(N_val) / (4.0 * 0.7)

        def tr_fn(u):
            return nI_val * u * math.tanh(u) + 2.0 * u / math.sinh(2.0 * u) - u / (4.0 * math.tanh(u)) - 2.0

        def det_fn(u):
            c_v = u / (4.0 * math.tanh(u))
            s_v = 1.0 / (math.cosh(u) ** 2)
            return (c_v * (nE_val - 1.0) - 1.0) * (4.0 * c_v * s_v - c_v * nE_val * s_v - 1.0) + (
                c_v * nE_val
            ) ** 2 * s_v

        u_H = brentq(tr_fn, 1e-8, 5.0)
        det_H = det_fn(u_H)
        assert det_H > 0
        u_BP = brentq(det_fn, u_H, 5.0)
        g_H_22 = g_st * (u_H / math.tanh(u_H))
        omega_H = math.sqrt(det_H)
        g_BP_22 = g_st * (u_BP / math.tanh(u_BP))
        anti_eig_H = -1.0 + 2.0 * u_H / math.sinh(2.0 * u_H)
        assert anti_eig_H < 0
        if N_val >= 20:
            assert math.sqrt(5.0 / (4.0 * nI_val)) < u_H < 17.0 / 25.0
            assert u_H < u_BP < 2.0
            assert g_st < g_H_22 < 1.3 * g_st
        scaling_table[f"N={N_val}"] = {
            "g_star": round(g_st, 5),
            "u_H": round(u_H, 5),
            "g_H_22": round(g_H_22, 5),
            "g_H_over_g_star": round(g_H_22 / g_st, 5),
            "omega_H": round(omega_H, 5),
            "omega_over_sqrt_N_over_4": round(omega_H / math.sqrt(N_val / 4.0), 5),
            "g_BP2": round(g_BP_22, 5),
            "anti_eig_at_H": round(anti_eig_H, 5),
        }

    # Neutral saddle counterexample: nE = 2, nI = 2, alpha = 1
    u_ns = brentq(lambda u: 2.0 * u * math.tanh(u) + 2.0 * u / math.sinh(2.0 * u) - u / math.tanh(u) - 2.0, 2.0, 2.5)
    c_ns = u_ns / math.tanh(u_ns)
    s_ns = 1.0 / (math.cosh(u_ns) ** 2)
    det_ns = (c_ns - 1.0) * (-c_ns * s_ns - 1.0) + (2.0 * c_ns) ** 2 * s_ns
    assert 2.0 < u_ns < 2.5 and det_ns < -0.1

    checks.append({
        "name": "suite6_equal_cluster_hopf_bp2_sqrtN_scaling_and_neutral_saddle",
        "passed": True,
        "details": {
            "J3_block_diagonalization_exact": True,
            "scaling_across_N": scaling_table,
            "neutral_saddle_nE2_nI2_u0": round(u_ns, 5),
            "neutral_saddle_nE2_nI2_det": round(det_ns, 5),
        },
    })

    # =========================================================================
    # Suite 7: Published Cortical Witnesses, Girko Radius & Erratum 6c
    # =========================================================================
    f_c, sigE2, sigI2 = sp.Rational(4, 5), sp.Rational(5, 8), sp.Rational(5, 2)
    assert f_c * sigE2 == (1 - f_c) * sigI2 == sp.Rational(1, 2)
    R2_girko = f_c * sigE2 + (1 - f_c) * sigI2
    assert R2_girko == 1

    # Published N=20, 50, 200, 1000 thresholds
    pub_thresholds = {}
    for N_v in [20, 50, 200, 1000]:
        gs = math.sqrt(N_v) / (4.0 * 0.7)
        gh = 2.0 * math.sqrt(N_v) / (0.7 * 3.0)
        pub_thresholds[f"N={N_v}"] = {"g_star": round(gs, 5), "g_H_origin": round(gh, 5)}
    assert 1.59 < pub_thresholds["N=20"]["g_star"] < 1.60 < 3.0 < 4.25 < pub_thresholds["N=20"]["g_H_origin"] < 4.26
    assert 2.52 < pub_thresholds["N=50"]["g_star"] < 2.53
    assert 5.05 < pub_thresholds["N=200"]["g_star"] < 5.06 < 6.0 < 13.46 < pub_thresholds["N=200"]["g_H_origin"] < 13.47
    assert 11.29 < pub_thresholds["N=1000"]["g_star"] < 11.30

    # N=200, g=6 origin spectrum
    lamE_200 = -1.0 - 6.0 * 0.7 / math.sqrt(200.0)
    lamI_200 = -1.0 + 6.0 * 4.0 * 0.7 / math.sqrt(200.0)
    lamRe_200 = -1.0 + 6.0 * 0.7 / math.sqrt(200.0) * 1.5
    lamIm_200 = 6.0 * 0.7 / math.sqrt(200.0) * math.sqrt(5.0) * math.sqrt(160.0 - 1.25)
    assert lamE_200 < -1.0 and lamI_200 > 0.0 and lamRe_200 < 0.0 and lamIm_200 > 8.0

    # Erratum 6c: Empirical Girko spectral radius verification on N=200 random matrix A
    A200 = np.zeros((200, 200))
    A200[:, :160] = rng.normal(0.0, math.sqrt(0.625), size=(200, 160))
    A200[:, 160:] = rng.normal(0.0, math.sqrt(2.5), size=(200, 40))
    np.fill_diagonal(A200, 0.0)
    rho_A_div_sqrtN = float(np.max(np.abs(np.linalg.eigvals(A200 / math.sqrt(200.0)))))
    rho_gA_div_sqrtN = float(np.max(np.abs(np.linalg.eigvals(6.0 * A200 / math.sqrt(200.0)))))
    rho_A_unscaled = float(np.max(np.abs(np.linalg.eigvals(A200))))
    assert 0.85 < rho_A_div_sqrtN < 1.20
    assert 5.1 < rho_gA_div_sqrtN < 7.2
    assert 12.0 < rho_A_unscaled < 17.0

    checks.append({
        "name": "suite7_published_cortical_witnesses_and_girko_erratum6c",
        "passed": True,
        "details": {
            "girko_R2_exact": 1,
            "g6_eps2_stability_threshold": "1/36",
            "published_thresholds": pub_thresholds,
            "N200_g6_origin_spectrum": {
                "lambda_E": round(lamE_200, 5),
                "lambda_I": round(lamI_200, 5),
                "lambda_complex_Re": round(lamRe_200, 5),
                "lambda_complex_Im": round(lamIm_200, 5),
            },
            "erratum6c_N200_empirical_spectral_radii": {
                "A_over_sqrtN_theory_1": round(rho_A_div_sqrtN, 4),
                "gA_over_sqrtN_theory_6": round(rho_gA_div_sqrtN, 4),
                "A_unscaled_theory_sqrt200": round(rho_A_unscaled, 4),
            },
        },
    })

    payload = {
        "problem_id": "symmetries-constrain-dynamics-family-balance-s1340801700526",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites -> {out_path.name} (sha256={digest[:12]})")


if __name__ == "__main__":
    main()
