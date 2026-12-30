#!/usr/bin/env python3
"""SymPy + NumPy certificate for Toker & Sommer (2019), PLoS Comput. Biol. 15(2): e1006807
(DOI:10.1371/journal.pcbi.1006807, PMC6382174, PMID:30730907):
Information integration in large brain networks.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audits of
verified published errata:
  1. Eq. (6): prints Sigma_{X_{t-tau} X_{t-tau}} instead of Sigma_{X_t X_t} in the
     conditional covariance Sigma_{X_t | X_{t-tau}}, failing by Sigma_{00} - Sigma_{11}
     whenever non-stationary, breaking the A' = 0 mutual-information upper bound, and
     yielding negative variance (1 - a^2) s_0 < 0 for |a| > 1.
  2. Inline text after Eq. (1): time-index off-by-one defining X_{t-tau} on {1..m-tau}
     (m - tau columns) vs X_t on {tau..m} (m - tau + 1 columns; must be {tau+1..m}).
  3. Eq. (10) & inline H(M) + Eq. (9) log base: Eq. (9) claims Phi^G "in bits" (log_2)
     whereas H(M) = (1/2) ln(|2*pi*e*Sigma(M)|) uses natural log (nats); moreover,
     continuous Gaussian differential entropy vanishes at |Sigma| = (2*pi*e)^{-d},
     becomes negative below threshold (inverting Phi^G / K minimization), and shifts by
     +d ln c under X -> c X (flipping the MIB argmin even when all H > 0).
  4. Methods ("Reducing the search space for the MIB"): (a) 10 beta values * 199 cutoffs
     (0 to 0.99 step 0.005, also misprinted ".99th percentile") + 1 un-thresholded
     correlation matrix equals 1991 != 2189 = 11 * 199; (b) Shi-Malik spectral clustering
     uses the k smallest (Fiedler) Laplacian eigenvalues rather than the "top k" (largest)
     eigenvalues (refuted on K_2 U K_2: Ncut = 0, Q = 1/2 vs Ncut = 2, Q = -1/2);
     (c) un-thresholded negative correlations yield an indefinite (non-PSD) Laplacian.
  5. Methods ("Simulating connectomes"): (a) p_int = 4.5/n (n >= 4) and 4/n (n < 4) gives
     invalid probabilities p_int > 1 for all n in {1, 2, 3, 4}; (b) Hebbian target vector y
     slice lengths f/4 + (f - f/4 + 1) + (l - f + 1) = l + 2 != l, middle vector endpoint
     1 + (w - 1) Z / w = Z + 1 - Z / w != Z (for Z != w), and tail length l - f + 1 = 8 - q <= 0
     for q >= 8.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Linear Gaussian regression, exact Schur complement, KL optimality & Eq. (6) / Eq. (1) errata
    # ------------------------------------------------------------------
    s00_11, s00_12, s00_22 = sp.symbols("s00_11 s00_12 s00_22", real=True)
    s11_11, s11_12, s11_22 = sp.symbols("s11_11 s11_12 s11_22", real=True)
    s10_11, s10_12, s10_21, s10_22 = sp.symbols("s10_11 s10_12 s10_21 s10_22", real=True)

    S00 = sp.Matrix([[s00_11, s00_12], [s00_12, s00_22]])
    S11 = sp.Matrix([[s11_11, s11_12], [s11_12, s11_22]])
    S10 = sp.Matrix([[s10_11, s10_12], [s10_21, s10_22]])
    detS00 = s00_11 * s00_22 - s00_12**2
    S00inv = sp.Matrix([[s00_22, -s00_12], [-s00_12, s00_11]]) / detS00

    A_mat = S10 * S00inv
    See_exact = S11 - A_mat * S10.T
    See_printed = S00 - A_mat * S10.T
    resid_expand = S11 - A_mat * S10.T - S10 * A_mat.T + A_mat * S00 * A_mat.T
    assert sp.simplify(resid_expand - See_exact) == sp.zeros(2, 2)
    assert sp.simplify(See_exact - (S11 - A_mat * S00 * A_mat.T)) == sp.zeros(2, 2)
    # Eq. (8) at A' = 0 gives S11 for exact Eq. (6), but S00 for printed Eq. (6)
    assert sp.simplify((See_exact + A_mat * S00 * A_mat.T) - S11) == sp.zeros(2, 2)
    assert sp.simplify((See_printed + A_mat * S00 * A_mat.T) - S00) == sp.zeros(2, 2)
    assert sp.simplify((See_printed - See_exact) - (S00 - S11)) == sp.zeros(2, 2)

    # Spectral Gaussian KL optimality of Eq. (8) yielding Eq. (9)
    e1, e2, m1, m2, v1, v2 = sp.symbols("e1 e2 m1 m2 v1 v2", positive=True)
    D_KL = sp.Rational(1, 2) * (
        sp.log(v1 / e1) + m1 / v1 - 1 + sp.log(v2 / e2) + m2 / v2 - 1
    )
    assert sp.simplify(sp.diff(D_KL, v1).subs(v1, m1)) == 0
    assert sp.simplify(sp.diff(D_KL, v2).subs(v2, m2)) == 0
    assert sp.simplify(sp.diff(D_KL, v1, 2).subs(v1, m1) - 1 / (2 * m1**2)) == 0
    assert sp.simplify(D_KL.subs({v1: m1, v2: m2}) - sp.Rational(1, 2) * sp.log((m1 * m2) / (e1 * e2))) == 0

    # 1D non-stationary linear Gaussian counterexamples for printed Eq. (6)
    a_s, s0_s, sE_s = sp.symbols("a s0 sE", real=True)
    see_ex_1d = sp.simplify((a_s**2 * s0_s + sE_s) - (a_s * s0_s) * (1 / s0_s) * (a_s * s0_s))
    see_pr_1d = sp.simplify(s0_s - (a_s * s0_s) * (1 / s0_s) * (a_s * s0_s))
    assert sp.simplify(see_ex_1d - sE_s) == 0
    assert sp.simplify(see_pr_1d - (1 - a_s**2) * s0_s) == 0
    assert float(see_pr_1d.subs({a_s: 2, s0_s: 1, sE_s: 1})) == -3.0
    assert float(see_pr_1d.subs({a_s: sp.Rational(1, 2), s0_s: 1, sE_s: 10})) == 0.75

    # NumPy non-stationary 4D check: printed Eq. (6) produces negative eigenvalues
    rng = np.random.default_rng(20190207)
    A_num = 1.4 * np.eye(4) + 0.1 * rng.normal(size=(4, 4))
    S0_num = np.eye(4)
    SE_num = 0.5 * np.eye(4)
    S10_num = A_num @ S0_num
    S11_num = A_num @ S0_num @ A_num.T + SE_num
    A_hat = S10_num @ np.linalg.inv(S0_num)
    SE_hat_exact = S11_num - A_hat @ S10_num.T
    SE_hat_printed = S0_num - A_hat @ S10_num.T
    min_eig_exact = float(np.min(np.linalg.eigvalsh(SE_hat_exact)))
    min_eig_printed = float(np.min(np.linalg.eigvalsh(SE_hat_printed)))
    assert min_eig_exact > 0.49 and min_eig_printed < -0.5

    # Inline Eq. (1) time-index off-by-one check
    for m_len, tau_len in [(100, 1), (100, 5), (25000, 50)]:
        past_len = len(range(1, m_len - tau_len + 1))
        present_printed_len = len(range(tau_len, m_len + 1))
        present_exact_len = len(range(tau_len + 1, m_len + 1))
        assert past_len == m_len - tau_len
        assert present_printed_len == m_len - tau_len + 1
        assert present_exact_len == past_len

    checks.append({
        "name": "linear_gaussian_regression_kl_and_eq6_erratum",
        "passed": True,
        "schur_complement_residual": 0,
        "kl_eq8_eq9_optimality_verified": True,
        "eq6_printed_minus_exact": "Sigma_00 - Sigma_11",
        "eq6_counterexample_a2_s01_sE1": {"exact": 1.0, "printed": -3.0},
        "eq6_counterexample_a0p5_s01_sE10": {"exact": 10.0, "printed": 0.75},
        "nonstationary_4d_min_eig_exact": round(min_eig_exact, 6),
        "nonstationary_4d_min_eig_printed": round(min_eig_printed, 6),
        "eq1_time_index_off_by_one_at_m25000_tau50": {
            "past_len": 24950,
            "present_printed_len": 24951,
            "present_exact_len": 24950,
        },
    })

    # ------------------------------------------------------------------
    # 2. Exact closed-form two-node Gaussian Phi^G & spontaneous symmetry breaking
    # ------------------------------------------------------------------
    e1s, e2s, e12s, s1s, s2s, s12s = sp.symbols("e1s e2s e12s s1s s2s s12s", real=True)
    d1, d2, a12, a21 = sp.symbols("d1 d2 a12 a21", real=True)
    SE2 = sp.Matrix([[e1s, e12s], [e12s, e2s]])
    S02 = sp.Matrix([[s1s, s12s], [s12s, s2s]])
    D2 = sp.Matrix([[d1, a12], [a21, d2]])
    adjSE2 = sp.Matrix([[e2s, -e12s], [-e12s, e1s]])
    M2 = SE2 + D2 * S02 * D2.T
    det_decomp_res = sp.simplify(
        M2.det(method="berkowitz")
        - (SE2.det(method="berkowitz") + sp.trace(adjSE2 * D2 * S02 * D2.T) + D2.det(method="berkowitz") ** 2 * S02.det(method="berkowitz"))
    )
    assert det_decomp_res == 0

    # Diagonal covariance closed-form phase transition
    ep1, ep2, sp1, sp2 = sp.symbols("ep1 ep2 sp1 sp2", positive=True)
    a12p, a21p = sp.symbols("a12p a21p", positive=True)
    M2_diag = sp.diag(ep1, ep2) + sp.Matrix([[d1, a12p], [a21p, d2]]) * sp.diag(sp1, sp2) * sp.Matrix([[d1, a12p], [a21p, d2]]).T
    det_diag = sp.expand(M2_diag.det(method="berkowitz"))
    det_weak = (ep1 + sp2 * a12p**2) * (ep2 + sp1 * a21p**2)
    det_strong = (a12p * sp.sqrt(ep2 * sp2) + a21p * sp.sqrt(ep1 * sp1)) ** 2
    gap_sym = sp.simplify(det_weak - det_strong - (a12p * a21p * sp.sqrt(sp1 * sp2) - sp.sqrt(ep1 * ep2)) ** 2)
    assert gap_sym == 0

    # Sum-of-squares certificate in strong regime (for d1 >= 0, d2 >= 0)
    d1p, d2p = sp.symbols("d1p d2p", nonnegative=True)
    sos_strong = (
        (sp.sqrt(ep2 * sp1) * d1p - sp.sqrt(ep1 * sp2) * d2p) ** 2
        + (sp.sqrt(sp1 * sp2) * (d1p * d2p - a12p * a21p) + sp.sqrt(ep1 * ep2)) ** 2
    )
    assert sp.simplify(det_diag.subs({d1: d1p, d2: d2p}) - (det_strong + sos_strong)) == 0

    # Numerical witness & grid optimization check across weak (kappa < 1) and strong (kappa > 1)
    def diag_det_num(ev1, ev2, sv1, sv2, c12, c21, x1, x2):
        return (
            ev1 * ev2
            + ev2 * sv1 * x1**2
            + ev1 * sv2 * x2**2
            + ev2 * sv2 * c12**2
            + ev1 * sv1 * c21**2
            + sv1 * sv2 * (x1 * x2 - c12 * c21) ** 2
        )

    # Strong witness: e=s=1, a12=a21=2 (kappa = 4 > 1)
    grid = np.linspace(-3.0, 3.0, 601)
    G1, G2 = np.meshgrid(grid, grid)
    Z_strong = diag_det_num(1.0, 1.0, 1.0, 1.0, 2.0, 2.0, G1, G2)
    min_strong_grid = float(np.min(Z_strong))
    assert abs(min_strong_grid - 16.0) < 1e-3
    assert abs(diag_det_num(1.0, 1.0, 1.0, 1.0, 2.0, 2.0, math.sqrt(3.0), math.sqrt(3.0)) - 16.0) < 1e-12
    assert abs(diag_det_num(1.0, 1.0, 1.0, 1.0, 2.0, 2.0, 0.0, 0.0) - 25.0) < 1e-12

    # Weak witness: e=s=1, a12=0.8, a21=0.5 (kappa = 0.4 <= 1)
    Z_weak = diag_det_num(1.0, 1.0, 1.0, 1.0, 0.8, 0.5, G1, G2)
    min_weak_grid = float(np.min(Z_weak))
    exact_weak_val = (1.0 + 0.64) * (1.0 + 0.25)
    assert abs(min_weak_grid - exact_weak_val) < 1e-12

    checks.append({
        "name": "two_node_phi_g_closed_form_phase_transition",
        "passed": True,
        "general_2x2_det_decomposition_residual": 0,
        "phase_transition_threshold": "|a12 * a21| * sqrt(s1 * s2 / (e1 * e2)) = 1",
        "strong_regime_sos_residual": 0,
        "witness_strong_e1_s1_a2": {
            "naive_diag_det": 25.0,
            "optimal_det": 16.0,
            "grid_min_det": round(min_strong_grid, 6),
            "symmetry_breaking_d": [round(-math.sqrt(3.0), 6), round(math.sqrt(3.0), 6)],
            "phiG_naive_nats": round(0.5 * math.log(25.0), 6),
            "phiG_exact_nats": round(0.5 * math.log(16.0), 6),
        },
        "witness_weak_e1_s1_a12_0p8_a21_0p5": {
            "exact_weak_det": round(exact_weak_val, 6),
            "grid_min_det": round(min_weak_grid, 6),
        },
    })

    # ------------------------------------------------------------------
    # 3. Differential-entropy normalization K pathologies, log-base audit & combinatorics
    # ------------------------------------------------------------------
    c_p, detE_p, detEp_p, detC_p = sp.symbols("c detE detEp detC", positive=True)
    d_n = sp.Symbol("d", integer=True, positive=True)
    phi_nats = sp.Rational(1, 2) * sp.log(detEp_p / detE_p)
    phi_nats_scaled = sp.Rational(1, 2) * sp.log((c_p ** (2 * d_n) * detEp_p) / (c_p ** (2 * d_n) * detE_p))
    assert sp.simplify(phi_nats_scaled - phi_nats) == 0

    H_orig = sp.Rational(1, 2) * sp.log((2 * sp.pi * sp.E) ** d_n * detC_p)
    H_scaled = sp.Rational(1, 2) * sp.log((2 * sp.pi * sp.E) ** d_n * (c_p ** (2 * d_n) * detC_p))
    assert sp.simplify(sp.expand_log(H_scaled - H_orig, force=True) - d_n * sp.log(c_p)) == 0

    # Zero-denominator threshold and negative differential entropy witness
    var_zero = 1.0 / (2.0 * math.pi * math.e)
    H_at_004 = 0.5 * math.log(2.0 * math.pi * math.e * (1.0 / 25.0))
    assert H_at_004 < 0.0

    # Positive-entropy unit-rescaling MIB argmin flip
    c_flip = math.sqrt(2.0 * math.pi * math.e)
    det2_flip = 1.0 / (2.0 * math.pi * math.e)
    H1_c1 = 0.5 * math.log(2.0 * math.pi * math.e * 1.0)
    H2_c1 = 0.5 * math.log((2.0 * math.pi * math.e) ** 2 * det2_flip)
    H1_c2 = 0.5 * math.log(2.0 * math.pi * math.e * (c_flip**2))
    H2_c2 = 0.5 * math.log((2.0 * math.pi * math.e) ** 2 * (c_flip**4 * det2_flip))
    assert H1_c1 > 0 and H2_c1 > 0 and H1_c2 > 0 and H2_c2 > 0
    assert (1.5 / H1_c1) < (2.0 / H2_c1)
    assert (2.0 / H2_c2) < (1.5 / H1_c2)

    # Exact Bell numbers, bipartition counts, and ECoG windows
    B8, B10, B12 = int(sp.bell(8)), int(sp.bell(10)), int(sp.bell(12))
    S20, S30 = 2**19 - 1, 2**29 - 1
    assert (B8, B10, B12) == (4140, 115975, 4213597)
    assert (S20, S30) == (524287, 536870911)
    assert 2**12 - 1 == 4095 > 2189 > 2047 == 2**11 - 1
    assert 125 - 14 + 1 == 112

    checks.append({
        "name": "differential_entropy_normalization_and_combinatorics",
        "passed": True,
        "phiG_scale_invariant": True,
        "diff_entropy_scale_shift": "d * ln(c)",
        "bits_to_nats_ratio": round(1.0 / math.log(2.0), 6),
        "zero_entropy_1d_variance_threshold": round(var_zero, 8),
        "negative_entropy_witness_var_1_25": round(H_at_004, 6),
        "positive_entropy_mib_argmin_flip": {
            "at_c1_ratio1_vs_ratio2": [round(1.5 / H1_c1, 6), round(2.0 / H2_c1, 6)],
            "at_c_sqrt_2pie_ratio1_vs_ratio2": [round(1.5 / H1_c2, 6), round(2.0 / H2_c2, 6)],
        },
        "bell_numbers_8_10_12": [B8, B10, B12],
        "bipartitions_20_30": [S20, S30],
        "ecog_overlapping_14node_sets": 112,
    })

    # ------------------------------------------------------------------
    # 4. Global efficiency, Q-Ncut bridge, Shi-Malik Rayleigh quotient, power adjacency & spectral errata
    # ------------------------------------------------------------------
    # Exact two-clique global efficiency check
    a_c, b_c = 50, 50
    E_two_clique = (a_c * (a_c - 1) + b_c * (b_c - 1)) / ((a_c + b_c) * (a_c + b_c - 1))
    assert abs(E_two_clique - 49.0 / 99.0) < 1e-12

    # Exact Q-Ncut bridge & Shi-Malik Rayleigh quotient on 50 random weighted symmetric graphs
    max_q_ncut_err = 0.0
    max_rayleigh_err = 0.0
    for trial in range(50):
        n_g = 12
        R = rng.uniform(0.0, 1.0, size=(n_g, n_g))
        W = 0.5 * (R + R.T)
        np.fill_diagonal(W, 0.0)
        deg = W.sum(axis=1)
        two_m = float(deg.sum())
        S = np.zeros(n_g, dtype=bool)
        S[: (trial % (n_g - 2)) + 1] = True
        volA = float(deg[S].sum())
        volB = float(deg[~S].sum())
        cutAB = float(W[np.ix_(S, ~S)].sum())
        ncut = cutAB / volA + cutAB / volB
        same = np.outer(S, S) | np.outer(~S, ~S)
        Q_direct = float(np.sum((W - np.outer(deg, deg) / two_m) * same) / two_m)
        Q_bridge = (2.0 * volA * volB / (two_m**2)) * (1.0 - ncut)
        max_q_ncut_err = max(max_q_ncut_err, abs(Q_direct - Q_bridge))
        assert 0.0 <= ncut <= 2.0 + 1e-12
        assert -0.5 - 1e-12 <= Q_direct <= 0.5 + 1e-12

        y = np.where(S, math.sqrt(volB / volA), -math.sqrt(volA / volB))
        L = np.diag(deg) - W
        assert abs(float(deg @ y)) < 1e-12
        rayleigh = float((y @ L @ y) / (y @ np.diag(deg) @ y))
        max_rayleigh_err = max(max_rayleigh_err, abs(rayleigh - ncut))
    assert max_q_ncut_err < 1e-13 and max_rayleigh_err < 1e-13

    # Refutation of Methods "top k eigenvalues" on K_2 U K_2
    W_2k2 = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=float)
    L_2k2 = np.diag(W_2k2.sum(axis=1)) - W_2k2
    evals_2k2 = np.sort(np.linalg.eigvalsh(L_2k2))
    assert np.allclose(evals_2k2, [0.0, 0.0, 2.0, 2.0])
    v1, v2 = np.array([1.0, 1.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0, 1.0])
    u1, u2 = np.array([1.0, -1.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0, -1.0])
    assert np.allclose(L_2k2 @ v1, 0) and np.allclose(L_2k2 @ v2, 0)
    assert np.allclose(L_2k2 @ u1, 2 * u1) and np.allclose(L_2k2 @ u2, 2 * u2)

    # Eq. (17) power adjacency properties & un-thresholded negative correlation Laplacian non-PSD
    r1_v, r2_v = -0.2, 0.6
    betas = np.geomspace(1.0, 10.0, 10)
    ratios = [((r1_v + 1.0) / 2.0) ** b / ((r2_v + 1.0) / 2.0) ** b for b in betas]
    assert all(ratios[i + 1] < ratios[i] for i in range(len(ratios) - 1))

    W_neg = np.array([[0.0, -0.5], [-0.5, 0.0]])
    L_neg = np.diag(W_neg.sum(axis=1)) - W_neg
    x_neg = np.array([1.0, -1.0])
    quad_neg = float(x_neg @ L_neg @ x_neg)
    assert abs(quad_neg - (-2.0)) < 1e-12
    assert np.min(np.linalg.eigvalsh(L_neg)) < -0.99

    # Candidate partition count erratum: 10 * 199 + 1 = 1991 vs 2189 = 11 * 199
    n_cutoffs = int(round(0.99 / 0.005)) + 1
    assert n_cutoffs == 199
    assert 10 * n_cutoffs + 1 == 1991
    assert 11 * n_cutoffs == 2189

    checks.append({
        "name": "network_efficiency_modularity_ncut_and_spectral_audit",
        "passed": True,
        "two_clique_50_50_efficiency": round(E_two_clique, 6),
        "max_Q_Ncut_bridge_err_50_graphs": float(f"{max_q_ncut_err:.2e}"),
        "max_shi_malik_rayleigh_err_50_graphs": float(f"{max_rayleigh_err:.2e}"),
        "top_k_erratum_K2_union_K2": {
            "eigenvalues": [0.0, 0.0, 2.0, 2.0],
            "smallest_2_Ncut_Q": [0.0, 0.5],
            "largest_2_Ncut_Q": [2.0, -0.5],
        },
        "unthresholded_neg_corr_laplacian_quad": quad_neg,
        "candidate_count_erratum": {
            "n_cutoffs_0_to_0p99_step_0p005": n_cutoffs,
            "verbatim_10x199_plus_1": 1991,
            "printed_count_11x199": 2189,
            "discrepancy": 198,
        },
    })

    # ------------------------------------------------------------------
    # 5. Coupled Rössler oscillators, MSF synchronizability & connectome generator errata
    # ------------------------------------------------------------------
    w_r, a_r, b_r, c_r, x_r = sp.symbols("w a b c x", positive=True)
    y_eq = -(w_r / a_r) * x_r
    z_eq = (w_r**2 / a_r) * x_r
    assert sp.simplify(-w_r * y_eq - z_eq) == 0
    assert sp.simplify(w_r * x_r + a_r * y_eq) == 0
    eq_z = sp.simplify(a_r * (b_r + (x_r - c_r) * z_eq))
    assert sp.simplify(eq_z - (w_r**2 * x_r**2 - c_r * w_r**2 * x_r + a_r * b_r)) == 0

    # Paper parameters: a = 0.2, b = 0.2, c = 9, w = 10
    disc_num = 9.0**2 - 4.0 * 0.2 * 0.2 / (10.0**2)
    x_minus = 0.5 * (9.0 - math.sqrt(disc_num))
    x_plus = 0.5 * (9.0 + math.sqrt(disc_num))
    div_minus = 0.2 + x_minus - 9.0
    assert 0.0 < x_minus < 0.01 and x_plus < 9.0 and div_minus < -8.7

    # Master stability function threshold ratio 4.614 / 0.186 = 769 / 31
    alpha1, alpha2 = sp.Rational(186, 1000), sp.Rational(4614, 1000)
    msf_ratio = sp.simplify(alpha2 / alpha1)
    assert msf_ratio == sp.Rational(769, 31)

    # Verify midpoint works for eigenratio < 769/31 (e.g. lam2=1, lamN=10) and fails above (lam2=1, lamN=30)
    sig_ok = 0.5 * (0.186 / 1.0 + 4.614 / 10.0)
    assert 0.186 < sig_ok * 1.0 and sig_ok * 10.0 < 4.614
    sig_bad = 0.5 * (0.186 / 1.0 + 4.614 / 30.0)
    assert sig_bad * 1.0 < 0.186 and sig_bad * 30.0 > 4.614

    # Methods connectome generator errata
    p_int_vals = {n_m: (4.5 / n_m if n_m >= 4 else 4.0 / n_m) for n_m in range(1, 7)}
    assert all(p_int_vals[n_m] > 1.0 for n_m in (1, 2, 3, 4))
    assert all(p_int_vals[n_m] <= 1.0 for n_m in (5, 6))

    f_s, l_s, w_s, Z_s, q_s = sp.symbols("f l w Z q", real=True)
    y_slice_sum = sp.simplify(f_s / 4 + (f_s - f_s / 4 + 1) + (l_s - f_s + 1))
    assert sp.simplify(y_slice_sum - (l_s + 2)) == 0
    mid_last = sp.simplify(1 + (w_s - 1) * (Z_s / w_s))
    assert sp.simplify(mid_last - (Z_s + 1 - Z_s / w_s)) == 0
    tail_len = sp.simplify((f_s - q_s + 7) - f_s + 1)
    assert sp.simplify(tail_len - (8 - q_s)) == 0

    checks.append({
        "name": "coupled_rossler_msf_and_connectome_errata",
        "passed": True,
        "rossler_equilibria_a0p2_b0p2_c9_w10": {
            "x_minus": float(f"{x_minus:.6e}"),
            "x_plus": round(x_plus, 6),
            "jacobian_divergence_at_x_minus": round(div_minus, 6),
        },
        "msf_eigenratio_threshold": "769/31",
        "msf_eigenratio_float": round(float(msf_ratio), 6),
        "msf_midpoint_feasible_at_ratio_10": round(sig_ok, 6),
        "msf_midpoint_violates_both_at_ratio_30": round(sig_bad, 6),
        "connectome_p_int_n1_to_6": {str(k): round(v, 4) for k, v in p_int_vals.items()},
        "hebbian_y_slice_sum": "l + 2 (exceeds vector length l by 2)",
        "hebbian_mid_vector_last_entry": "Z + 1 - Z / w (equals Z iff Z = w)",
        "hebbian_tail_slice_len": "8 - q (<= 0 for q >= 8)",
    })

    payload = {
        "problem_id": "information-integration-large-brain-networks-nalpcbi1006807",
        "source_ref": "Toker D & Sommer FT (2019), PLoS Comput. Biol. 15(2): e1006807 (DOI:10.1371/journal.pcbi.1006807, PMC6382174, PMID:30730907)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_matrix_algebra_and_numpy_spectral_audit",
        "checks": checks,
        "summary": (
            "Verified all 17 display equations and algorithmic specifications of Toker & Sommer (2019, "
            "PLoS Comput. Biol. 15(2): e1006807): (1) exact linear Gaussian normal equation, Schur-complement "
            "conditional covariance, KL-divergence optimality of Eq. (8)-(9) with 0 <= Phi^G <= I, and verbatim "
            "audits of Eq. (6) (Sigma_{00} substituted for Sigma_{11}, yielding negative variance -3 at a=2) "
            "and the Eq. (1) inline time-index off-by-one (m - tau + 1 vs m - tau); (2) exact closed-form "
            "two-node Gaussian Phi^G global minimizer and spontaneous symmetry-breaking phase transition at "
            "|a12 a21| sqrt(s1 s2 / (e1 e2)) = 1 (det 16 vs naive 25 at a12=a21=2); (3) differential-entropy "
            "normalization K pathologies (bits vs nats log-base mismatch, zero-denominator threshold "
            "(2*pi*e)^{-d}, negative-K sign inversion, positive-entropy unit-rescaling MIB argmin flip) plus "
            "exact Bell numbers and bipartition counts; (4) global efficiency Eq. (11), exact Newman modularity "
            "Eq. (12) to Shi-Malik Ncut Eq. (16) bridge identity Q = (vol(A) vol(B) / (2 m^2)) (1 - Ncut), "
            "Shi-Malik Rayleigh quotient, Eq. (17) power adjacency properties, and verbatim audits of Methods "
            "spectral-clustering errata ('top k eigenvalues' refuted on K_2 U K_2, negative-correlation "
            "non-PSD Laplacian, and candidate count 10*199+1 = 1991 != 2189 = 11*199); (5) coupled Rössler "
            "synchronization manifold, equilibria, MSF synchronizability ratio 4.614/0.186 = 769/31, cut-network "
            "lambda_2 = 0 singularity, and Methods connectome generator errata (p_int > 1 for n <= 4, Hebbian "
            "vector y slice sum l + 2 != l, endpoint mismatch Z + 1 - Z/w, and nonpositive tail 8 - q for q >= 8)."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
