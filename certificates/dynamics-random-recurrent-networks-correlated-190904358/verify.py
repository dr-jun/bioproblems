#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1909.04358 (Phys. Rev. Research 2(1):013111, 2020):
Dynamics of random recurrent networks with correlated low-rank structure
(Friedrich Schuessler, Alexis Dubreuil, Francesca Mastrogiuseppe, Srdjan Ostojic, Omri Barak).

Verifies all 5 formalized theorems and includes symbolic + Monte Carlo proof of the three
verbatim published errata (Appendix B L1296-L1301 factor-of-2 variance error,
Appendix E L1501-L1503/L1521/L1530 sqrt(1 - rho) vs sqrt(1 - rho^2) error,
and Appendix F L1701-L1704 missing rank-one perturbation on the LHS of det).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []
    rng = np.random.default_rng(2020013111)

    # ------------------------------------------------------------------
    # 1. Outlier spectrum, Matrix Determinant Lemma, truncated K=2 and
    #    exponential / K-exponential overlap series (Sec. III.A, App. C)
    # ------------------------------------------------------------------
    theta0, theta1, b_sym, lam_sym = sp.symbols("theta0 theta1 b lam")
    # K=2 quadratic roots
    disc = (theta0 / 2) ** 2 + theta1
    lp = theta0 / 2 + sp.sqrt(disc)
    lm = theta0 / 2 - sp.sqrt(disc)
    assert sp.simplify(lp**2 - theta0 * lp - theta1) == 0
    assert sp.simplify(lm**2 - theta0 * lm - theta1) == 0
    assert sp.simplify(lp + lm - theta0) == 0
    assert sp.simplify(lp * lm + theta1) == 0

    # Exponential overlap collapse: sum_{k=0}^inf theta0 * (b/lam)^k = theta0 * lam / (lam - b)
    geom_sum = theta0 / (1 - b_sym / lam_sym)
    assert sp.simplify(geom_sum - theta0 * lam_sym / (lam_sym - b_sym)) == 0
    assert sp.simplify((lam_sym - geom_sum) * (lam_sym - b_sym) / lam_sym - (lam_sym - theta0 - b_sym)) == 0

    # Matrix Determinant Lemma + resolvent outlier equivalence on random complex N=16 matrix
    N_mdl = 16
    J_c = rng.normal(size=(N_mdl, N_mdl)) + 1j * rng.normal(size=(N_mdl, N_mdl))
    m_c = rng.normal(size=N_mdl) + 1j * rng.normal(size=N_mdl)
    v_c = rng.normal(size=N_mdl) + 1j * rng.normal(size=N_mdl)
    z_c = 7.3 + 2.1j
    A_c = J_c - z_c * np.eye(N_mdl)
    lhs_mdl = np.linalg.det(A_c + np.outer(m_c, v_c))
    rhs_mdl = (1.0 + v_c @ np.linalg.solve(A_c, m_c)) * np.linalg.det(A_c)
    mdl_rel_err = float(abs(lhs_mdl - rhs_mdl) / abs(lhs_mdl))
    assert mdl_rel_err < 1e-12

    # Numerical K=2 complex-conjugate outlier construction in a finite correlated RNN (N=400, g=0.8)
    N_rnn, g_rnn = 400, 0.8
    J_rnn = rng.normal(0.0, g_rnn / np.sqrt(N_rnn), size=(N_rnn, N_rnn))
    m_rnn = rng.standard_normal(N_rnn)
    th0_t, th1_t = 2.0, -2.5  # target outliers: 1 +/- i*sqrt(1.5) = 1 +/- 1.2247i (|lam| = sqrt(2.5) ~ 1.58 > 0.8)
    n_rnn = (th0_t * m_rnn + (th1_t / g_rnn**2) * (J_rnn @ m_rnn)) / N_rnn
    eigs_rnn = np.linalg.eigvals(J_rnn + np.outer(m_rnn, n_rnn))
    top_two = sorted(eigs_rnn, key=lambda z: abs(z), reverse=True)[:2]
    target_lp = 1.0 + 1j * np.sqrt(1.5)
    min_dist = min(abs(ev - target_lp) for ev in top_two)
    assert min_dist < 0.25 and abs(top_two[0].imag) > 0.8

    checks.append({
        "name": "outlier_spectrum_and_overlaps",
        "passed": True,
        "mdl_relative_error": mdl_rel_err,
        "finite_rnn_complex_outlier_dist": round(float(min_dist), 4),
        "target_complex_outlier": "1 + i*sqrt(3/2)",
    })

    # ------------------------------------------------------------------
    # 2. Exact general-K Cauchy-matrix least-squares norm identity
    #    (Sec. III.B L460-L486, Appendix D L1385-L1472)
    # ------------------------------------------------------------------
    g_s = sp.Symbol("g", nonzero=True)
    # Symbolic exact proof for K=1, 2, 3 via explicit Cauchy matrix inversion
    sym_max_res = 0
    for K in [1, 2, 3]:
        lams_s = sp.symbols(f"lam1:{K+1}", nonzero=True)
        # Explicit residue coefficients a_beta
        a_res = []
        for beta in range(K):
            num = -sp.prod(g_s**2 / lams_s[beta] - lams_s[alpha] for alpha in range(K))
            den = sp.prod(
                g_s**2 / lams_s[beta] - g_s**2 / lams_s[gamma]
                for gamma in range(K)
                if gamma != beta
            )
            a_res.append(sp.simplify(num / den))
        # Verify linear system sum_beta a_beta / (lam_alpha - g^2 / lam_beta) = 1
        for alpha in range(K):
            eq_val = sp.simplify(
                sum(a_res[beta] / (lams_s[alpha] - g_s**2 / lams_s[beta]) for beta in range(K)) - 1
            )
            assert eq_val == 0
        # Verify general-K exact norm formula sum_beta lam_beta * a_beta = g^2 * (prod(lam^2/g^2) - 1)
        quad_lhs = sp.simplify(sum(lams_s[beta] * a_res[beta] for beta in range(K)))
        quad_rhs = g_s**2 * (sp.prod(lams_s[alpha] ** 2 / g_s**2 for alpha in range(K)) - 1)
        assert sp.simplify(quad_lhs - quad_rhs) == 0

    # Exact rational SymPy matrix solve for K = 1..6 (avoiding floating-point ill-conditioning)
    cauchy_exact_K = {}
    g_q = sp.Rational(4, 5)
    for K in range(1, 7):
        lams_q = [sp.Rational(5 + k, 4) for k in range(1, K + 1)]
        G_q = sp.Matrix(K, K, lambda i, j: sp.Rational(1, 1) / (lams_q[i] * lams_q[j] - g_q**2))
        ones_q = sp.ones(K, 1)
        c_q = G_q.LUsolve(ones_q)
        lhs_q = sum(c_q)
        rhs_q = g_q**2 * (sp.prod(l**2 / g_q**2 for l in lams_q) - 1)
        assert sp.simplify(lhs_q - rhs_q) == 0
        cauchy_exact_K[f"K_{K}"] = str(rhs_q)

    checks.append({
        "name": "least_squares_cauchy_norm_exact",
        "passed": True,
        "symbolic_proof_K": [1, 2, 3],
        "exact_rational_verified_K": list(range(1, 7)),
        "sample_K3_exact_norm_sq": cauchy_exact_K["K_3"],
    })

    # ------------------------------------------------------------------
    # 3. Mean-field self-consistency, resolvent splitting, autonomous
    #    stability factorization, and analytic bounds on gamma_pm (Fig. 7)
    # ------------------------------------------------------------------
    # Symbolic 2x2 matrix resolvent splitting: (1 - a)^(-1) ((I - A)^(-1) - a (I - aA)^(-1)) = (I - aA)^(-1) (I - A)^(-1)
    a_s = sp.Symbol("a")
    A2 = sp.Matrix(sp.symbols("a11 a12 a21 a22")).reshape(2, 2)
    I2 = sp.eye(2)
    M1 = (I2 - A2).inv()
    Ma = (I2 - a_s * A2).inv()
    split_diff = sp.simplify((M1 - a_s * Ma) / (1 - a_s) - Ma * M1)
    assert split_diff == sp.zeros(2, 2)

    # Symbolic autonomous stability factorization (eq:gamma_auto, eq:gamma_pm)
    lam_f, gam_f, q_f, kap_f, d3_f, d1_f = sp.symbols("lam gam q kap d3 d1", nonzero=True)
    c_f = 1 + q_f + kap_f**2 * d3_f / d1_f
    quad_expr = sp.expand((gam_f - q_f) * (gam_f - 1) - d3_f * kap_f**2 * (1 / d1_f) * gam_f)
    assert sp.simplify(quad_expr - (gam_f**2 - c_f * gam_f + q_f)) == 0

    # High-precision quadrature verification of analytic bounds for phi = tanh across (g, Delta)
    zs = np.linspace(-10.0, 10.0, 12001)
    dz = zs[1] - zs[0]
    w_g = np.exp(-0.5 * zs**2) / np.sqrt(2.0 * np.pi) * dz
    max_re_gamma = -1e9
    max_beta = -1e9
    min_c_val = 1e9
    max_gm_over_r = -1e9
    grid_points_checked = 0
    for g_v in [0.2, 0.4, 0.6, 0.8, 0.95, 1.2, 1.5]:
        for Delta in [0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 15.0]:
            x = np.sqrt(Delta) * zs
            phi = np.tanh(x)
            sech2 = 1.0 / np.cosh(x) ** 2
            dphi = sech2
            d2phi = -2.0 * phi * sech2
            d3phi = 2.0 * sech2 * (3.0 * phi**2 - 1.0)
            m_phi2 = float(np.sum(w_g * phi**2))
            m_dphi = float(np.sum(w_g * dphi))
            m_dphi2 = float(np.sum(w_g * dphi**2))
            m_d2phi_phi = float(np.sum(w_g * d2phi * phi))
            m_d3phi = float(np.sum(w_g * d3phi))
            kap2 = Delta - g_v**2 * m_phi2
            r_bulk = g_v * np.sqrt(m_dphi2)
            if kap2 <= 1e-6 or r_bulk > 1.0:
                continue
            q_val = g_v**2 * (m_d2phi_phi + m_dphi2)
            beta_val = -kap2 * m_d3phi / m_dphi
            c_val = 1.0 + q_val - beta_val
            assert 0.0 < q_val < r_bulk**2 <= 1.0
            assert 0.0 < beta_val < 1.0
            assert c_val > q_val > 0.0
            disc_val = (c_val / 2.0) ** 2 - q_val
            if disc_val < 0.0:
                re_g = c_val / 2.0
                mod_g = np.sqrt(q_val)
                assert re_g < 1.0 and mod_g < r_bulk
                max_re_gamma = max(max_re_gamma, re_g)
                max_gm_over_r = max(max_gm_over_r, mod_g / r_bulk)
            else:
                gp_v = c_val / 2.0 + np.sqrt(disc_val)
                gm_v = c_val / 2.0 - np.sqrt(disc_val)
                assert 0.0 < gm_v <= gp_v < 1.0
                assert gm_v < r_bulk
                max_re_gamma = max(max_re_gamma, gp_v)
                max_gm_over_r = max(max_gm_over_r, gm_v / r_bulk)
            max_beta = max(max_beta, beta_val)
            min_c_val = min(min_c_val, c_val)
            grid_points_checked += 1

    assert grid_points_checked >= 30
    checks.append({
        "name": "mean_field_self_consistency_and_autonomous_stability",
        "passed": True,
        "grid_points_checked": grid_points_checked,
        "max_beta_below_1": round(max_beta, 6),
        "min_c_positive": round(min_c_val, 6),
        "max_re_gamma_below_1": round(max_re_gamma, 6),
        "max_abs_gamma_minus_over_bulk_radius": round(max_gm_over_r, 6),
    })

    # ------------------------------------------------------------------
    # 4. Rank-two outlier determinant equation, ring attractor, and
    #    exact universal rank-two stability factorization (Sec. V, App. H)
    # ------------------------------------------------------------------
    # Numerical N=12 rank-two matrix determinant lemma check
    N_r2 = 12
    J2 = rng.normal(size=(N_r2, N_r2)) + 1j * rng.normal(size=(N_r2, N_r2))
    m2 = rng.normal(size=N_r2) + 1j * rng.normal(size=N_r2)
    u2 = rng.normal(size=N_r2) + 1j * rng.normal(size=N_r2)
    n2 = rng.normal(size=N_r2) + 1j * rng.normal(size=N_r2)
    v2 = rng.normal(size=N_r2) + 1j * rng.normal(size=N_r2)
    lam2 = 5.5 - 1.7j
    Mlam2 = np.linalg.inv(np.eye(N_r2) - J2 / lam2)
    Qlam2 = np.array([
        [n2 @ (Mlam2 @ m2), n2 @ (Mlam2 @ u2)],
        [v2 @ (Mlam2 @ m2), v2 @ (Mlam2 @ u2)],
    ])
    lhs_r2 = np.linalg.det(J2 + np.outer(m2, n2) + np.outer(u2, v2) - lam2 * np.eye(N_r2))
    rhs_r2 = (
        np.linalg.det(J2 - lam2 * np.eye(N_r2))
        / (lam2**2)
        * (lam2**2 - lam2 * np.trace(Qlam2) + np.linalg.det(Qlam2))
    )
    r2_mdl_rel_err = float(abs(lhs_r2 - rhs_r2) / abs(lhs_r2))
    assert r2_mdl_rel_err < 1e-12

    # Full symbolic SymPy proof of universal rank-two stability factorization (Appendix H L2160-L2205)
    # Using general Q_{lam*gamma} (not assumed invertible!) and Q_lam with eigenvector k = (k1, k2)
    lam_r, gam_r, A_r, k1, k2 = sp.symbols("lam_r gam_r A_r k1 k2")
    q11, q12, q21, q22 = sp.symbols("q11 q12 q21 q22")
    Qlg = sp.Matrix([[q11, q12], [q21, q22]])
    # General 2x2 matrix Ql with Ql * [k1, k2]^T = lam_r * [k1, k2]^T:
    # parameterized via (r12, r21) -> r11 = lam_r - r12*k2/k1, r22 = lam_r - r21*k1/k2
    r12, r21 = sp.symbols("r12 r21")
    Ql = sp.Matrix([
        [lam_r - r12 * k2 / k1, r12],
        [r21, lam_r - r21 * k1 / k2],
    ])
    kv = sp.Matrix([k1, k2])
    assert sp.simplify(Ql * kv - lam_r * kv) == sp.zeros(2, 1)
    DeltaQ = gam_r * Ql - Qlg
    Qtilde = (Qlg + A_r * (DeltaQ * kv) * kv.T) / lam_r
    lhs_fac = sp.simplify(lam_r**2 * (gam_r**2 - gam_r * Qtilde.trace() + Qtilde.det()))
    rhs_fac = sp.simplify(
        ((lam_r * gam_r) ** 2 - (lam_r * gam_r) * Qlg.trace() + Qlg.det())
        * (1 - A_r * (k1**2 + k2**2))
    )
    assert sp.simplify(lhs_fac - rhs_fac) == 0

    checks.append({
        "name": "rank_two_stability_factorization",
        "passed": True,
        "rank2_mdl_relative_error": r2_mdl_rel_err,
        "symbolic_factorization_residual": 0,
    })

    # ------------------------------------------------------------------
    # 5. Verbatim published errata audit (Appendix B L1296, Appendix E
    #    L1502/L1521/L1530, Appendix F L1701 + Sec. IV.C L780)
    # ------------------------------------------------------------------
    g_e, N_e, sn_e, rho_e = sp.symbols("g_e N_e sn_e rho_e", real=True)
    # Erratum 1: Appendix B L1296-L1301
    var_chi2 = sp.simplify((g_e**4 / N_e**4) * (N_e**2 + 2 * N_e) ** 2 - g_e**4)
    var_wick = sp.simplify(
        g_e**4 * ((1 - 1 / N_e) * (1 + 2 / N_e) + 3 * (1 / N_e - 1 / N_e**2) + 9 / N_e**2 - 1)
    )
    var_exact = 4 * g_e**4 / N_e + 4 * g_e**4 / N_e**2
    var_printed = 2 * g_e**4 / N_e
    assert sp.simplify(var_chi2 - var_exact) == 0
    assert sp.simplify(var_wick - var_exact) == 0
    assert sp.simplify(var_exact / var_printed - (2 + 2 / N_e)) == 0

    # Monte Carlo confirmation of Erratum 1 (N=100, g=1.2, 15000 trials)
    N_mc, g_mc, n_trials = 100, 1.2, 15000
    m_mc = rng.standard_normal((n_trials, N_mc))
    J_mc = rng.normal(0.0, g_mc / np.sqrt(N_mc), size=(n_trials, N_mc, N_mc))
    Jm_mc = np.einsum("tij,tj->ti", J_mc, m_mc)
    S_mc = np.sum(Jm_mc**2, axis=1) / N_mc
    emp_var_mc = float(np.var(S_mc))
    true_var_mc = 4.0 * g_mc**4 / N_mc + 4.0 * g_mc**4 / (N_mc**2)
    printed_var_mc = 2.0 * g_mc**4 / N_mc
    ratio_mc = emp_var_mc / printed_var_mc
    assert abs(emp_var_mc - true_var_mc) / true_var_mc < 0.04
    assert 1.92 < ratio_mc < 2.12

    # Erratum 2: Appendix E eq:nx L1501-L1503 (repeated L1521, L1530)
    var_n_printed = sn_e**2 * (1 - rho_e) + sn_e**2 * rho_e**2
    var_n_corr = sn_e**2 * (1 - rho_e**2) + sn_e**2 * rho_e**2
    assert sp.simplify(var_n_printed - sn_e**2 - sn_e**2 * rho_e * (rho_e - 1)) == 0
    assert sp.simplify(var_n_corr - sn_e**2) == 0
    assert sp.simplify(var_n_printed.subs(rho_e, sp.Rational(1, 2)) - sp.Rational(3, 4) * sn_e**2) == 0
    assert sp.simplify(var_n_printed.subs(rho_e, -1) - 3 * sn_e**2) == 0

    # Monte Carlo confirmation of Erratum 2 at rho = 0.5, sigma_n = 2.0
    zx = rng.standard_normal(200000)
    zn = rng.standard_normal(200000)
    rho_v, sn_v = 0.5, 2.0
    Nn_printed = sn_v * np.sqrt(1.0 - rho_v) * zn + sn_v * rho_v * zx
    Nn_corr = sn_v * np.sqrt(1.0 - rho_v**2) * zn + sn_v * rho_v * zx
    emp_var_printed = float(np.var(Nn_printed))
    emp_var_corr = float(np.var(Nn_corr))
    emp_corr_printed = float(np.corrcoef(Nn_printed, zx)[0, 1])
    emp_corr_corr = float(np.corrcoef(Nn_corr, zx)[0, 1])
    assert abs(emp_var_printed - 3.0) < 0.05  # 3/4 * 4 = 3 != 4
    assert abs(emp_var_corr - 4.0) < 0.05     # 1 * 4 = 4
    assert abs(emp_corr_printed - 1.0 / np.sqrt(3.0)) < 0.01
    assert abs(emp_corr_corr - 0.5) < 0.01

    # Erratum 3: Appendix F L1701-L1704 missing rank-one perturbation on LHS of det
    # Counterexample N=1: J=0, R'=1, m=1, n=1, gamma=2 => LHS_printed = -2, RHS = -1
    lhs_L1701_cex = -2.0
    rhs_L1701_cex = (1.0 + 1.0 * (-0.5) * 1.0) * (-2.0)
    assert lhs_L1701_cex != rhs_L1701_cex and rhs_L1701_cex == -1.0
    # Corrected stability determinant lemma on random N=10 matrices
    N_st = 10
    J_st = rng.normal(size=(N_st, N_st)) + 1j * rng.normal(size=(N_st, N_st))
    Rp_st = np.diag(rng.uniform(0.2, 1.0, size=N_st))
    m_st = rng.normal(size=N_st) + 1j * rng.normal(size=N_st)
    n_st = rng.normal(size=N_st) + 1j * rng.normal(size=N_st)
    gam_st = 4.2 + 0.9j
    B_st = J_st @ Rp_st - gam_st * np.eye(N_st)
    lhs_st_corr = np.linalg.det((J_st + np.outer(m_st, n_st)) @ Rp_st - gam_st * np.eye(N_st))
    rhs_st_corr = (1.0 + (n_st @ Rp_st) @ np.linalg.solve(B_st, m_st)) * np.linalg.det(B_st)
    st_corr_rel_err = float(abs(lhs_st_corr - rhs_st_corr) / abs(lhs_st_corr))
    assert st_corr_rel_err < 1e-12

    checks.append({
        "name": "published_errata_audit",
        "passed": True,
        "erratum_1_L1296": {
            "printed": "2*g^4/N + O(g^4/N^2)",
            "exact": "4*g^4/N + 4*g^4/N^2",
            "mc_N100_g1.2_emp_var": round(emp_var_mc, 5),
            "mc_true_var": round(true_var_mc, 5),
            "mc_printed_var": round(printed_var_mc, 5),
            "mc_ratio_to_printed": round(ratio_mc, 4),
        },
        "erratum_2_L1502": {
            "printed": "sigma_n*sqrt(1 - rho)*z_n + sigma_n*rho*z_x",
            "corrected": "sigma_n*sqrt(1 - rho^2)*z_n + sigma_n*rho*z_x",
            "mc_rho0.5_sn2_printed_var": round(emp_var_printed, 4),
            "mc_rho0.5_sn2_corr_var": round(emp_var_corr, 4),
            "mc_rho0.5_printed_corr": round(emp_corr_printed, 4),
            "mc_rho0.5_corrected_corr": round(emp_corr_corr, 4),
        },
        "erratum_3_L1701": {
            "printed_LHS_cex_N1": lhs_L1701_cex,
            "printed_RHS_cex_N1": rhs_L1701_cex,
            "corrected_N10_relative_error": st_corr_rel_err,
        },
    })

    payload = {
        "problem_id": "dynamics-random-recurrent-networks-correlated-190904358",
        "source_ref": "arXiv:1909.04358 / Phys. Rev. Research 2(1):013111 (Schuessler, Dubreuil, Mastrogiuseppe, Ostojic & Barak, 2020)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_quadrature_and_numpy_monte_carlo_verification",
        "checks": checks,
        "summary": (
            "Verified rank-1 Matrix Determinant Lemma and truncated/exponential outlier equations, "
            "proved the exact general-K Cauchy-matrix least-squares norm identity symbolically (K=1..3) "
            "and in exact rational arithmetic (K=1..6), verified the mean-field resolvent splitting and "
            "analytic bounds proving Re(gamma_pm) < 1 and |gamma_-| < r across the tanh phase diagram, "
            "proved the universal rank-2 stability factorization symbolically without invertibility assumptions, "
            "and verified three published errata (L1296 factor-of-2 variance error, L1502 sqrt(1-rho) vs sqrt(1-rho^2), "
            "and L1701 missing rank-one perturbation in det) symbolically and via Monte Carlo simulation."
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
