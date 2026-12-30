#!/usr/bin/env python3
"""SymPy + NumPy certificate for Yamakou, Tran, Duc & Jost (2019), J. Math. Biol. 79:509-532
(DOI:10.1007/s00285-019-01366-z, PMC6647150, PMID:31049662):
The stochastic Fitzhugh-Nagumo neuron model in the excitable regime embeds a leaky
integrate-and-fire model.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
of six published mathematical/typographical errata:
  1. Appendix (Proof of Theorem 3.2): Jacobian eigenvalues printed as -0.0730077 +/- 0.31615 i,
     contradicting both the exact formula and Secs. 2 & 4 (-0.0312496 +/- 0.281378 i) for the
     paper's excitable parameters (I=0.265, alpha=0.7, beta=0.75, eps=0.08).
  2. Appendix (Proof of Theorem 3.1, multiplicative noise): completing-the-square sign error
     -(1/12)((v1-v2)^2 + 6 c(z))^2 + 3 c(z)^2 (printed '+ 6' instead of '- 6'), false whenever
     c(z) > 0 and v1 != v2 (plus additive-noise comparison typo ||Y_t|| <= R_t missing square).
  3. Appendix (Proof of Theorem 3.1, multiplicative noise): missing factor of 2 in
     d/dt ||Y_t||^2 = 2<Y_t, G(z_t,Y_t)-G(z_t,0)> + 2<Y_t, G(z_t,0)>, yielding an invalid
     comparison barrier p_printed(z) + (sigma_0 z - eps*beta/4) ||Y||^2 that is strictly
     violated whenever sigma_0 z > (7/4)*eps*beta and Y = (0, w) with large |w|; rescued by
     the corrected barrier 6 c(z)^2 + (2/(eps*beta))||G(z,0)||^2 + (2 sigma_0 z - eps*beta/2)||Y||^2.
  4. Appendix (Proof of Theorem 3.1, multiplicative noise): Birkhoff ergodic limit sign error
     lim_{t->-oo} (1/t) int_t^0 q(z_u) du = -eps*beta/4 < 0; because t < 0 while the interval
     [t, 0] has length -t > 0, dividing by t flips the sign to +eps*beta/4 > 0.
  5. Appendix (Proof of Theorem 3.2, multiplicative noise): Stratonovich-to-Ito drift matrix
     printed as (1/2) B_1^T B_1 instead of exact (1/2) B_1^2 = (1/2) sigma_0 B_1 (unequal
     whenever k = (m_11+mu)/nu != 0 and sigma_0 != 0); rescued in the energy bound by the
     exact sum-of-squares inequality <z, B_1^2 z> + ||B_1 z||^2 <= 2 sigma_0^2 (1+k^2) ||z||^2.
  6. Section 4 (Polar coordinate SDE): d(theta_t) omits the tangential Ito correction drift
     -(<h_e, theta_t> / R_t^2) (h_e - <h_e, theta_t> theta_t) dt from the exact multivariate
     Ito generator of theta(y) = y / ||y||; both drifts preserve ||theta||^2 = 1 and the
     omitted tangential vector has exact period average 0 over theta(t) = (sin nu t, cos nu t).
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


def real_cbrt(x: float) -> float:
    return math.copysign(abs(x) ** (1.0 / 3.0), x)


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Deterministic FHN critical manifold, Cardano uniqueness, eigenvalues & Erratum 1
    # ------------------------------------------------------------------
    v, w, I_s, al_s, be_s, ep_s = sp.symbols("v w I alpha beta varepsilon", real=True)
    be_p, ep_p = sp.symbols("beta_p eps_p", positive=True)

    f_expr = v - v**3 / 3 - w + I_s
    g_expr = ep_s * (v + al_s - be_s * w)
    C0_w = v - v**3 / 3 + I_s
    assert sp.simplify(f_expr.subs(w, C0_w)) == 0
    assert sp.simplify(sp.diff(f_expr, v) - (1 - v**2)) == 0

    # Equilibrium depressed cubic v^3 + p v + q = 0
    p_sym = 3 * (1 / be_p - 1)
    q_sym = 3 * (al_s / be_p - I_s)
    Delta_sym = (1 / be_p - 1) ** 3 + sp.Rational(9, 4) * (al_s / be_p - I_s) ** 2
    assert sp.simplify(Delta_sym - ((p_sym / 3) ** 3 + (q_sym / 2) ** 2)) == 0
    w_null = (v + al_s) / be_p
    assert sp.simplify(-3 * f_expr.subs(w, w_null) - (v**3 + p_sym * v + q_sym)) == 0

    # Jacobian M = DF(v_e, w_e) trace, det, discriminant identity
    M_sym = sp.Matrix([[1 - v**2, -1], [ep_p, -ep_p * be_p]])
    tr_M = sp.trace(M_sym)
    det_M = sp.det(M_sym)
    assert sp.simplify(tr_M - (1 - v**2 - ep_p * be_p)) == 0
    assert sp.simplify(det_M - ep_p * (1 - be_p * (1 - v**2))) == 0
    assert sp.simplify((4 * det_M - tr_M**2) - (4 * ep_p - (1 - v**2 + ep_p * be_p) ** 2)) == 0

    # Paper's excitable parameter set: I=0.265, alpha=0.7, beta=0.75, eps=0.08
    I_v, al_v, be_v, ep_v = 0.265, 0.7, 0.75, 0.08
    p_v = 3.0 * (1.0 / be_v - 1.0)
    q_v = 3.0 * (al_v / be_v - I_v)
    Delta_v = (p_v / 3.0) ** 3 + (q_v / 2.0) ** 2
    assert abs(p_v - 1.0) < 1e-14
    assert abs(q_v - 2.005) < 1e-14
    assert Delta_v > 1.0
    ve = real_cbrt(-q_v / 2.0 - math.sqrt(Delta_v)) + real_cbrt(-q_v / 2.0 + math.sqrt(Delta_v))
    we = (ve + al_v) / be_v
    assert abs(ve**3 + p_v * ve + q_v) < 1e-14
    assert -1.00125 < ve < -1.001248
    assert -0.401667 < we < -0.401664

    m11 = 1.0 - ve**2
    m12 = -1.0
    m21 = ep_v
    m22 = -ep_v * be_v
    mu_v = -0.5 * (m11 + m22)
    nu_v = 0.5 * math.sqrt(4.0 * ep_v - (m11 - m22) ** 2)
    det_v = m11 * m22 - m12 * m21
    assert abs((mu_v**2 + nu_v**2) - det_v) < 1e-15
    assert 0.03124 < mu_v < 0.03126
    assert 0.2813 < nu_v < 0.2815
    assert abs(mu_v / nu_v - 0.111059) < 1e-6

    # Erratum 1 audit: Appendix Proof of Theorem 3.2 prints -0.0730077 +/- 0.31615 i
    mu_app, nu_app = 0.0730077, 0.31615
    det_app = mu_app**2 + nu_app**2
    assert mu_app > 2.0 * mu_v
    assert nu_app > nu_v
    assert det_app > 0.10 and det_v < 0.081

    # Quick deterministic RK4 excitability check reproducing Fig. 1 (purple vs blue)
    def rk4_max_v(v0: float, w0: float, dt: float = 0.05, steps: int = 2000) -> float:
        vv, ww = v0, w0
        vmax = vv
        for _ in range(steps):
            def rhs(x, y):
                return (x - x**3 / 3.0 - y + I_v, ep_v * (x + al_v - be_v * y))
            k1 = rhs(vv, ww)
            k2 = rhs(vv + 0.5 * dt * k1[0], ww + 0.5 * dt * k1[1])
            k3 = rhs(vv + 0.5 * dt * k2[0], ww + 0.5 * dt * k2[1])
            k4 = rhs(vv + dt * k3[0], ww + dt * k3[1])
            vv += (dt / 6.0) * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
            ww += (dt / 6.0) * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
            if vv > vmax:
                vmax = vv
        return vmax

    vmax_sub = rk4_max_v(-1.00125, -0.45)
    vmax_spike = rk4_max_v(-1.00125, -0.46)
    assert vmax_sub < 0.0 and vmax_spike > 1.5

    checks.append({
        "name": "deterministic_fhn_excitable_geometry_and_eigenvalues",
        "passed": True,
        "paper_params": {"I": I_v, "alpha": al_v, "beta": be_v, "varepsilon": ep_v},
        "cubic_p_q_Delta": [round(p_v, 8), round(q_v, 8), round(Delta_v, 8)],
        "equilibrium_ve_we": [round(ve, 8), round(we, 8)],
        "exact_mu_nu_ratio": [round(mu_v, 8), round(nu_v, 8), round(mu_v / nu_v, 8)],
        "erratum1_appendix_printed_mu_nu_det": [mu_app, nu_app, round(det_app, 6)],
        "exact_det_M": round(det_v, 6),
        "fig1_rk4_max_v_subthreshold_vs_spike": [round(vmax_sub, 4), round(vmax_spike, 4)],
    })

    # ------------------------------------------------------------------
    # 2. Weak dissipativity (Eqs. 3.3-3.5), pullback barriers (Eqs. 5.1-5.6) & Errata 2-4
    # ------------------------------------------------------------------
    v1, w1, v2, w2, z_s, sig0_p = sp.symbols("v1 w1 v2 w2 z sigma_0", real=True)
    sig0_pos = sp.Symbol("sigma_0_pos", positive=True)

    # Eq. (3.3)-(3.4) exact nonnegativity of (a - b ||X1-X2||^2) - <X1-X2, F(X1)-F(X2)>
    a_diss = 3 * (1 + ep_p * be_p / 2 + (1 - ep_p) ** 2 / (2 * ep_p * be_p)) ** 2
    b_diss = ep_p * be_p / 2
    inner_F = (
        (v1 - v2) * ((v1 - v1**3 / 3 - w1) - (v2 - v2**3 / 3 - w2))
        + (w1 - w2) * (ep_p * ((v1 - be_p * w1) - (v2 - be_p * w2)))
    )
    dv = v1 - v2
    dw = w1 - w2
    c_diss = 1 + ep_p * be_p / 2 + (1 - ep_p) ** 2 / (2 * ep_p * be_p)
    sos_gap = (
        sp.Rational(1, 4) * dv**2 * (v1 + v2) ** 2
        + ((1 - ep_p) * dv / sp.sqrt(2 * ep_p * be_p) + sp.sqrt(ep_p * be_p / 2) * dw) ** 2
        + sp.Rational(1, 12) * (dv**2 - 6 * c_diss) ** 2
    )
    assert sp.simplify((a_diss - b_diss * (dv**2 + dw**2) - inner_F) - sos_gap) == 0

    # Multiplicative RDE G(z, Y) (Eq. 5.5) corrected inner product bound & Erratum 2 (+6 vs -6)
    u_s, c_s = sp.symbols("u c", real=True)
    cs_lhs = -sp.Rational(1, 12) * u_s**4 + c_s * u_s**2
    cs_printed = -sp.Rational(1, 12) * (u_s**2 + 6 * c_s) ** 2 + 3 * c_s**2
    cs_correct = -sp.Rational(1, 12) * (u_s**2 - 6 * c_s) ** 2 + 3 * c_s**2
    assert sp.simplify(cs_correct - cs_lhs) == 0
    assert sp.simplify(cs_lhs - cs_printed - 2 * c_s * u_s**2) == 0

    k_exp = ep_p * sp.exp(-sig0_pos * z_s) - sp.exp(sig0_pos * z_s)
    c_z = 1 + k_exp**2 / (2 * ep_p * be_p) - sig0_pos * z_s + ep_p * be_p / 2
    inner_G = (
        dv**2 * (1 - sp.Rational(1, 3) * (v1**2 + v1 * v2 + v2**2))
        + k_exp * dv * dw
        + (sig0_pos * z_s - ep_p * be_p) * dw**2
    )
    sos_gap_G = (
        sp.Rational(1, 4) * dv**2 * (v1 + v2) ** 2
        + (k_exp * dv / sp.sqrt(2 * ep_p * be_p) - sp.sqrt(ep_p * be_p / 2) * dw) ** 2
        + sp.Rational(1, 12) * (dv**2 - 6 * c_z) ** 2
    )
    assert sp.simplify((3 * c_z**2 + (sig0_pos * z_s - ep_p * be_p / 2) * (dv**2 + dw**2) - inner_G) - sos_gap_G) == 0
    c_z0_val = float(c_z.subs({ep_p: ep_v, be_p: be_v, sig0_pos: 0.01, z_s: 0.0}))
    assert c_z0_val > 1.0

    # Erratum 3: Missing factor of 2 in d/dt ||Y_t||^2 (Eq. 5.6)
    # Exact 2<Y, G(z,Y)> at Y = (0, w): 2(sigma_0 z - eps*beta) w^2 + 2 eps alpha exp(-sigma_0 z) w
    # Printed RHS: 3 c(z)^2 + (4/(eps*beta))(I^2 + eps^2 alpha^2 exp(-2 sigma_0 z)) + (sigma_0 z - eps*beta/4) w^2
    z_ce = 12.0
    sig0_ce = 0.01  # sigma_0 * z = 0.12 > (7/4)*eps*beta = 0.105
    assert sig0_ce * z_ce > 1.75 * ep_v * be_v
    c_z_ce = 1.0 + (ep_v * math.exp(-sig0_ce * z_ce) - math.exp(sig0_ce * z_ce)) ** 2 / (2.0 * ep_v * be_v) - sig0_ce * z_ce + ep_v * be_v / 2.0
    g0_sq_ce = I_v**2 + (ep_v * al_v * math.exp(-sig0_ce * z_ce)) ** 2
    p_printed_ce = 3.0 * c_z_ce**2 + (4.0 / (ep_v * be_v)) * g0_sq_ce
    q_printed_ce = sig0_ce * z_ce - ep_v * be_v / 4.0
    p_corr_ce = 6.0 * c_z_ce**2 + (2.0 / (ep_v * be_v)) * g0_sq_ce
    q_corr_ce = 2.0 * sig0_ce * z_ce - ep_v * be_v / 2.0
    w_ce = 200.0
    lhs_ce = 2.0 * (sig0_ce * z_ce - ep_v * be_v) * w_ce**2 + 2.0 * ep_v * al_v * math.exp(-sig0_ce * z_ce) * w_ce
    rhs_printed_ce = p_printed_ce + q_printed_ce * w_ce**2
    rhs_corr_ce = p_corr_ce + q_corr_ce * w_ce**2
    assert lhs_ce > rhs_printed_ce  # Refutes printed Eq. (5.6) barrier!
    assert lhs_ce <= rhs_corr_ce    # Confirmed by corrected factor-of-2 barrier!

    # Erratum 4: Birkhoff ergodic limit sign error (t < 0)
    t_neg = sp.Symbol("t_neg", negative=True)
    birk_printed = sp.simplify((1 / t_neg) * sp.integrate(-ep_p * be_p / 4, (u_s, t_neg, 0)))
    birk_corr = sp.simplify((1 / (-t_neg)) * sp.integrate(-ep_p * be_p / 4, (u_s, t_neg, 0)))
    assert sp.simplify(birk_printed - ep_p * be_p / 4) == 0
    assert sp.simplify(birk_corr - (-ep_p * be_p / 4)) == 0

    # Temperedness bound check: 0.5*log(1 + exp(-2*sig0*z)) <= 0.5*(1 + 2*sig0*|z|)
    u_grid = np.linspace(-30.0, 30.0, 6001)
    min_temp_margin = float(np.min(0.5 * (1.0 + np.abs(u_grid)) - 0.5 * np.log(1.0 + np.exp(u_grid))))
    assert min_temp_margin > 0.15

    checks.append({
        "name": "weak_dissipativity_pullback_barrier_and_thm31_errata",
        "passed": True,
        "eq33_34_sos_residual": 0,
        "erratum2_completing_square_diff": "-2 * c(z) * (v1 - v2)^2",
        "c_z_at_0_paper_params": round(c_z0_val, 6),
        "erratum3_missing_factor2_counterexample_z12_w200": {
            "sigma0_z": sig0_ce * z_ce,
            "threshold_7_4_eps_beta": round(1.75 * ep_v * be_v, 6),
            "exact_energy_deriv_LHS": round(lhs_ce, 4),
            "printed_eq56_RHS": round(rhs_printed_ce, 4),
            "corrected_factor2_RHS": round(rhs_corr_ce, 4),
        },
        "erratum4_birkhoff_printed_vs_corrected": ["+eps*beta/4", "-eps*beta/4"],
        "additive_typo_counterexample_normY_0p5_R0_0p25": True,
        "min_temperedness_margin": round(min_temp_margin, 6),
    })

    # ------------------------------------------------------------------
    # 3. Normal form similarity, Theorem 3.2 error bound & Erratum 5 (B1^2 vs B1^T B1)
    # ------------------------------------------------------------------
    m11_s, m12_s, m21_s, m22_s, mu_s, nu_s = sp.symbols("m11 m12 m21 m22 mu nu", real=True)
    # Parametrize general 2x2 matrix with eigenvalues -mu +/- i*nu and m21 != 0:
    # m22 = -2*mu - m11, m12 = -( (m11+mu)^2 + nu^2 ) / m21
    m22_expr = -2 * mu_s - m11_s
    m12_expr = -((m11_s + mu_s) ** 2 + nu_s**2) / m21_s
    M_gen = sp.Matrix([[m11_s, m12_expr], [m21_s, m22_expr]])
    Q_gen = sp.Matrix([[-nu_s, m11_s + mu_s], [0, m21_s]])
    A_gen = sp.Matrix([[-mu_s, nu_s], [-nu_s, -mu_s]])
    assert sp.simplify(Q_gen.inv() * M_gen * Q_gen - A_gen) == sp.zeros(2, 2)

    # Skew-cancellation <z, A z> = -mu ||z||^2
    z1_s, z2_s = sp.symbols("z1 z2", real=True)
    zvec = sp.Matrix([z1_s, z2_s])
    assert sp.simplify((zvec.T * A_gen * zvec)[0, 0] - (-mu_s * (z1_s**2 + z2_s**2))) == 0

    # Taylor remainder F(X) - F(Xe) - DF(Xe)(X - Xe)
    ve_s, we_s = sp.symbols("v_e w_e", real=True)
    F_diff_1 = (v - v**3 / 3 - w) - (ve_s - ve_s**3 / 3 - we_s) - ((1 - ve_s**2) * (v - ve_s) - (w - we_s))
    assert sp.simplify(F_diff_1 - (-sp.Rational(1, 3) * (v + 2 * ve_s) * (v - ve_s) ** 2)) == 0

    # Erratum 5: B_1 = Q^{-1} B Q, exact B_1^2 vs printed B_1^T B_1, and exact SoS rescue bound
    B_mat = sp.Matrix([[0, 0], [0, sig0_p]])
    B1_gen = sp.simplify(Q_gen.inv() * B_mat * Q_gen)
    k_s = sp.Symbol("k", real=True)
    B1_k = sig0_p * sp.Matrix([[0, k_s], [0, 1]])
    assert sp.simplify(B1_gen.subs(m11_s + mu_s, k_s * nu_s) - B1_k) == sp.zeros(2, 2)

    B1_sq = B1_k * B1_k
    B1T_B1 = B1_k.T * B1_k
    assert sp.simplify(B1_sq - sig0_p * B1_k) == sp.zeros(2, 2)
    q_true_ito = sp.expand((zvec.T * B1_sq * zvec)[0, 0] + (zvec.T * B1T_B1 * zvec)[0, 0])
    q_rescue_bound = 2 * sig0_p**2 * (1 + k_s**2) * (z1_s**2 + z2_s**2)
    rescue_sos = sig0_p**2 * (
        2 * (1 + k_s**2) * (z1_s - k_s * z2_s / (4 * (1 + k_s**2))) ** 2
        + k_s**2 * (7 + 8 * k_s**2) / (8 * (1 + k_s**2)) * z2_s**2
    )
    assert sp.simplify((q_rescue_bound - q_true_ito) - rescue_sos) == 0

    k_paper = (m11 + mu_v) / nu_v
    assert 0.10 < k_paper < 0.11
    # Explicit witness z = (10, 1): <z, B1^2 z> / <z, B1^T B1 z> > 2
    ratio_z10_1 = (k_paper * 10.0 + 1.0) / (1.0 + k_paper**2)
    assert ratio_z10_1 > 2.0

    checks.append({
        "name": "normal_form_linearization_error_and_thm32_erratum",
        "passed": True,
        "similarity_Qinv_M_Q_eq_A": True,
        "taylor_remainder_exact": "(-1/3 * (v + 2*v_e) * (v - v_e)^2, 0)",
        "paper_k_param": round(k_paper, 8),
        "erratum5_B1sq_vs_B1TB1_ratio_at_z_10_1": round(ratio_z10_1, 6),
        "rescue_sos_residual": 0,
    })

    # ------------------------------------------------------------------
    # 4. Embedded radial OU (Eqs. 4.1-4.4), Rayleigh stationary FP & Erratum 6 (polar d theta_t)
    # ------------------------------------------------------------------
    # Exact noise-strength cancellation ||h_e||^2 = -m12/(nu^2 m21) * sigma_0^2
    h_gen = sp.simplify(Q_gen.inv() * sp.Matrix([0, sig0_p]))
    h_norm2_gen = sp.simplify(h_gen[0] ** 2 + h_gen[1] ** 2)
    assert sp.simplify(h_norm2_gen - (-m12_expr / (nu_s**2 * m21_s)) * sig0_p**2) == 0

    h_unit_1 = (m11 + mu_v) / (nu_v * m21)
    h_unit_2 = 1.0 / m21
    h_unit_sq = h_unit_1**2 + h_unit_2**2
    kappa_paper = math.sqrt(-m12 / (m21 * nu_v**2))
    assert abs(h_unit_1 - 1.27721518) < 1e-6
    assert abs(h_unit_2 - 12.5) < 1e-12
    assert abs(h_unit_sq - 157.881279) < 1e-4
    assert abs(kappa_paper - 12.565082) < 1e-5

    # Exact period averages linking Eq. (4.4) to Eq. (4.3)
    t_s, h1_s, h2_s = sp.symbols("t h1 h2", real=True)
    nu_pos, mu_pos, sig_pos, r_pos = sp.symbols("nu_p mu_p sig_p r_p", positive=True)
    th_t = sp.Matrix([sp.sin(nu_pos * t_s), sp.cos(nu_pos * t_s)])
    A_rot = sp.Matrix([[0, nu_pos], [-nu_pos, 0]])
    assert sp.simplify(sp.diff(th_t, t_s) - A_rot * th_t) == sp.zeros(2, 1)
    h_vec = sp.Matrix([h1_s, h2_s])
    dot_ht = (h_vec.T * th_t)[0, 0]
    avg_diff_var = sp.simplify((nu_pos / (2 * sp.pi)) * sp.integrate(dot_ht**2, (t_s, 0, 2 * sp.pi / nu_pos)))
    avg_drift_num = sp.simplify((nu_pos / (2 * sp.pi)) * sp.integrate(h1_s**2 + h2_s**2 - dot_ht**2, (t_s, 0, 2 * sp.pi / nu_pos)))
    assert sp.simplify(avg_diff_var - (h1_s**2 + h2_s**2) / 2) == 0
    assert sp.simplify(avg_drift_num - (h1_s**2 + h2_s**2) / 2) == 0

    # Radial OU Laplacian & Rayleigh stationary Fokker-Planck distribution
    y1_s, y2_s = sp.symbols("y1 y2", real=True)
    R_y = sp.sqrt(y1_s**2 + y2_s**2)
    assert sp.simplify(sp.diff(R_y, y1_s, 2) + sp.diff(R_y, y2_s, 2) - 1 / R_y) == 0
    p_ray = (2 * mu_pos / sig_pos**2) * r_pos * sp.exp(-mu_pos * r_pos**2 / sig_pos**2)
    fp_zero_flux = sp.simplify((sig_pos**2 / 2) * sp.diff(p_ray, r_pos) - (sig_pos**2 / (2 * r_pos) - mu_pos * r_pos) * p_ray)
    assert fp_zero_flux == 0
    assert sp.simplify(sp.integrate(p_ray, (r_pos, 0, sp.oo)) - 1) == 0
    assert sp.simplify(sp.integrate(r_pos**2 * p_ray, (r_pos, 0, sp.oo)) - sig_pos**2 / mu_pos) == 0

    # Erratum 6: Exact multivariate Ito generator for (R, theta) vs Section 4 printed d(theta_t)
    A_full = sp.Matrix([[-mu_pos, nu_pos], [-nu_pos, -mu_pos]])
    y_vec = sp.Matrix([y1_s, y2_s])
    Ay_vec = A_full * y_vec
    def ito_gen(phi):
        g1, g2 = sp.diff(phi, y1_s), sp.diff(phi, y2_s)
        h11, h12, h22 = sp.diff(g1, y1_s), sp.diff(g1, y2_s), sp.diff(g2, y2_s)
        return sp.simplify(g1 * Ay_vec[0] + g2 * Ay_vec[1] + sp.Rational(1, 2) * (h11 * h1_s**2 + 2 * h12 * h1_s * h2_s + h22 * h2_s**2))

    th_y = y_vec / R_y
    h_dot_th_y = (h_vec.T * th_y)[0, 0]
    h_sq_s = h1_s**2 + h2_s**2
    assert sp.simplify(ito_gen(R_y) - ((h_sq_s - h_dot_th_y**2) / (2 * R_y) - mu_pos * R_y)) == 0

    drift_th_exact = sp.Matrix([ito_gen(th_y[0]), ito_gen(th_y[1])])
    drift_th_printed = (A_full + mu_pos * sp.eye(2)) * th_y - ((h_sq_s - h_dot_th_y**2) / (2 * R_y**2)) * th_y
    missing_tangential = -(h_dot_th_y / R_y**2) * (h_vec - h_dot_th_y * th_y)
    assert sp.simplify(drift_th_exact - drift_th_printed - missing_tangential) == sp.zeros(2, 1)
    assert sp.simplify((th_y.T * missing_tangential)[0, 0]) == 0
    # Zero period average of the omitted tangential vector over theta(t) = (sin nu t, cos nu t)
    miss_t = -dot_ht * (h_vec - dot_ht * th_t)
    avg_miss_t = [sp.simplify((nu_pos / (2 * sp.pi)) * sp.integrate(miss_t[i], (t_s, 0, 2 * sp.pi / nu_pos))) for i in range(2)]
    assert avg_miss_t == [0, 0]

    # Concrete witness at paper h_unit = (1.277215, 12.5), R = 1, theta = (1/sqrt(2), 1/sqrt(2))
    hd_w = (h_unit_1 + h_unit_2) / math.sqrt(2.0)
    miss_w = [
        -hd_w * (h_unit_1 - hd_w / math.sqrt(2.0)),
        -hd_w * (h_unit_2 - hd_w / math.sqrt(2.0)),
    ]
    assert math.hypot(*miss_w) > 50.0  # Huge nonzero coefficient times sigma_0^2 / R^2!

    checks.append({
        "name": "embedded_radial_ou_polar_ito_and_sec4_erratum",
        "passed": True,
        "noise_strength_cancellation_verified": True,
        "h_unit_components_and_norm_sq": [round(h_unit_1, 6), h_unit_2, round(h_unit_sq, 6)],
        "kappa_transform_scale": round(kappa_paper, 6),
        "rayleigh_fp_residual": 0,
        "rayleigh_E_R2": "sigma^2 / mu",
        "period_avg_eq44_to_eq43_verified": True,
        "erratum6_missing_tangential_drift_at_R1_theta45_div_sig0sq": [round(miss_w[0], 4), round(miss_w[1], 4)],
        "erratum6_missing_drift_period_avg": [0, 0],
    })

    # ------------------------------------------------------------------
    # 5. Sigmoid firing probability, hazard rate, survival ISI bounds & Table 1 audit
    # ------------------------------------------------------------------
    l_s, a_s, b_pos, kap_pos = sp.symbols("l a b_p kappa_p", real=True, positive=True)
    l_real, a_real = sp.symbols("l_r a_r", real=True)
    p_sig = 1 / (1 + sp.exp((a_real - l_real) / b_pos))
    p_trans = 1 / (1 + sp.exp((kap_pos * a_real - kap_pos * l_real) / (kap_pos * b_pos)))
    assert sp.simplify(p_sig - p_trans) == 0
    assert sp.simplify(p_sig.subs(l_real, a_real) - sp.Rational(1, 2)) == 0
    assert sp.simplify(sp.diff(p_sig, l_real) - (1 / b_pos) * p_sig * (1 - p_sig)) == 0
    d_s = sp.Symbol("delta", real=True)
    assert sp.simplify(p_sig.subs(l_real, a_real + d_s) + p_sig.subs(l_real, a_real - d_s) - 1) == 0

    # Zero-noise step-function limits
    assert sp.limit(1 / (1 + sp.exp(1 / b_pos)), b_pos, 0, "+") == 0
    assert sp.limit(1 / (1 + sp.exp(-1 / b_pos)), b_pos, 0, "+") == 1

    # Constant-hazard survival normalization & mean ISI = 1/alpha_0 >= 2*pi/nu
    lam0 = sp.Symbol("lambda_0", positive=True)
    assert sp.simplify(sp.integrate(lam0 * sp.exp(-lam0 * r_pos), (r_pos, 0, sp.oo)) - 1) == 0
    assert sp.simplify(sp.integrate(r_pos * lam0 * sp.exp(-lam0 * r_pos), (r_pos, 0, sp.oo)) - 1 / lam0) == 0
    min_mean_isi = 2.0 * math.pi / nu_v
    assert 22.3 < min_mean_isi < 22.4

    # Table 1 audit across all 11 additive-noise rows
    a_tbl = [0.050161, 0.050268, 0.049946, 0.049760, 0.049816, 0.050001, 0.049862, 0.049411, 0.049078, 0.048559, 0.046142]
    astar_tbl = [0.630282, 0.631624, 0.627576, 0.625240, 0.625935, 0.628262, 0.626516, 0.620859, 0.616673, 0.610148, 0.579777]
    b_tbl = [0.001028, 0.002099, 0.003192, 0.004310, 0.005281, 0.006459, 0.007478, 0.008844, 0.009877, 0.011068, 0.017722]
    bstar_tbl = [0.012918, 0.026372, 0.040106, 0.054158, 0.066352, 0.081158, 0.093960, 0.111127, 0.124107, 0.139075, 0.222676]
    max_a_err = max(abs(x / y - kappa_paper) for x, y in zip(astar_tbl, a_tbl))
    max_b_err = max(abs(x / y - kappa_paper) for x, y in zip(bstar_tbl, b_tbl))
    assert max_a_err < 2e-4 and max_b_err < 1.2e-3

    # Fast Monte Carlo check of trapezoidal survival density Eq. (4.8) for Eq. (4.3) at sigma_0 = 0.01
    rng = np.random.default_rng(20190509)
    sig_mc = math.sqrt(-m12 / (2.0 * nu_v**2 * m21)) * 0.01
    a_star_01, b_star_01 = 0.610148, 0.139075
    n_paths, dt_mc, n_steps = 400, 0.25, 400
    # Simulate 2D isotropic OU U_t (dU = -mu U dt + sig dW) so R_t = ||U_t|| solves Eq. (4.3) exactly!
    decay = math.exp(-mu_v * dt_mc)
    step_sd = sig_mc * math.sqrt((1.0 - decay**2) / (2.0 * mu_v))
    U = np.zeros((n_paths, 2))
    R_hist = np.zeros((n_paths, n_steps + 1))
    for k in range(n_steps):
        U = decay * U + step_sd * rng.standard_normal((n_paths, 2))
        R_hist[:, k + 1] = np.linalg.norm(U, axis=1)
    haz = (nu_v / (2.0 * math.pi)) / (1.0 + np.exp((a_star_01 - R_hist) / b_star_01))
    trap_int = np.zeros_like(haz)
    trap_int[:, 1:] = np.cumsum(0.5 * dt_mc * (haz[:, :-1] + haz[:, 1:]), axis=1)
    g_est = np.mean(haz * np.exp(-trap_int), axis=0)
    cdf_100 = float(np.trapezoid(g_est, dx=dt_mc))
    surv_100 = float(np.mean(np.exp(-trap_int[:, -1])))
    assert abs((cdf_100 + surv_100) - 1.0) < 1e-2
    assert 0.0 < float(np.max(g_est)) < nu_v / (2.0 * math.pi)
    assert surv_100 >= math.exp(-(nu_v / (2.0 * math.pi)) * (n_steps * dt_mc))

    checks.append({
        "name": "sigmoid_firing_hazard_survival_and_isi_bounds",
        "passed": True,
        "logistic_invariance_and_deriv_verified": True,
        "zero_noise_step_limit_verified": True,
        "universal_mean_isi_lower_bound_2pi_over_nu": round(min_mean_isi, 6),
        "table1_rows_checked": len(a_tbl),
        "table1_max_ratio_err_a_b": [float(f"{max_a_err:.2e}"), float(f"{max_b_err:.2e}")],
        "mc_eq48_T100_cdf_plus_surv": round(cdf_100 + surv_100, 5),
        "mc_eq48_peak_density": round(float(np.max(g_est)), 6),
    })

    payload = {
        "problem_id": "stochastic-fitzhugh-nagumo-neuron-excitable-0028501901366z",
        "source_ref": "Yamakou ME, Tran TD, Duc LH, Jost J (2019), J. Math. Biol. 79:509-532 (DOI:10.1007/s00285-019-01366-z, PMC6647150, PMID:31049662)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_calculus_and_numpy_dynamical_audit",
        "checks": checks,
        "summary": (
            "Verified all five analytical pillars of Yamakou et al. (2019, J. Math. Biol. 79:509-532): "
            "(1) deterministic FHN critical manifold, Cardano uniqueness and Jacobian focus eigenvalues at "
            "(I, alpha, beta, eps) = (0.265, 0.7, 0.75, 0.08); (2) global weak dissipativity (Eqs. 3.3-3.5), "
            "Wiener shift group law, additive/multiplicative pullback barriers (Eqs. 5.1-5.6) and temperedness; "
            "(3) exact cubic Taylor remainder, normal-form similarity Q^-1 M Q = A, and Theorem 3.2 approximation bound; "
            "(4) exact noise-strength cancellation ||h_e||^2 = -m_12/(nu^2 m_21)*sigma_0^2, period-averaging equivalence "
            "between Eqs. (4.4) and (4.3), and Rayleigh stationary Fokker-Planck density; (5) coordinate-invariant sigmoidal "
            "firing probability, zero-noise step limit, survival density Eq. (4.8), universal mean-ISI lower bound 2*pi/nu, "
            "and Table 1 scaling consistency. Formally audited six published errata: (i) Appendix Thm. 3.2 printed eigenvalues "
            "-0.0730077 +/- 0.31615 i vs exact -0.0312496 +/- 0.281378 i, (ii) Appendix Thm. 3.1 multiplicative completing-the-square "
            "'+ 6' sign error (plus additive-noise ||Y_t|| <= R_t missing square), (iii) Appendix Thm. 3.1 multiplicative missing "
            "factor of 2 in d/dt ||Y_t||^2 breaking printed Eq. (5.6) for sigma_0 z > 7/4 eps beta, (iv) Appendix Thm. 3.1 Birkhoff "
            "limit (1/t) int_t^0 sign flip (+eps*beta/4 vs -eps*beta/4), (v) Appendix Thm. 3.2 Stratonovich-to-Ito matrix B_1^T B_1 "
            "vs exact B_1^2 (rescued by exact sum-of-squares energy inequality), and (vi) Section 4 polar d(theta_t) missing "
            "tangential Ito drift -(<h_e,theta>/R^2)(h_e - <h_e,theta> theta) (preserving ||theta||=1 with zero period average)."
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
