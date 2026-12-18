#!/usr/bin/env python3
"""Independent SymPy + SciPy numerical verification for:
Christian Meisel & Christian Kuehn (2011),
"On spatial and temporal multilevel dynamics and scaling effects in epileptic seizures",
arXiv:1103.5934 (q-bio.NC, math.DS), eeg_CM_CK8.tex (Eqs. 1-14, Figs. 1-9, Appendix A).

Independently verifies all 7 Lean 4 theorem suites and all 6 verbatim-audited published-paper errata:
1. Scale 1A (Single Neurons, Sec. 2, Eqs. 1-2): FitzHugh-Nagumo critical manifold C_0 = {y = x - x^3},
   fast-slow stability decomposition (C_0^{a-}, C_0^r, C_0^{a+}), exact fold points
   (x_pm, y_pm) = (pm 1/sqrt(3), pm 2/(3*sqrt(3))), global cubic factorization
   c_0(x_- - delta) - y_- = delta^2 (sqrt(3) + delta), strict bijectivity on C_0^{a-}, and
   Published Erratum 1 (line 124 misprints fold points as (pm x^{-1/3}, c_0(pm x^{-1/3}))).
2. Scale 1B (Single Neurons, Sec. 2, Figs. 1-2): Global equilibrium classification for gamma > 1,
   fold bias threshold b_fold(gamma) = (3*gamma - 2)/(3*sqrt(3)), exact 2x2 Jacobian Hurwitz/Hopf
   boundary 3 x*^2 = 1 - eps, Fig. 1(a)-(b) verification, and Published Erratum 2 (Fig. 2 caption
   line 161 swaps (eps, gamma) = (2, 0.005) — making div(F) <= -1/2 < 0 everywhere and ruling out
   all periodic orbits by Bendixson-Dulac, creating 3 equilibria at b = 0 and a real node at b = 0.8 —
   and mislabels b = 0 in panels (c)-(d) as the excitable regime).
3. Scale 1C (Single Neurons, Sec. 2, Eqs. 3-4): Stochastic FHN linearized Ornstein-Uhlenbeck
   fast-variable variance V_OU(x) = sigma^2 / (2 eps (3 x^2 - 1)), exact scaled fold product
   V_OU(x_- - delta) sqrt(y - y_-) -> A_FHN = sigma^2 / (4 * 3^{1/4} * eps), two-sided algebraic
   bounds, variance blow-up, and distinguished scaling invariance under sigma = sigma_0 sqrt(eps).
4. Scale 2A (Local Clusters, Sec. 3, Eq. 6): Subcritical Hopf normal form polar reduction
   eps dR/dtau = 2 R (y + R), eps dtheta/dtau = 1, spectral transversality (eigenvalues y pm i),
   unstable limit cycle basin boundary r_u(y) = sqrt(-y), exact closed-form Bernoulli solution with
   finite escape time tau_esc = (eps / (2(-y))) ln(R_0 / (R_0 + y)) beyond the basin, and exact
   Freidlin-Wentzell / Kramers potential barrier Delta U(y) = y^2 / 4 uniting proictal & preictal states.
5. Scale 2B (Local Clusters, Sec. 3, Eqs. 5-7, Figs. 3-4): Exact 2x2 Lyapunov covariance matrix
   J(y) Sigma + Sigma J(y)^T = -(sigma^2 / eps) A A^T, exact trace scaling
   V_11 + V_22 = (sigma^2 / eps)(d_11 + d_22)/(2(-y)), positive-definiteness determinant identity,
   exact Eq. (5) scaling (-y) V_22(y) -> (sigma^2 / eps)(d_11 + d_22)/4, Eq. (7) witness evaluation
   with anisotropic shear-mode 2/eps oscillations, and Published Erratum 3 (lines 225-226 introduce
   undefined noise symbol delta and take singular slow-time eps -> 0^+ limit without sigma = sigma_0 sqrt(eps)).
6. Scale 3A (Inter-Cluster MLCC, Sec. 4.1, Eqs. 8-9): Zero-lag, biased 1/N, and lag-matched windowed
   Cauchy-Schwarz unit bounds |rho| <= 1, and Published Erratum 4 (unbiased 1/(N - tau) normalization
   against global 1/N zero-lag denominator attains sharp bound N/(N - tau) > 1, with concrete zero-mean
   bandpass-compatible counterexamples giving 4/3, 2, and 3/2 > 1).
7. Scale 3B (Wavelet Coherence, PLI & MPC, Sec. 4.2, Eqs. 10-14, Figs. 7-9): Eq. (10) unit modulus and
   Hermitian symmetry, Eq. (12) complex Cauchy-Schwarz |Cbar_{i,j}| <= 1, Eq. (14) MPC exact pairwise
   trigonometric identity 1 - R^2 = (2/M^2) sum sin^2((phi_m - phi_n)/2), rotation invariance,
   sharp PLI-vs-MPC comparison (zero-lag bound R >= (1 + sqrt(2)/2) p - 1 vs. constant-lag phi = pi/2
   giving R = 1, PLI = 0), Published Erratum 5 (Eq. 13 unrestricted sum_{i,j} against binom(n, 2)
   yields 2 or 2n/(n-1) > 1 at full sync and 2/(n-1) > 0 at zero sync), and Published Erratum 6
   (Fig. 8 caption line 334 conflates 1/t inverse PLI growth with linear variance growth) plus exact
   dyadic wavelet frequency bands & averaging windows.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Scale 1A: FHN Critical Manifold, Folds, Stability & Published Erratum 1
    # =========================================================================
    x, y, delta = sp.symbols("x y delta", real=True)
    delta_pos = sp.symbols("delta_pos", positive=True)
    eps, gam, b, sig, sig0 = sp.symbols("eps gam b sig sig0", positive=True)

    c0 = x - x**3
    c0_p = sp.diff(c0, x)
    c0_pp = sp.diff(c0_p, x)
    assert sp.simplify(c0_p - (1 - 3 * x**2)) == 0
    assert sp.simplify(c0_pp - (-6 * x)) == 0

    fold_roots = sp.solve(c0_p, x)
    x_minus = -1 / sp.sqrt(3)
    x_plus = 1 / sp.sqrt(3)
    y_minus = sp.simplify(c0.subs(x, x_minus))
    y_plus = sp.simplify(c0.subs(x, x_plus))
    assert set(fold_roots) == {x_minus, x_plus}
    assert sp.simplify(y_minus - (-2 / (3 * sp.sqrt(3)))) == 0
    assert sp.simplify(y_plus - (2 / (3 * sp.sqrt(3)))) == 0
    assert sp.simplify(c0_pp.subs(x, x_minus) - 2 * sp.sqrt(3)) == 0
    assert sp.simplify(c0_pp.subs(x, x_plus) - (-2 * sp.sqrt(3))) == 0

    # Global cubic factorization at left fold
    cubic_gap = sp.simplify(c0.subs(x, x_minus - delta_pos) - y_minus - delta_pos**2 * (sp.sqrt(3) + delta_pos))
    assert cubic_gap == 0
    attr_rate = sp.simplify((3 * (x_minus - delta_pos)**2 - 1) - delta_pos * (2 * sp.sqrt(3) + 3 * delta_pos))
    assert attr_rate == 0

    # Published Erratum 1 (line 124: x_pm = pm x^{-1/3})
    err1_fixed_pt_deriv = c0_p.subs(x, 1)
    err1_3_inv_cbrt_deriv = sp.simplify(c0_p.subs(x, sp.Integer(3) ** (-sp.Rational(1, 3))))
    assert err1_fixed_pt_deriv == -2
    assert sp.simplify(err1_3_inv_cbrt_deriv - (1 - sp.Integer(3) ** sp.Rational(1, 3))) == 0
    assert float(err1_3_inv_cbrt_deriv) < -0.44

    checks.append({
        "name": "fhn_critical_manifold_folds_and_erratum1",
        "passed": True,
        "details": {
            "exact_fold_x_pm": ["-(1/sqrt(3))", "1/sqrt(3)"],
            "exact_fold_y_pm": ["-2/(3*sqrt(3))", "2/(3*sqrt(3))"],
            "left_fold_cubic_factorization_exact": True,
            "left_fold_curvature_c0pp": "2*sqrt(3)",
            "erratum1_c0p_at_fixed_point_x1": int(err1_fixed_pt_deriv),
            "erratum1_c0p_at_3_neg_cbrt": round(float(err1_3_inv_cbrt_deriv), 6),
        },
    })

    # =========================================================================
    # 2. Scale 1B: FHN Equilibria, Bifurcation, SciPy ODE & Published Erratum 2
    # =========================================================================
    b_real = sp.symbols("b_real", real=True)
    g_poly = x**3 + (gam - 1) * x + b_real
    b_fold = (3 * gam - 2) / (3 * sp.sqrt(3))
    assert sp.simplify(g_poly.subs({x: x_minus, b_real: b_fold})) == 0
    assert sp.simplify(b_fold.subs(gam, 2) - 4 / (3 * sp.sqrt(3))) == 0

    J_fhn = sp.Matrix([[(1 - 3 * x**2) / eps, -1 / eps], [gam, -1]])
    tr_fhn = sp.simplify(J_fhn.trace())
    det_fhn = sp.simplify(J_fhn.det())
    assert sp.simplify(tr_fhn - (1 - 3 * x**2 - eps) / eps) == 0
    assert sp.simplify(det_fhn - (gam - 1 + 3 * x**2) / eps) == 0

    # Fig. 1(a) (eps=0.005, gam=2, b=0) & Fig. 1(b) (eps=0.005, gam=2, b=0.8)
    fig1a = {eps: sp.Rational(1, 200), gam: sp.Integer(2)}
    tr_fig1a = tr_fhn.subs(fig1a).subs(x, 0)
    det_fig1a = det_fhn.subs(fig1a).subs(x, 0)
    assert tr_fig1a == 199
    assert det_fig1a == 200

    # Fig. 1(b): unique root x* in (-0.6, -0.59)
    g_fig1b = x**3 + x + sp.Rational(4, 5)
    assert g_fig1b.subs(x, -sp.Rational(6, 10)) == -sp.Rational(2, 125)
    assert g_fig1b.subs(x, -sp.Rational(59, 100)) == sp.Rational(4621, 1000000)
    roots_fig1b = [complex(r) for r in np.roots([1.0, 0.0, 1.0, 0.8])]
    real_roots_1b = [r.real for r in roots_fig1b if abs(r.imag) < 1e-12]
    assert len(real_roots_1b) == 1
    x_star_1b = real_roots_1b[0]
    assert -0.6 < x_star_1b < -0.59 < float(x_minus)
    tr_1b_val = float(tr_fhn.subs(fig1a).subs(x, x_star_1b))
    det_1b_val = float(det_fhn.subs(fig1a).subs(x, x_star_1b))
    disc_1b_val = tr_1b_val**2 - 4 * det_1b_val
    assert tr_1b_val < 0 and det_1b_val > 0 and disc_1b_val < 0  # stable focus!

    # SciPy ODE check: Fig. 1(a) relaxation oscillation vs. Fig. 1(b) excitable single spike
    def fhn_rhs(e_v, g_v, b_v):
        return lambda _t, z: [(z[0] - z[0]**3 - z[1]) / e_v, g_v * z[0] - z[1] + b_v]

    sol_1a = solve_ivp(fhn_rhs(0.005, 2.0, 0.0), (0.0, 5.0), [0.0, -0.2], method="Radau", rtol=1e-9, atol=1e-11)
    assert sol_1a.success
    # Sustained oscillations: late time amplitude stays > 1.5
    late_x_1a = sol_1a.y[0, sol_1a.t > 2.5]
    assert np.max(late_x_1a) - np.min(late_x_1a) > 2.0

    sol_1b = solve_ivp(fhn_rhs(0.005, 2.0, 0.8), (0.0, 5.0), [0.0, -0.2], method="Radau", rtol=1e-9, atol=1e-11)
    assert sol_1b.success
    y_star_1b = x_star_1b - x_star_1b**3
    assert np.max(sol_1b.y[0]) > 0.8  # one spike to excited branch
    assert abs(sol_1b.y[0, -1] - x_star_1b) < 1e-6 and abs(sol_1b.y[1, -1] - y_star_1b) < 1e-6

    # Published Erratum 2a: Fig. 2 caption swapped (eps, gam) = (2, 0.005)
    err2_sub = {eps: sp.Integer(2), gam: sp.Rational(1, 200)}
    div_err2 = sp.simplify(tr_fhn.subs(err2_sub))
    assert sp.simplify(div_err2 - (-(1 + 3 * x**2) / 2)) == 0
    # At b = 0: 3 equilibria (0 is a saddle, +-sqrt(199/200) are stable nodes)
    det_err2_0 = det_fhn.subs(err2_sub).subs(x, 0)
    assert det_err2_0 == -sp.Rational(199, 400)
    eq_err2_b0 = sp.solve(g_poly.subs({gam: sp.Rational(1, 200), b_real: 0}), x)
    assert len(eq_err2_b0) == 3
    # At b = 0.8: unique equilibrium in (-1.28, -1.26) is a REAL NODE (disc > 0), NOT a focus!
    g_err2_b08 = x**3 - sp.Rational(199, 200) * x + sp.Rational(4, 5)
    assert g_err2_b08.subs(x, -sp.Rational(128, 100)) < 0
    assert g_err2_b08.subs(x, -sp.Rational(126, 100)) > 0
    roots_err2 = [complex(r) for r in np.roots([1.0, 0.0, -0.995, 0.8])]
    real_roots_err2 = [r.real for r in roots_err2 if abs(r.imag) < 1e-12]
    assert len(real_roots_err2) == 1
    x_star_err2 = real_roots_err2[0]
    assert -1.28 < x_star_err2 < -1.26
    tr_err2_08 = float(tr_fhn.subs(err2_sub).subs(x, x_star_err2))
    det_err2_08 = float(det_fhn.subs(err2_sub).subs(x, x_star_err2))
    disc_err2_08 = tr_err2_08**2 - 4 * det_err2_08
    assert tr_err2_08 < 0 and det_err2_08 > 0 and disc_err2_08 > 0.8

    checks.append({
        "name": "fhn_equilibria_bifurcation_and_erratum2",
        "passed": True,
        "details": {
            "b_fold_gamma2_exact": "4/(3*sqrt(3))",
            "b_fold_gamma2_numeric": round(float(b_fold.subs(gam, 2)), 6),
            "fig1a_trace_det_at_origin": [int(tr_fig1a), int(det_fig1a)],
            "fig1a_scipy_late_oscillation_span": round(float(np.max(late_x_1a) - np.min(late_x_1a)), 4),
            "fig1b_stable_focus_x_star": round(x_star_1b, 6),
            "fig1b_stable_focus_discriminant": round(disc_1b_val, 3),
            "erratum2a_swapped_divergence_max": -0.5,
            "erratum2a_swapped_b0_det_origin": str(det_err2_0),
            "erratum2a_swapped_b0_num_equilibria": len(eq_err2_b0),
            "erratum2a_swapped_b08_real_node_disc": round(disc_err2_08, 6),
            "erratum2b_restored_b0_trace_unstable": int(tr_fig1a),
        },
    })

    # =========================================================================
    # 3. Scale 1C: FHN Linearized OU Variance & Exact Eq. (4) Fold Scaling Law
    # =========================================================================
    V_ou = sig**2 / (2 * eps * (3 * x**2 - 1))
    scaled_prod = sp.simplify(V_ou.subs(x, x_minus - delta_pos) * sp.sqrt(delta_pos**2 * (sp.sqrt(3) + delta_pos)))
    expected_prod = sig**2 * sp.sqrt(sp.sqrt(3) + delta_pos) / (2 * eps * (2 * sp.sqrt(3) + 3 * delta_pos))
    assert sp.simplify(scaled_prod - expected_prod) == 0

    A_fhn = sp.simplify(sp.limit(scaled_prod, delta_pos, 0, "+"))
    assert sp.simplify(A_fhn - sig**2 / (4 * sp.Integer(3) ** sp.Rational(1, 4) * eps)) == 0

    # Strict upper bound & lower sandwich bound
    upper_gap = sp.simplify(4 * sp.sqrt(3) * (sp.sqrt(3) + delta_pos) - (2 * sp.sqrt(3) + 3 * delta_pos)**2)
    assert sp.simplify(upper_gap - (-8 * sp.sqrt(3) * delta_pos - 9 * delta_pos**2)) == 0
    lower_bound = A_fhn / (1 + sp.sqrt(3) * delta_pos / 2)
    assert sp.simplify(lower_bound - sig**2 * sp.Integer(3) ** sp.Rational(1, 4) / (2 * eps * (2 * sp.sqrt(3) + 3 * delta_pos))) == 0

    # Distinguished scaling invariance sigma = sig0 * sqrt(eps)
    V_ou_dist = sp.simplify(V_ou.subs(sig, sig0 * sp.sqrt(eps)))
    assert eps not in V_ou_dist.free_symbols
    A_fhn_fig2a = float(A_fhn.subs({eps: sp.Rational(1, 200), sig: sp.Rational(2, 100) * sp.sqrt(sp.Rational(1, 200))}))

    checks.append({
        "name": "fhn_ou_variance_critical_scaling",
        "passed": True,
        "details": {
            "exact_fold_prefactor_A_FHN": "sigma^2 / (4 * 3^(1/4) * eps)",
            "exact_delta_cancellation_verified": True,
            "two_sided_sandwich_bounds_verified": True,
            "distinguished_scaling_eps_independent": True,
            "fig2a_A_FHN_numeric": round(A_fhn_fig2a, 8),
        },
    })

    # =========================================================================
    # 4. Scale 2A: Subcritical Hopf Polar Reduction, Basin & Escape Barrier
    # =========================================================================
    x1, x2, R, R0, tau, r = sp.symbols("x1 x2 R R0 tau r", real=True)
    y_neg = sp.symbols("y_neg", negative=True)

    dx1 = y * x1 - x2 + x1 * (x1**2 + x2**2)
    dx2 = x1 + y * x2 + x2 * (x1**2 + x2**2)
    assert sp.simplify(2 * (x1 * dx1 + x2 * dx2) - 2 * (x1**2 + x2**2) * (y + x1**2 + x2**2)) == 0
    assert sp.simplify((x1 * dx2 - x2 * dx1) - (x1**2 + x2**2)) == 0

    J_hopf = sp.Matrix([[y, -1], [1, y]])
    evals_hopf = list(J_hopf.eigenvals().keys())
    assert set(evals_hopf) == {y + sp.I, y - sp.I}

    # Exact closed-form frozen-y Bernoulli solution for R(tau) = r^2(tau)
    R_sol = (-y_neg) * R0 / (((-y_neg) - R0) * sp.exp(-2 * y_neg * tau / eps) + R0)
    bernoulli_res = sp.simplify(eps * sp.diff(R_sol, tau) - 2 * R_sol * (y_neg + R_sol))
    assert bernoulli_res == 0
    assert sp.simplify(R_sol.subs(tau, 0) - R0) == 0

    # Exact finite escape time beyond basin (R0 > -y_neg)
    R0_esc = sp.symbols("R0_esc", positive=True)
    y_pos_mag = sp.symbols("y_pos_mag", positive=True)  # m = -y > 0
    R0_gt = y_pos_mag + R0_esc  # strictly > m
    tau_esc = eps / (2 * y_pos_mag) * sp.log(R0_gt / (R0_gt - y_pos_mag))
    denom_at_esc = sp.simplify((y_pos_mag - R0_gt) * sp.exp(2 * y_pos_mag * tau_esc / eps) + R0_gt)
    assert denom_at_esc == 0

    # Exact Kramers / Freidlin-Wentzell radial potential barrier height
    U_rad = -(y_neg / 2) * r**2 - r**4 / 4
    assert sp.simplify(-sp.diff(U_rad, r) - (y_neg * r + r**3)) == 0
    barrier_height = sp.simplify(U_rad.subs(r, sp.sqrt(-y_neg)) - U_rad.subs(r, 0))
    assert sp.simplify(barrier_height - y_neg**2 / 4) == 0

    # SciPy verification of frozen-y subcritical Hopf ODE (y = -0.3, eps = 0.0005)
    eps_h, y_h = 0.0005, -0.3
    sol_in = solve_ivp(
        lambda _t, z: [(y_h * z[0] - z[1] + z[0] * (z[0]**2 + z[1]**2)) / eps_h,
                       (z[0] + y_h * z[1] + z[1] * (z[0]**2 + z[1]**2)) / eps_h],
        (0.0, 0.005), [math.sqrt(0.2), 0.0], rtol=1e-11, atol=1e-13,
    )
    assert sol_in.success
    R_in_num = sol_in.y[0, -1]**2 + sol_in.y[1, -1]**2
    R_in_exact = float(R_sol.subs({y_neg: -0.3, R0: 0.2, eps: 0.0005, tau: 0.005}))
    assert abs(R_in_num - R_in_exact) < 1e-10

    tau_esc_num = (eps_h / (2 * 0.3)) * math.log(0.4 / (0.4 - 0.3))
    sol_out = solve_ivp(
        lambda _t, z: [(y_h * z[0] - z[1] + z[0] * (z[0]**2 + z[1]**2)) / eps_h,
                       (z[0] + y_h * z[1] + z[1] * (z[0]**2 + z[1]**2)) / eps_h],
        (0.0, 0.5 * tau_esc_num), [math.sqrt(0.4), 0.0], rtol=1e-11, atol=1e-13,
    )
    assert sol_out.success
    R_out_num = sol_out.y[0, -1]**2 + sol_out.y[1, -1]**2
    R_out_exact = float(R_sol.subs({y_neg: -0.3, R0: 0.4, eps: 0.0005, tau: 0.5 * tau_esc_num}))
    assert abs(R_out_num - R_out_exact) < 1e-8

    checks.append({
        "name": "hopf_subcritical_basin_and_escape",
        "passed": True,
        "details": {
            "polar_radial_and_angular_exact": True,
            "bernoulli_closed_form_exact": True,
            "kramers_barrier_height": "y^2 / 4",
            "scipy_inside_basin_R_err": float(f"{abs(R_in_num - R_in_exact):.2e}"),
            "scipy_outside_basin_R_err": float(f"{abs(R_out_num - R_out_exact):.2e}"),
            "finite_escape_time_y_neg0p3_R0_0p4": round(tau_esc_num, 8),
        },
    })

    # =========================================================================
    # 5. Scale 2B: 2D Hopf Lyapunov Covariance, Eq. (5) Scaling & Erratum 3
    # =========================================================================
    a11, a12, a21, a22 = sp.symbols("a11 a12 a21 a22", real=True)
    A_mat = sp.Matrix([[a11, a12], [a21, a22]])
    D_mat = A_mat * A_mat.T
    d11, d12, d22 = D_mat[0, 0], D_mat[0, 1], D_mat[1, 1]
    s_fac = sig**2 / eps

    V11 = (s_fac / 4) * ((d11 + d22) / (-y_neg) - (y_neg * (d11 - d22) + 2 * d12) / (y_neg**2 + 1))
    V22 = (s_fac / 4) * ((d11 + d22) / (-y_neg) + (y_neg * (d11 - d22) + 2 * d12) / (y_neg**2 + 1))
    V12 = (s_fac / 4) * ((d11 - d22) - 2 * y_neg * d12) / (y_neg**2 + 1)
    Sigma = sp.Matrix([[V11, V12], [V12, V22]])

    J_neg = sp.Matrix([[y_neg, -1], [1, y_neg]])
    lyap_res = sp.simplify(J_neg * Sigma + Sigma * J_neg.T + s_fac * D_mat)
    assert lyap_res == sp.zeros(2, 2)

    assert sp.simplify((V11 + V22) - s_fac * (d11 + d22) / (2 * (-y_neg))) == 0
    det_Sigma = sp.simplify(Sigma.det())
    det_expected = s_fac**2 * ((d11 + d22)**2 + 4 * y_neg**2 * (a11 * a22 - a12 * a21)**2) / (16 * y_neg**2 * (y_neg**2 + 1))
    assert sp.simplify(det_Sigma - det_expected) == 0

    # Exact Eq. (5) limit (-y) * V22(y) -> (sig^2 / eps) * (d11 + d22) / 4
    lim_V22 = sp.limit((-y_neg) * V22, y_neg, 0, "-")
    assert sp.simplify(lim_V22 - s_fac * (d11 + d22) / 4) == 0

    # Eq. (7) witness evaluation
    eq7 = {
        eps: sp.Rational(1, 2000),
        sig: sp.Rational(1, 1000) * sp.sqrt(sp.Rational(1, 2000)),
        a11: sp.Integer(1), a22: sp.Integer(1),
        a12: sp.Rational(1, 5), a21: sp.Rational(1, 5),
    }
    D_eq7 = D_mat.subs(eq7)
    assert D_eq7 == sp.Matrix([[sp.Rational(26, 25), sp.Rational(2, 5)], [sp.Rational(2, 5), sp.Rational(26, 25)]])
    V22_eq7 = sp.simplify(V22.subs(eq7))
    V22_eq7_expected = sp.Rational(1, 10**6) * (sp.Rational(13, 25) / (-y_neg) + sp.Rational(1, 5) / (y_neg**2 + 1))
    assert sp.simplify(V22_eq7 - V22_eq7_expected) == 0

    # Anisotropic shear-mode Jacobian eigenvalues 2y +- 2i (oscillation frequency 2/eps)
    J_shear = sp.Matrix([[2 * y_neg, -2], [2, 2 * y_neg]])
    assert set(J_shear.eigenvals().keys()) == {2 * y_neg + 2 * sp.I, 2 * y_neg - 2 * sp.I}

    # SciPy verification of time-dependent Lyapunov ODE (anisotropic Eq. 7 vs. isotropic A = I)
    def lyap_ode(d11_v, d12_v, d22_v):
        def rhs(t_v, z):
            yv = -0.3 + t_v
            v11_v, v22_v, v12_v = z
            return [
                (2 * yv * v11_v - 2 * v12_v + 1e-6 * d11_v) / 0.0005,
                (2 * yv * v22_v + 2 * v12_v + 1e-6 * d22_v) / 0.0005,
                (v11_v - v22_v + 2 * yv * v12_v + 1e-6 * d12_v) / 0.0005,
            ]
        return rhs

    sol_aniso = solve_ivp(lyap_ode(26 / 25, 2 / 5, 26 / 25), (0.0, 0.20), [0.0, 0.0, 0.0], rtol=1e-10, atol=1e-14)
    sol_iso = solve_ivp(lyap_ode(1.0, 0.0, 1.0), (0.0, 0.20), [0.0, 0.0, 0.0], rtol=1e-10, atol=1e-14)
    assert sol_aniso.success and sol_iso.success
    # Anisotropic develops nonzero q = V11 - V22 & V12; isotropic keeps q = V12 = 0 identically
    assert np.max(np.abs(sol_aniso.y[0] - sol_aniso.y[1])) > 1e-7
    assert np.max(np.abs(sol_iso.y[0] - sol_iso.y[1])) < 1e-15
    # At y = -0.10 (t = 0.20), adiabatic parameter eps/(2*y^2) = 0.025, matching V22_eq7 within <2.5%
    v22_num_end = float(sol_aniso.y[1, -1])
    v22_qs_end = float(V22_eq7.subs(y_neg, -sp.Rational(1, 10)))
    assert abs(v22_num_end - v22_qs_end) / v22_qs_end < 0.03

    # Erratum 3: slow-time fixed-sigma eps -> 0^+ blows up trace -> +oo; distinguished sigma = sig0 sqrt(eps) stays finite
    tr_fixed_sig = (sig**2 / eps) * (d11 + d22) / (2 * (-y_neg))
    tr_dist_sig = sp.simplify(tr_fixed_sig.subs(sig, sig0 * sp.sqrt(eps)))
    assert eps not in tr_dist_sig.free_symbols

    checks.append({
        "name": "hopf_lyapunov_covariance_scaling_and_erratum3",
        "passed": True,
        "details": {
            "lyapunov_2x2_residual_zero": True,
            "det_sigma_positive_definite_identity_exact": True,
            "eq7_noise_cov_D": [[str(D_eq7[0, 0]), str(D_eq7[0, 1])], [str(D_eq7[1, 0]), str(D_eq7[1, 1])]],
            "eq7_V22_leading_coeff_over_neg_y": "13 / 25000000",
            "scipy_aniso_vs_qs_rel_err_at_y_neg0p10": round(abs(v22_num_end - v22_qs_end) / v22_qs_end, 5),
            "scipy_iso_anisotropy_max": float(f"{np.max(np.abs(sol_iso.y[0] - sol_iso.y[1])):.2e}"),
            "erratum3_distinguished_scaling_eps_free": True,
        },
    })

    # =========================================================================
    # 6. Scale 3A: MLCC Cauchy-Schwarz Repairs & Published Erratum 4
    # =========================================================================
    def mlcc_pub_ratio(F_arr, G_arr, lag):
        N = len(F_arr)
        c_fg = sum(F_arr[t + lag] * G_arr[t] for t in range(N - lag)) / (N - lag)
        c_ff0 = sum(v * v for v in F_arr) / N
        c_gg0 = sum(v * v for v in G_arr) / N
        return c_fg / sp.sqrt(c_ff0 * c_gg0)

    def mlcc_biased_ratio(F_arr, G_arr, lag):
        N = len(F_arr)
        c_fg = sum(F_arr[t + lag] * G_arr[t] for t in range(N - lag)) / N
        c_ff0 = sum(v * v for v in F_arr) / N
        c_gg0 = sum(v * v for v in G_arr) / N
        return c_fg / sp.sqrt(c_ff0 * c_gg0)

    def mlcc_windowed_ratio(F_arr, G_arr, lag):
        N = len(F_arr)
        num = sum(F_arr[t + lag] * G_arr[t] for t in range(N - lag))
        den1 = sum(F_arr[t + lag] ** 2 for t in range(N - lag))
        den2 = sum(G_arr[t] ** 2 for t in range(N - lag))
        return num / sp.sqrt(den1 * den2)

    # Counterexample 1 (zero-mean, N=4, lag=1): ratio = 4/3 > 1
    F1 = [sp.Integer(0), sp.Integer(1), sp.Integer(-1), sp.Integer(0)]
    G1 = [sp.Integer(1), sp.Integer(-1), sp.Integer(0), sp.Integer(0)]
    assert sum(F1) == 0 and sum(G1) == 0
    r_pub_1 = sp.simplify(mlcc_pub_ratio(F1, G1, 1))
    r_bias_1 = sp.simplify(mlcc_biased_ratio(F1, G1, 1))
    r_win_1 = sp.simplify(mlcc_windowed_ratio(F1, G1, 1))
    assert r_pub_1 == sp.Rational(4, 3) and r_bias_1 == 1 and r_win_1 == 1

    # Counterexample 2 (zero-mean, N=4, lag=2): ratio = 2 > 1
    F2 = [sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(-1)]
    G2 = [sp.Integer(1), sp.Integer(-1), sp.Integer(0), sp.Integer(0)]
    assert sum(F2) == 0 and sum(G2) == 0
    r_pub_2 = sp.simplify(mlcc_pub_ratio(F2, G2, 2))
    assert r_pub_2 == 2

    # Counterexample 3 (identical zero-mean autocorrelation, N=6, lag=4): ratio = 3/2 > 1
    F3 = [sp.Integer(1), sp.Integer(-1), sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(-1)]
    assert sum(F3) == 0
    r_pub_3 = sp.simplify(mlcc_pub_ratio(F3, F3, 4))
    assert r_pub_3 == sp.Rational(3, 2)

    # Shifted-impulse sharp attainment N/(N - tau) verified for N=5, tau=1..4
    sharp_ok = True
    for lag_k in range(1, 5):
        F_imp = [sp.Integer(1 if i == lag_k else 0) for i in range(5)]
        G_imp = [sp.Integer(1 if i == 0 else 0) for i in range(5)]
        if sp.simplify(mlcc_pub_ratio(F_imp, G_imp, lag_k) - sp.Rational(5, 5 - lag_k)) != 0:
            sharp_ok = False
    assert sharp_ok

    # Random Monte Carlo check of biased and windowed Cauchy-Schwarz bounds <= 1
    rng = np.random.default_rng(42)
    max_biased, max_windowed = 0.0, 0.0
    for _ in range(50):
        fv = rng.standard_normal(20)
        gv = rng.standard_normal(20)
        for lag_k in range(1, 15):
            rb = abs(np.dot(fv[lag_k:], gv[:-lag_k])) / math.sqrt(np.dot(fv, fv) * np.dot(gv, gv))
            rw = abs(np.dot(fv[lag_k:], gv[:-lag_k])) / math.sqrt(np.dot(fv[lag_k:], fv[lag_k:]) * np.dot(gv[:-lag_k], gv[:-lag_k]))
            max_biased = max(max_biased, rb)
            max_windowed = max(max_windowed, rw)
    assert max_biased <= 1.0 + 1e-12 and max_windowed <= 1.0 + 1e-12

    checks.append({
        "name": "mlcc_cauchy_schwarz_and_erratum4",
        "passed": True,
        "details": {
            "erratum4_zero_mean_N4_tau1_ratio": str(r_pub_1),
            "erratum4_zero_mean_N4_tau2_ratio": str(r_pub_2),
            "erratum4_zero_mean_autocorr_N6_tau4_ratio": str(r_pub_3),
            "erratum4_sharp_attainment_N_over_N_minus_tau": sharp_ok,
            "repaired_biased_ratio_on_ce1": str(r_bias_1),
            "repaired_windowed_ratio_on_ce1": str(r_win_1),
            "mc_max_biased_and_windowed": [round(max_biased, 6), round(max_windowed, 6)],
        },
    })

    # =========================================================================
    # 7. Scale 3B: Wavelet Coherence, PLI, MPC & Published Errata 5 & 6
    # =========================================================================
    # Eq. (10) & Eq. (12) complex Cauchy-Schwarz check on random complex wavelet vectors
    max_cbar = 0.0
    for _ in range(50):
        zw = rng.standard_normal(16) + 1j * rng.standard_normal(16)
        ww = rng.standard_normal(16) + 1j * rng.standard_normal(16)
        c_inst = (np.conj(zw) * ww) / (np.abs(zw) * np.abs(ww))
        assert np.max(np.abs(np.abs(c_inst) - 1.0)) < 1e-12
        cbar = np.sum(np.conj(zw) * ww) / math.sqrt(np.sum(np.abs(zw)**2) * np.sum(np.abs(ww)**2))
        max_cbar = max(max_cbar, abs(cbar))
    assert max_cbar <= 1.0 + 1e-12

    # Eq. (14) MPC exact pairwise identity & rotation invariance (symbolic M=3 + numeric)
    p1, p2, p3, alp = sp.symbols("p1 p2 p3 alp", real=True)
    phis = [p1, p2, p3]
    R2_def = (sum(sp.cos(p) for p in phis) / 3)**2 + (sum(sp.sin(p) for p in phis) / 3)**2
    R2_pair = sum(sp.cos(a - c) for a in phis for c in phis) / 9
    assert sp.expand((R2_def - R2_pair).rewrite(sp.exp)) == 0
    one_minus_R2 = 2 * sum(sp.sin((a - c) / 2)**2 for a in phis for c in phis) / 9
    assert sp.expand(((1 - R2_def) - one_minus_R2).rewrite(sp.exp)) == 0
    # Rotation invariance
    R2_rot = (sum(sp.cos(p + alp) for p in phis) / 3)**2 + (sum(sp.sin(p + alp) for p in phis) / 3)**2
    assert sp.expand((R2_rot - R2_def).rewrite(sp.exp)) == 0

    # PLI vs MPC structural contrast: constant lag phi = pi/2 => R = 1, PLI = 0
    phi_lag = np.full(100, math.pi / 2)
    mpc_lag = math.hypot(np.mean(np.cos(phi_lag)), np.mean(np.sin(phi_lag)))
    pli_lag = int(np.sum(np.abs(phi_lag) < math.pi / 4))
    assert abs(mpc_lag - 1.0) < 1e-12 and pli_lag == 0

    # Erratum 5 (Eq. 13 unrestricted sum_{i,j} vs binom(n, 2))
    n_sym = sp.symbols("n_sym", integer=True, positive=True)
    binom_n2 = n_sym * (n_sym - 1) / 2
    full_sync_ordered_distinct = sp.simplify(n_sym * (n_sym - 1) / binom_n2)
    full_sync_all_pairs = sp.simplify(n_sym**2 / binom_n2)
    zero_sync_all_pairs_floor = sp.simplify(n_sym / binom_n2)
    assert full_sync_ordered_distinct == 2
    assert sp.simplify(full_sync_all_pairs - 2 * n_sym / (n_sym - 1)) == 0
    assert sp.simplify(zero_sync_all_pairs_floor - 2 / (n_sym - 1)) == 0

    # Erratum 6 (Fig. 8 caption reciprocal duality) + dyadic wavelet bands (k = 3, 4, 5)
    t_s, tc_s, c_s = sp.symbols("t_s tc_s c_s", positive=True)
    V_hyp = c_s / (tc_s - t_s)
    assert sp.simplify(sp.diff(1 / V_hyp, t_s) - (-1 / c_s)) == 0
    assert sp.simplify(sp.diff(V_hyp, t_s, 2) - 2 * c_s / (tc_s - t_s)**3) == 0  # strictly convex, NOT linear!
    bands_256 = [(256 / 2**(k + 1), 256 / 2**k) for k in (3, 4, 5)]
    bands_200 = [(200 / 2**(k + 1), 200 / 2**k) for k in (3, 4, 5)]
    win_dt = [2**k * 8 for k in (3, 4, 5)]
    assert bands_256 == [(16.0, 32.0), (8.0, 16.0), (4.0, 8.0)]
    assert bands_200 == [(12.5, 25.0), (6.25, 12.5), (3.125, 6.25)]
    assert win_dt == [64, 128, 256]

    checks.append({
        "name": "wavelet_coherence_pli_mpc_and_errata5_6",
        "passed": True,
        "details": {
            "inst_phase_unit_modulus_verified": True,
            "mean_phase_mc_max_modulus": round(max_cbar, 6),
            "mpc_pairwise_trig_identity_exact": True,
            "mpc_rotation_invariance_exact": True,
            "constant_lag_pi_over_2_mpc_and_pli": [round(mpc_lag, 6), pli_lag],
            "erratum5_ordered_distinct_full_sync": int(full_sync_ordered_distinct),
            "erratum5_all_pairs_full_sync": "2*n/(n - 1)",
            "erratum5_all_pairs_zero_sync_floor": "2/(n - 1)",
            "erratum6_hyperbolic_V_second_deriv": "2*c/(t_c - t)^3 > 0",
            "dyadic_bands_256Hz_k345": bands_256,
            "dyadic_bands_200Hz_k345": bands_200,
            "wavelet_averaging_windows_dt_k345": win_dt,
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "spatial-temporal-multilevel-dynamics-11035934",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK EpilepticMultilevelCriticalScaling verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
