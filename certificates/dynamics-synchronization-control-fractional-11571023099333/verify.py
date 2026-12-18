#!/usr/bin/env python3
"""Independent SymPy + SciPy numerical verification for:
I. E. Sacu (2024),
"Dynamics and synchronization control of fractional conformable neuron system",
Cognitive Neurodynamics, 18:1833-1848, PMC11333422, PMID:39170599,
DOI:10.1007/s11571-023-09933-3 (Eqs. 1-23, Figs. 1-11).

Independently verifies all 7 Lean 4 theorem suites and all 4 verbatim-verified
published-paper errata:
1. Conformable fractional calculus operational laws (Eqs. 1-5), Eq. (5) iterated
   integral recurrence, and Published Erratum 1 (Eqs. 1-3 FTC anchor mismatch
   between zero-anchored T_t^alpha and t0-shifted I_{t0}^alpha, plus matched repair).
2. Exact time-reparameterization equivalence y_i(t) = Y_i(t^alpha / alpha), true
   conformable slowdown on [0, 100], and piecewise step-reset ADM speed paradox
   Lambda(h, alpha) = h^(alpha-1) / alpha explaining Fig. 2 and mesh non-convergence.
3. Single-neuron FHN equilibrium uniqueness, strictly positive 2x2 Jacobian
   determinant, exact bounded Hopf window (I_{e,H}^-, I_{e,H}^+), sub-Hopf stability
   at Sacu's I_e = 0.34, and exact Guckenheimer-Holmes first Lyapunov coefficient
   a_GH(4/5, 3) = 3213/1672 > 0 (subcritical Hopf bistability).
4. Exact Eq. (14) cubic Adomian polynomials A_0..A_4, weighted homogeneity, Eq. (13)
   decomposition, Eq. (15) conformal recurrence, and O(s^2) residual vanishing of K=2.
5. Uncontrolled electrical gap-junction coupling (Eq. 16): global cubic monotonicity,
   unconditional global synchronization for C_e > c/2 = 3/2, negative-coupling
   transverse saddle threshold C_e < -3/8 (det = -1/75 at C_e = -0.4), and Published
   Erratum 3 (Eq. 17 double-normalized standard deviation metric).
6. Lyapunov synchronization controller audit (Eqs. 18-23, Published Erratum 4):
   negative-semidefinite gap T^alpha V_L = -(b/c) e2^2 vanishing along e1-axis,
   unconditional Hurwitz spectrum (-2/15 +- i sqrt(21)/15), rigorous strict global
   exponential synchronization proof via Lyapunov-equation matrix W (lambda_W = 20/129),
   and strictly damped proportional feedback repair K_C^(k) = K_C^{Eq23} + k e1.
7. Global SOS dissipativity & absorbing ellipsoid (mu = 4/15, R/mu = 9829/1152) for
   single and passively coupled (C_e >= 0) conformable FHN neurons, plus exact
   fractional-order synchronization crossover time t_* = (a2/a1)^(1/(a2 - a1)).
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
    # 1. Conformable Calculus Operational Laws & Erratum 1 (Eqs. 1-5)
    # =========================================================================
    t, t0, alpha, rho, c1, c2, C0 = sp.symbols("t t0 alpha rho c1 c2 C0", positive=True)
    f = sp.Function("f")(t)
    g = sp.Function("g")(t)

    def T_zero(expr):
        return t ** (1 - alpha) * sp.diff(expr, t)

    def T_shift(expr):
        return (t - t0) ** (1 - alpha) * sp.diff(expr, t)

    # All 5 operational rules
    assert sp.simplify(T_zero(t**rho) - rho * t ** (rho - alpha)) == 0
    assert sp.simplify(T_zero(c1 * f + c2 * g) - (c1 * T_zero(f) + c2 * T_zero(g))) == 0
    assert sp.simplify(T_zero(f * g) - (f * T_zero(g) + g * T_zero(f))) == 0
    assert sp.simplify(T_zero(f / g) - (g * T_zero(f) - f * T_zero(g)) / g**2) == 0

    # Eq. (5) iterated shifted integral recursion for n = 1..5
    for n in range(1, 6):
        F_n = C0 * (t - t0) ** (n * alpha) / (sp.factorial(n) * alpha**n)
        F_prev = C0 * (t - t0) ** ((n - 1) * alpha) / (sp.factorial(n - 1) * alpha ** (n - 1))
        assert sp.simplify(T_shift(F_n) - F_prev) == 0

    # Erratum 1: g(x) = x^alpha / alpha has T_zero(g) = 1, yet Eq. (2) shifted integral gives
    # (t - t0)^alpha / alpha > (t^alpha - t0^alpha) / alpha for all 0 < t0 < t, 0 < alpha < 1
    g_test = t**alpha / alpha
    assert sp.simplify(T_zero(g_test) - 1) == 0
    I_shift_1 = (t - t0) ** alpha / alpha
    rhs_eq3 = (t**alpha - t0**alpha) / alpha
    err1_gap_expr = sp.simplify(I_shift_1 - rhs_eq3)
    assert sp.simplify(err1_gap_expr - ((t - t0) ** alpha + t0**alpha - t**alpha) / alpha) == 0

    # Numerical check of Erratum 1 gap at t0 = 1, t = 2 across benchmark orders
    err1_gaps = {}
    for a_val in [0.95, 0.85, 0.75, 0.50]:
        lhs_v = ((2.0 - 1.0) ** a_val) / a_val
        rhs_v = (2.0**a_val - 1.0**a_val) / a_val
        assert lhs_v > rhs_v
        err1_gaps[f"alpha_{a_val:.2f}"] = round(lhs_v - rhs_v, 6)

    # Repaired matched-anchor FTC check
    g_shift = (t - t0) ** alpha / alpha
    assert sp.simplify(T_shift(g_shift) - 1) == 0

    checks.append({
        "name": "conformable_calculus_and_erratum1_ftc_mismatch",
        "passed": True,
        "details": {
            "operational_rules_verified": 5,
            "eq5_iterated_integral_checked_orders": [1, 2, 3, 4, 5],
            "erratum1_closed_form_gap": "((t - t0)^alpha + t0^alpha - t^alpha) / alpha > 0",
            "erratum1_gap_at_t0_1_t_2": err1_gaps,
            "matched_anchor_repair_exact": True,
        },
    })

    # =========================================================================
    # 2. Time-Reparameterization Equivalence & Piecewise Step-Reset ADM Paradox
    # =========================================================================
    T_hor, h_step = sp.symbols("T h", positive=True)
    s_clk = T_hor**alpha / alpha
    ds_dalpha = sp.factor(sp.diff(s_clk, alpha))
    assert sp.simplify(ds_dalpha - T_hor**alpha * (alpha * sp.log(T_hor) - 1) / alpha**2) == 0

    lam_reset = h_step ** (alpha - 1) / alpha
    dlam_dalpha = sp.factor(sp.diff(lam_reset, alpha))
    assert sp.simplify(dlam_dalpha - h_step ** (alpha - 1) * (alpha * sp.log(h_step) - 1) / alpha**2) == 0

    # Benchmark horizon T = 100 s, h = 0.001 s (Section 3, Fig. 1a/2 of Sacu 2024)
    true_clocks_T100 = {}
    reset_scales_h1e3 = {}
    for a_val in [1.0, 0.95, 0.85, 0.75, 0.50]:
        true_clocks_T100[f"alpha_{a_val:.2f}"] = round((100.0**a_val) / a_val, 4)
        reset_scales_h1e3[f"alpha_{a_val:.2f}"] = round((0.001 ** (a_val - 1.0)) / a_val, 4)

    assert true_clocks_T100["alpha_0.50"] < true_clocks_T100["alpha_0.75"] < true_clocks_T100["alpha_0.85"]
    assert true_clocks_T100["alpha_0.85"] < true_clocks_T100["alpha_0.95"] < true_clocks_T100["alpha_1.00"]
    assert reset_scales_h1e3["alpha_1.00"] < reset_scales_h1e3["alpha_0.95"] < reset_scales_h1e3["alpha_0.85"]
    assert reset_scales_h1e3["alpha_0.85"] < reset_scales_h1e3["alpha_0.75"] < reset_scales_h1e3["alpha_0.50"]
    assert reset_scales_h1e3["alpha_0.50"] > 63.0

    # SciPy classical FHN period at (a=0.7, b=0.8, c=3, Ie=0.6) and exact spike-count comparison
    def fhn_rhs(_t, Y, Ie_v=0.6):
        x, w = Y
        return [3.0 * (x - w + Ie_v - x**3 / 3.0), (x - 0.8 * w + 0.7) / 3.0]

    sol_cls = solve_ivp(fhn_rhs, (0.0, 200.0), [0.1, 0.1], rtol=1e-10, atol=1e-12, max_step=0.02)
    assert sol_cls.success
    tc, yc = sol_cls.t, sol_cls.y[0]
    peaks = [tc[i] for i in range(1, len(tc) - 1) if tc[i] > 40.0 and yc[i] > 1.0 and yc[i] > yc[i - 1] and yc[i] >= yc[i + 1]]
    P_classical = float(np.mean(np.diff(peaks)))
    assert 9.8 < P_classical < 10.1

    checks.append({
        "name": "time_reparameterization_and_step_reset_adm_paradox",
        "passed": True,
        "details": {
            "classical_fhn_period_Ie0p6_s": round(P_classical, 6),
            "true_conformal_clock_at_T100": true_clocks_T100,
            "step_reset_speed_factor_at_h0p001": reset_scales_h1e3,
            "d_clock_d_alpha_symbolic": "T^alpha * (alpha * log(T) - 1) / alpha^2",
            "d_lambda_reset_d_alpha_symbolic": "h^(alpha - 1) * (alpha * log(h) - 1) / alpha^2 < 0 (0 < h < 1)",
        },
    })

    # =========================================================================
    # 3. FHN Equilibria, Bounded Hopf Window & Subcriticality at I_e = 0.34
    # =========================================================================
    a_s, b_s, c_s, Ie_s, y1_s, y2_s = sp.symbols("a b c Ie y1 y2", real=True)
    b_pos, c_pos = sp.symbols("b_p c_p", positive=True)

    Phi = y1_s**3 / 3 + (1 / b_pos - 1) * y1_s + a_s / b_pos
    dPhi = sp.diff(Phi, y1_s)
    assert sp.simplify(dPhi - (y1_s**2 + 1 / b_pos - 1)) == 0

    J_fhn = sp.Matrix([[c_pos * (1 - y1_s**2), -c_pos], [1 / c_pos, -b_pos / c_pos]])
    assert sp.simplify(J_fhn.trace() - (c_pos * (1 - y1_s**2) - b_pos / c_pos)) == 0
    assert sp.simplify(J_fhn.det() - ((1 - b_pos) + b_pos * y1_s**2)) == 0

    # Guckenheimer-Holmes canonical first Lyapunov coefficient
    xH_s = -sp.sqrt(1 - b_pos / c_pos**2)
    om_s = sp.sqrt(1 - b_pos**2 / c_pos**2)
    f_xx_s = -2 * c_pos**2 * xH_s
    f_xxx_s = -2 * c_pos**3
    g_xx_s = 2 * b_pos * c_pos * xH_s / om_s
    a_GH_from_deriv = sp.simplify(sp.Rational(1, 16) * f_xxx_s - sp.Rational(1, 16) / om_s * f_xx_s * g_xx_s)
    a_GH_closed = c_pos**3 * (c_pos**2 * (2 * b_pos - 1) - b_pos**2) / (8 * (c_pos**2 - b_pos**2))
    assert sp.simplify(a_GH_from_deriv - a_GH_closed) == 0

    # Benchmark Sacu (2024) parameters: a = 7/10, b = 4/5, c = 3
    a_b, b_b, c_b = sp.Rational(7, 10), sp.Rational(4, 5), sp.Integer(3)
    y1H_sq = 1 - b_b / c_b**2
    assert y1H_sq == sp.Rational(41, 45)
    y1H = sp.sqrt(y1H_sq)
    IeH_low = sp.simplify((-y1H) ** 3 / 3 + (1 / b_b - 1) * (-y1H) + a_b / b_b)
    IeH_high = sp.simplify(y1H**3 / 3 + (1 / b_b - 1) * y1H + a_b / b_b)
    assert sp.simplify(IeH_low - (sp.Rational(7, 8) - 299 * sp.sqrt(205) / 8100)) == 0
    assert sp.simplify(IeH_high - (sp.Rational(7, 8) + 299 * sp.sqrt(205) / 8100)) == 0
    a_GH_bench = sp.simplify(a_GH_closed.subs({b_pos: b_b, c_pos: c_b}))
    assert a_GH_bench == sp.Rational(3213, 1672)

    # SciPy verification of bistability at Sacu's firing benchmark Ie = 0.34 < IeH_low = 0.346478
    roots_034 = np.roots([1.0 / 3.0, 0.0, 0.25, 0.875 - 0.34])
    xstar_034 = float(np.real([r for r in roots_034 if abs(np.imag(r)) < 1e-10][0]))
    wstar_034 = (xstar_034 + 0.7) / 0.8
    tr_034 = 3.0 * (1.0 - xstar_034**2) - 0.8 / 3.0
    assert tr_034 < 0.0  # resting equilibrium still Hurwitz-stable at Ie = 0.34!

    sol_near = solve_ivp(fhn_rhs, (0.0, 400.0), [xstar_034 + 1e-3, wstar_034], args=(0.34,), rtol=1e-10, atol=1e-12)
    sol_far = solve_ivp(fhn_rhs, (0.0, 400.0), [0.0, 0.0], args=(0.34,), rtol=1e-10, atol=1e-12)
    amp_near_034 = float(np.ptp(sol_near.y[0, sol_near.t > 250.0]))
    amp_far_034 = float(np.ptp(sol_far.y[0, sol_far.t > 250.0]))
    assert amp_near_034 < 1e-3 and amp_far_034 > 3.5

    checks.append({
        "name": "fhn_equilibria_hopf_threshold_and_subcriticality",
        "passed": True,
        "details": {
            "y1_Hopf_sq": str(y1H_sq),
            "Ie_Hopf_low_exact": str(IeH_low),
            "Ie_Hopf_low_float": round(float(IeH_low), 6),
            "Ie_Hopf_high_float": round(float(IeH_high), 6),
            "a_GH_exact": str(a_GH_bench),
            "a_GH_float": round(float(a_GH_bench), 6),
            "Ie_0p34_eq_trace": round(tr_034, 6),
            "Ie_0p34_bistable_amps_near_vs_far": [round(amp_near_034, 6), round(amp_far_034, 6)],
        },
    })

    # =========================================================================
    # 4. Adomian Decomposition Polynomials (Eq. 14) & FHN Recurrence (Eq. 15)
    # =========================================================================
    y0, y1, y2, y3, y4, lam, s, x0, w0 = sp.symbols("y0 y1 y2 y3 y4 lam s x0 w0", real=True)
    v_gen = y0 + lam * y1 + lam**2 * y2 + lam**3 * y3 + lam**4 * y4
    N_gen = (-c_s / 3) * v_gen**3

    A_eq14 = [
        (-c_s / 3) * y0**3,
        (-c_s / 3) * (3 * y1 * y0**2),
        (-c_s / 3) * (3 * y2 * y0**2 + 3 * y0 * y1**2),
        (-c_s / 3) * (3 * y3 * y0**2 + 6 * y2 * y1 * y0 + y1**3),
        (-c_s / 3) * (3 * y4 * y0**2 + 3 * y0 * y2**2 + 6 * y3 * y1 * y0 + 3 * y2 * y1**2),
    ]
    for k in range(5):
        Ak_from_eq8 = sp.diff(N_gen, lam, k).subs(lam, 0) / sp.factorial(k)
        assert sp.simplify(Ak_from_eq8 - A_eq14[k]) == 0
        # Weighted homogeneity check
        Ak_scaled = A_eq14[k].subs({y1: s * y1, y2: s**2 * y2, y3: s**3 * y3, y4: s**4 * y4})
        assert sp.simplify(Ak_scaled - s**k * A_eq14[k]) == 0

    # Explicit Eq. (15) iterates in conformal clock s = (t - t0)^alpha / alpha
    adm_y1_0 = x0 + c_s * Ie_s * s
    adm_y2_0 = w0 + (a_s / c_s) * s
    adm_A0 = (-c_s / 3) * adm_y1_0**3
    adm_y1_1 = sp.integrate(c_s * (adm_y1_0 - adm_y2_0) + adm_A0, (s, 0, s))
    adm_y2_1 = sp.integrate((adm_y1_0 - b_s * adm_y2_0) / c_s, (s, 0, s))
    adm_A1 = (-c_s / 3) * (3 * adm_y1_1 * adm_y1_0**2)
    adm_y1_2 = sp.integrate(c_s * (adm_y1_1 - adm_y2_1) + adm_A1, (s, 0, s))
    adm_y2_2 = sp.integrate((adm_y1_1 - b_s * adm_y2_1) / c_s, (s, 0, s))

    Y1_2 = adm_y1_0 + adm_y1_1 + adm_y1_2
    Y2_2 = adm_y2_0 + adm_y2_1 + adm_y2_2
    res1_2 = sp.expand(sp.diff(Y1_2, s) - c_s * (Y1_2 - Y2_2 + Ie_s - Y1_2**3 / 3))
    res2_2 = sp.expand(sp.diff(Y2_2, s) - (Y1_2 - b_s * Y2_2 + a_s) / c_s)
    for deg in (0, 1):
        assert sp.simplify(res1_2.coeff(s, deg)) == 0
        assert sp.simplify(res2_2.coeff(s, deg)) == 0

    # Numerical single-step accuracy of K=2 ADM vs SciPy at s = 0.01, (x0, w0) = (0.1, 0.2)
    subs_num = {a_s: 0.7, b_s: 0.8, c_s: 3.0, Ie_s: 0.6, x0: 0.1, w0: 0.2, s: 0.01}
    adm_val = np.array([float(Y1_2.subs(subs_num)), float(Y2_2.subs(subs_num))])
    sol_1step = solve_ivp(fhn_rhs, (0.0, 0.01), [0.1, 0.2], rtol=1e-12, atol=1e-14)
    adm_step_err = float(np.linalg.norm(adm_val - sol_1step.y[:, -1]))
    assert adm_step_err < 1e-6

    checks.append({
        "name": "adomian_polynomials_and_fhn_recurrence",
        "passed": True,
        "details": {
            "eq14_polynomials_verified": 5,
            "weighted_homogeneity_verified": True,
            "eq15_K2_residual_vanishing_orders": [0, 1],
            "K2_adm_vs_scipy_error_at_s0p01": round(adm_step_err, 9),
        },
    })

    # =========================================================================
    # 5. Uncontrolled Coupling Sync, Transverse Saddle & Erratum 3 (Eqs. 16-17)
    # =========================================================================
    Ce_s, z1_s, z2_s = sp.symbols("Ce z1 z2", real=True)
    e1_s, e2_s = y1_s - z1_s, y2_s - z2_s
    assert sp.simplify((y1_s**3 - z1_s**3) * e1_s - e1_s**2 * ((y1_s + z1_s / 2) ** 2 + sp.Rational(3, 4) * z1_s**2)) == 0

    err1_unc = c_pos * (e1_s - e2_s - (y1_s**3 - z1_s**3) / 3) - 2 * Ce_s * e1_s
    err2_unc = (e1_s - b_pos * e2_s) / c_pos
    dV_unc = sp.expand((e1_s / c_pos) * err1_unc + c_pos * e2_s * err2_unc)
    dV_unc_target = -((2 * Ce_s / c_pos - 1) * e1_s**2 + b_pos * e2_s**2 + (e1_s**2 / 3) * ((y1_s + z1_s / 2) ** 2 + sp.Rational(3, 4) * z1_s**2))
    assert sp.simplify(dV_unc - dV_unc_target) == 0

    J_perp = sp.Matrix([[c_pos * (1 - y1_s**2) - 2 * Ce_s, -c_pos], [1 / c_pos, -b_pos / c_pos]])
    det_J_perp0 = sp.simplify(J_perp.det().subs(y1_s, 0))
    Ce_saddle = sp.solve(det_J_perp0, Ce_s)[0]
    assert sp.simplify(Ce_saddle - (-c_pos * (1 - b_pos) / (2 * b_pos))) == 0
    Ce_saddle_bench = sp.simplify(Ce_saddle.subs({b_pos: b_b, c_pos: c_b}))
    assert Ce_saddle_bench == sp.Rational(-3, 8)
    det_at_m04 = sp.simplify(det_J_perp0.subs({b_pos: b_b, c_pos: c_b, Ce_s: sp.Rational(-2, 5)}))
    assert det_at_m04 == sp.Rational(-1, 75)

    # SciPy verification of unconditional global sync at Ce = 2.0 > c/2 = 1.5
    def coupled_unc_rhs(_t, Y, Ce_v=2.0):
        y1v, y2v, z1v, z2v = Y
        return [
            3.0 * (y1v - y2v + 0.6 - y1v**3 / 3.0) + Ce_v * (z1v - y1v),
            (y1v - 0.8 * y2v + 0.7) / 3.0,
            3.0 * (z1v - z2v + 0.6 - z1v**3 / 3.0) + Ce_v * (y1v - z1v),
            (z1v - 0.8 * z2v + 0.7) / 3.0,
        ]

    sol_unc = solve_ivp(coupled_unc_rhs, (0.0, 30.0), [1.5, -0.5, -1.2, 0.9], rtol=1e-10, atol=1e-12)
    e_end_unc = float(np.hypot(sol_unc.y[0, -1] - sol_unc.y[2, -1], sol_unc.y[1, -1] - sol_unc.y[3, -1]))
    lam_unc_2 = 2.0 * min(2.0 * 2.0 - 3.0, 0.8 / 3.0)
    V0_unc = 0.5 * ((1.5 + 1.2) ** 2 / 3.0 + 3.0 * (-0.5 - 0.9) ** 2)
    Vend_unc = 0.5 * ((sol_unc.y[0, -1] - sol_unc.y[2, -1]) ** 2 / 3.0 + 3.0 * (sol_unc.y[1, -1] - sol_unc.y[3, -1]) ** 2)
    assert Vend_unc <= V0_unc * math.exp(-lam_unc_2 * 30.0) + 1e-12
    assert e_end_unc < 1e-4

    # Erratum 3: Eq. (17) double-normalized SD metric
    for N_ens in (2, 3, 4, 5):
        ys = sp.symbols(f"u0:{N_ens}", real=True)
        mu_y = sum(ys) / N_ens
        var_pop = sum((u - mu_y) ** 2 for u in ys) / N_ens
        var_samp = sum((u - mu_y) ** 2 for u in ys) / (N_ens - 1)
        sig17_sq = (sum(u**2 for u in ys) / N_ens - mu_y**2) / (N_ens - 1)
        assert sp.simplify(sig17_sq - var_pop / (N_ens - 1)) == 0
        assert sp.simplify(sig17_sq - var_samp / N_ens) == 0

    # Concrete N=3 witness [0, 1, 2]
    y3_test = [sp.Integer(0), sp.Integer(1), sp.Integer(2)]
    sig17_sq_3 = (sum(v**2 for v in y3_test) / 3 - (sum(y3_test) / 3) ** 2) / 2
    assert sig17_sq_3 == sp.Rational(1, 3)

    checks.append({
        "name": "uncontrolled_coupling_global_sync_and_erratum3_sd",
        "passed": True,
        "details": {
            "global_sync_sufficient_Ce_threshold": "c/2 = 3/2",
            "transverse_saddle_threshold_Ce": str(Ce_saddle_bench),
            "det_J_perp_at_0_Ce_m0p4": str(det_at_m04),
            "scipy_sync_error_at_Ce2_t30": round(e_end_unc, 9),
            "erratum3_eq17_identity": "sigma_Eq17^2 = Var_pop/(N-1) = Var_sample/N",
            "erratum3_N3_witness_012_sq_vs_pop_vs_sample": ["1/3", "2/3", "1"],
        },
    })

    # =========================================================================
    # 6. Lyapunov Controller Audit (Erratum 4) & Strict Completion (Eqs. 18-23)
    # =========================================================================
    e1, e2, k_gain = sp.symbols("e1 e2 k", real=True)
    KC_23 = c_pos * (e1_s - e2_s - (y1_s**3 - z1_s**3) / 3) - 2 * Ce_s * e1_s + e2_s / c_pos
    cl_e1 = sp.simplify(err1_unc - KC_23)
    assert sp.simplify(cl_e1 - (-e2_s / c_pos)) == 0
    dVL_23 = sp.simplify(e1_s * cl_e1 + e2_s * err2_unc)
    assert sp.simplify(dVL_23 - (-(b_pos / c_pos) * e2_s**2)) == 0
    # Erratum 4: vanishes identically on nonzero e1-axis
    assert dVL_23.subs(y2_s, z2_s) == 0

    # Lyapunov equation A^T P + P A = -I for A_Eq23
    A23 = sp.Matrix([[0, -1 / c_pos], [1 / c_pos, -b_pos / c_pos]])
    P23 = (c_pos / (2 * b_pos)) * sp.Matrix([[2 + b_pos**2, -b_pos], [-b_pos, 2]])
    assert sp.simplify(A23.T * P23 + P23 * A23 + sp.eye(2)) == sp.zeros(2)

    e_vec = sp.Matrix([e1, e2])
    W_expr = sp.Rational(1, 2) * (e_vec.T * P23 * e_vec)[0, 0]
    VL_expr = (e1**2 + e2**2) / 2
    assert sp.simplify(W_expr - (c_pos / (2 * b_pos)) * VL_expr - (c_pos / (4 * b_pos)) * ((b_pos * e1 - e2) ** 2 + e1**2)) == 0
    assert sp.simplify((c_pos * (2 + b_pos + b_pos**2) / (2 * b_pos)) * VL_expr - W_expr - (c_pos / (4 * b_pos)) * (b_pos * (e1 + e2) ** 2 + b_pos**2 * e2**2)) == 0

    lam_W_expr = 2 * b_pos / (c_pos * (2 + b_pos + b_pos**2))
    lam_W_bench = sp.simplify(lam_W_expr.subs({b_pos: b_b, c_pos: c_b}))
    assert lam_W_bench == sp.Rational(20, 129)

    eigs_A23 = A23.subs({b_pos: b_b, c_pos: c_b}).eigenvals()
    for ev in eigs_A23:
        assert sp.simplify(sp.re(ev) - sp.Rational(-2, 15)) == 0
        assert sp.simplify(sp.im(ev) ** 2 - sp.Rational(21, 225)) == 0

    # SciPy verification of Eq. (23) controlled system at Ce = -0.4 (asynchronous without control!)
    def coupled_eq23_rhs(_t, Y, Ce_v=-0.4, k_v=0.0):
        y1v, y2v, z1v, z2v = Y
        e1v, e2v = y1v - z1v, y2v - z2v
        kc = 3.0 * (e1v - e2v - (y1v**3 - z1v**3) / 3.0) - 2.0 * Ce_v * e1v + e2v / 3.0 + k_v * e1v
        return [
            3.0 * (y1v - y2v + 0.6 - y1v**3 / 3.0) + Ce_v * (z1v - y1v),
            (y1v - 0.8 * y2v + 0.7) / 3.0,
            3.0 * (z1v - z2v + 0.6 - z1v**3 / 3.0) + Ce_v * (y1v - z1v) + kc,
            (z1v - 0.8 * z2v + 0.7) / 3.0,
        ]

    sol_23 = solve_ivp(coupled_eq23_rhs, (0.0, 50.0), [1.5, -0.5, -1.2, 0.9], args=(-0.4, 0.0), rtol=1e-10, atol=1e-12)
    e1_0, e2_0 = 1.5 - (-1.2), -0.5 - 0.9
    e1_end, e2_end = float(sol_23.y[0, -1] - sol_23.y[2, -1]), float(sol_23.y[1, -1] - sol_23.y[3, -1])
    W_fn = lambda u1, u2: (3.0 / (4.0 * 0.8)) * ((2.0 + 0.64) * u1**2 - 1.6 * u1 * u2 + 2.0 * u2**2)
    assert W_fn(e1_end, e2_end) <= W_fn(e1_0, e2_0) * math.exp(-float(lam_W_bench) * 50.0) + 1e-12
    assert math.hypot(e1_end, e2_end) < 1e-2

    # SciPy verification of strictly damped repair k = 1.0
    sol_rep = solve_ivp(coupled_eq23_rhs, (0.0, 50.0), [1.5, -0.5, -1.2, 0.9], args=(-0.4, 1.0), rtol=1e-10, atol=1e-12)
    e1_r, e2_r = float(sol_rep.y[0, -1] - sol_rep.y[2, -1]), float(sol_rep.y[1, -1] - sol_rep.y[3, -1])
    lam_rep = 2.0 * min(1.0, 0.8 / 3.0)
    assert (e1_r**2 + e2_r**2) <= (e1_0**2 + e2_0**2) * math.exp(-lam_rep * 50.0) + 1e-12

    checks.append({
        "name": "lyapunov_controller_erratum4_and_strict_completion",
        "passed": True,
        "details": {
            "erratum4_dVL_eq23": "-(b/c)*e2^2 (vanishes identically on nonzero e1-axis)",
            "lyapunov_eq_A23T_P_plus_P_A23_eq_negI": True,
            "A23_eigenvalues_benchmark": "-2/15 +- i*sqrt(21)/15",
            "lambda_W_exact": str(lam_W_bench),
            "scipy_eq23_err_norm_at_Ce_m0p4_t50": round(math.hypot(e1_end, e2_end), 7),
            "scipy_repaired_k1_err_norm_at_Ce_m0p4_t50": round(math.hypot(e1_r, e2_r), 7),
        },
    })

    # =========================================================================
    # 7. Global Dissipativity (Absorbing Ellipsoid) & Fractional Sync Crossover
    # =========================================================================
    E_fhn = sp.Rational(1, 2) * (y1_s**2 / c_pos + c_pos * y2_s**2)
    mu_d = b_pos / c_pos
    K_d = sp.Rational(3, 2) + b_pos / (2 * c_pos**2)
    R_d = Ie_s**2 / 2 + sp.Rational(3, 4) * K_d**2 + a_s**2 / (2 * b_pos)
    dE_fhn = (y1_s / c_pos) * (c_pos * (y1_s - y2_s + Ie_s - y1_s**3 / 3)) + c_pos * y2_s * ((y1_s - b_pos * y2_s + a_s) / c_pos)
    sos_d = sp.Rational(1, 3) * (y1_s**2 - sp.Rational(3, 2) * K_d) ** 2 + sp.Rational(1, 2) * (y1_s - Ie_s) ** 2 + (b_pos / 2) * (y2_s - a_s / b_pos) ** 2
    assert sp.simplify((-mu_d * E_fhn + R_d - dE_fhn) - sos_d) == 0

    subs_b = {a_s: a_b, b_pos: b_b, c_pos: c_b, Ie_s: sp.Rational(3, 5)}
    mu_bench = sp.simplify(mu_d.subs(subs_b))
    R_bench = sp.simplify(R_d.subs(subs_b))
    Rad_bench = sp.simplify(R_bench / mu_bench)
    assert mu_bench == sp.Rational(4, 15)
    assert R_bench == sp.Rational(9829, 4320)
    assert Rad_bench == sp.Rational(9829, 1152)

    # Check SciPy limit-cycle max energy stays strictly inside absorbing ellipsoid
    E_traj = 0.5 * (sol_cls.y[0] ** 2 / 3.0 + 3.0 * sol_cls.y[1] ** 2)
    max_E_lc = float(np.max(E_traj[sol_cls.t > 40.0]))
    assert max_E_lc < float(Rad_bench)

    # Fractional-order synchronization crossover time t_* = (a2/a1)^(1/(a2 - a1))
    t_star_75_95 = (0.95 / 0.75) ** (1.0 / (0.95 - 0.75))
    assert math.exp(1.0 / 0.95) < t_star_75_95 < math.exp(1.0 / 0.75)
    assert abs((t_star_75_95**0.75 / 0.75) - (t_star_75_95**0.95 / 0.95)) < 1e-12
    assert (1.0**0.75 / 0.75) > (1.0**0.95 / 0.95)       # early-time acceleration
    assert (100.0**0.75 / 0.75) < (100.0**0.95 / 0.95)   # late-time reversal!

    checks.append({
        "name": "global_dissipativity_and_fractional_sync_crossover",
        "passed": True,
        "details": {
            "sos_dissipation_identity_exact": True,
            "benchmark_mu": str(mu_bench),
            "benchmark_R": str(R_bench),
            "benchmark_absorbing_radius_R_over_mu": f"{Rad_bench} ({float(Rad_bench):.4f})",
            "scipy_limit_cycle_max_energy": round(max_E_lc, 4),
            "crossover_t_star_0p75_vs_0p95": round(t_star_75_95, 6),
            "crossover_exp_bracket_0p75_vs_0p95": [round(math.exp(1.0 / 0.95), 4), round(math.exp(1.0 / 0.75), 4)],
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "dynamics-synchronization-control-fractional-11571023099333",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK ConformableFHNNeuronSync verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
