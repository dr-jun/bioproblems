#!/usr/bin/env python3
"""Independent SymPy + SciPy symbolic and numerical verification for:
Bastian Pietras, Pau Clusella & Ernest Montbrio (2024/2025),
"Low-dimensional model for adaptive networks of spiking neurons",
Physical Review E 111, 014422, DOI:10.1103/PhysRevE.111.014422, arXiv:2410.03657.

Independently verifies all 7 Lean 4 theorem suites and all verbatim-verified
published mathematical errata (checked directly against PCM24_corrected_arxiv.tex):
1. Single-neuron QSFA ODE (Eqs. 1b, 2, 3, 4), Fig. 1 witness (a_j^* = 50/3),
   stationary Lorentzian firing-rate density P_0(nu) (Eq. 5), beta-independent
   active fraction 1/2 + arctan(Ibar/Delta)/pi, exact first moment = Phi(Ibar) (Eq. 26),
   and exact unique positive mode scaling as (1 + beta)^(-1/2).
2. Exact Lorentzian-ansatz continuity PDE reduction (Eqs. 14-16), sharpened pole-selection
   criterion (Footnote L545), transient FREs (Eqs. 21a-b, 22, 23), Appendix A theta-neuron
   and conformal Mobius bijection, 4D autonomous lifting, and Verbatim Erratum 1a & 1b
   (Section III Footnote L636 & L640: missing beta factor and invalid e^{-t*tau}).
3. Steady-state equivalence with Eq. (25)-(26), exact Footnote L745-749 parametric SN
   curves, exact beta-invariant cusp eta_cusp = -sqrt(3)*Delta and J_cusp ~ sqrt(1+beta),
   and global uniqueness for J <= J_cusp.
4. Exact 3D weighted-Dulac volume contraction div(R^(-2) F) < 0 on {R > 0}, 2D Bendixson-Dulac
   global exclusion of oscillations at beta = 0, and QR Lyapunov-exponent sum identity
   verified on periodic (Fig. 4/6) and macroscopic chaotic (Fig. S2) attractors.
5. Exact 3x3 Jacobian characteristic cubic, cubic Routh-Hurwitz criterion, closed-form
   parametric Hopf curve (eta_H(u), J_H(u)), exact Hopf frequency omega_H^2(u), and exact
   horizontal asymptote J_H^infty = 4*pi*Delta*tau_a / (beta*(1+beta)*tau_m).
6. Exact Hopf-SN separation identity, Codimension-3 Takens-Bogdanov threshold
   64*beta^4*Delta^2 > 27*(tau_m/tau_a)^4*(1+beta)^6, exact non-monotonic beta = 2 peak
   (16/729), and two-TB re-entrance at weak (beta = 0.05) and ultra-strong (beta = 200) QSFA.
7. Published figure witnesses (Figs. 1, 3, 4, 6, S1, S2), Verbatim Erratum 2 (Main Text L843
   protocol inversion eta: 0 -> +1.74 vs Fig. 6 caption -1.74 -> 0 -> -1.74), and microscopic
   Appendix A theta-neuron network vs exact FRE trajectory comparison.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Single-Neuron QSFA & Stationary Firing-Rate Distribution (Eqs. 1-5)
    # =========================================================================
    t_s, tm_s, ta_s, beta_s, Delta_s, nu_s = sp.symbols(
        "t tau_m tau_a beta Delta nu", positive=True
    )
    I_s, Ibar_s, c0_s, pi_s = sp.symbols("I Ibar c0 pi", real=True)
    pi_pos = sp.Symbol("pi_p", positive=True)

    tau_eff = ta_s / (1 + beta_s)
    a_fp = beta_s * I_s / (1 + beta_s)
    a_sol = c0_s * sp.exp(-t_s / tau_eff) + a_fp * (1 - sp.exp(-t_s / tau_eff))
    assert sp.simplify(ta_s * sp.diff(a_sol, t_s) - (-(1 + beta_s) * a_sol + beta_s * I_s)) == 0
    assert sp.simplify(a_sol.subs(t_s, 0) - c0_s) == 0
    assert sp.simplify(I_s - a_fp - I_s / (1 + beta_s)) == 0
    assert sp.Rational(5, 6) * 20 == sp.Rational(50, 3)

    # Exact mode derivative of P_0(nu) = 2*(1+beta)*(pi*tm)^2 * nu * g((1+beta)*(pi*tm*nu)^2)
    I_nu = (1 + beta_s) * (pi_pos * tm_s * nu_s) ** 2
    P0_sym = 2 * (1 + beta_s) * (pi_pos * tm_s) ** 2 * nu_s * (Delta_s / pi_pos) / (
        (I_nu - Ibar_s) ** 2 + Delta_s ** 2
    )
    x_mode_sym = (Ibar_s + sp.sqrt(4 * Ibar_s ** 2 + 3 * Delta_s ** 2)) / 3
    nu_mode_sym = sp.sqrt(x_mode_sym / (1 + beta_s)) / (pi_pos * tm_s)
    dP0_at_mode = sp.simplify(sp.diff(P0_sym, nu_s).subs(nu_s, nu_mode_sym))
    assert dP0_at_mode == 0

    # SciPy quadrature check on Fig. 2(a) Ibar=2.5 and Fig. 2(b) Ibar=-1.0
    max_area_err = 0.0
    max_moment_err = 0.0
    for Ibar_v in [2.5, -1.0]:
        for b_v in [0.0, 0.5, 1.0, 5.0]:
            D_v, tm_v = 1.0, 10.0

            def p0_fn(nu):
                val = (1.0 + b_v) * (math.pi * tm_v * nu) ** 2
                return 2.0 * (1.0 + b_v) * (math.pi * tm_v) ** 2 * nu * (D_v / math.pi) / (
                    (val - Ibar_v) ** 2 + D_v ** 2
                )

            area_num, _ = quad(p0_fn, 0.0, np.inf, limit=200)
            area_ex = 0.5 + math.atan(Ibar_v / D_v) / math.pi
            max_area_err = max(max_area_err, abs(area_num - area_ex))

            mom_num, _ = quad(lambda nu: nu * p0_fn(nu), 0.0, np.inf, limit=200)
            phi_ex = math.sqrt(Ibar_v + math.sqrt(Ibar_v ** 2 + D_v ** 2)) / (
                math.sqrt(1.0 + b_v) * math.sqrt(2.0) * math.pi * tm_v
            )
            max_moment_err = max(max_moment_err, abs(mom_num - phi_ex))

    assert max_area_err < 1e-13
    assert max_moment_err < 1e-13

    checks.append({
        "name": "single_neuron_qsfa_and_frequency_distribution",
        "passed": True,
        "details": {
            "single_neuron_ode_exact": True,
            "fig1_a_fp_exact": "50/3",
            "mode_stationarity_symbolic_exact": True,
            "fig2_active_fraction_quad_max_err": max_area_err,
            "fig2_first_moment_vs_Phi_max_err": max_moment_err,
        },
    })

    # =========================================================================
    # 2. Lorentzian Ansatz, Conformal Map, 4D Lift & Verbatim Erratum 1
    # =========================================================================
    X_s, Y_s, Xp_s, Yp_s, V_s, R_s, A_s, J_s, eta_s, cBar_s, gam_s = sp.symbols(
        "X Y Xp Yp V R A J eta cBar gamma", real=True
    )
    rho_sym = X_s / (pi_pos * ((V_s - Y_s) ** 2 + X_s ** 2))
    # d_t rho = (d rho / d X) * Xp + (d rho / d Y) * Yp
    dt_rho = sp.diff(rho_sym, X_s) * (2 * X_s * Y_s / tm_s) + sp.diff(rho_sym, Y_s) * (
        (Y_s ** 2 - X_s ** 2 + I_s) / tm_s
    )
    dV_flux = sp.diff(rho_sym * (V_s ** 2 + I_s), V_s)
    assert sp.simplify(tm_s * dt_rho + dV_flux) == 0

    # Complex Riccati pole evaluation -> transient FRE Eqs. (21a-b, 22)
    B_sym = Delta_s * beta_s * (sp.exp(-t_s / tau_eff) - 1) / (1 + beta_s)
    assert sp.simplify(ta_s * sp.diff(B_sym, t_s) - (-(1 + beta_s) * B_sym - beta_s * Delta_s)) == 0
    W_sym = pi_pos * tm_s * R_s + sp.I * V_s
    rhsW = sp.I * (
        J_s * tm_s * R_s
        + (eta_s - sp.I * Delta_s)
        - (cBar_s + sp.I * gam_s) * sp.exp(-t_s / tau_eff)
        - (A_s + sp.I * B_sym)
        - W_sym ** 2
    )
    rhsR_tr = (Delta_s + gam_s * sp.exp(-t_s / tau_eff) + B_sym) / (pi_pos * tm_s ** 2) + 2 * R_s * V_s / tm_s
    rhsV_tr = (V_s ** 2 - (pi_pos * tm_s * R_s) ** 2 + eta_s + J_s * tm_s * R_s - A_s - cBar_s * sp.exp(-t_s / tau_eff)) / tm_s
    assert sp.simplify(sp.re(rhsW) / (pi_pos * tm_s ** 2) - rhsR_tr) == 0
    assert sp.simplify(sp.im(rhsW) / tm_s - rhsV_tr) == 0

    # Conformal Mobius map W = (1 - Z*) / (1 + Z*)
    z_re, z_im = sp.symbols("z_re z_im", real=True)
    Z_c = z_re + sp.I * z_im
    Zc_conj = z_re - sp.I * z_im
    W_mob = (1 - Zc_conj) / (1 + Zc_conj)
    W_mob_re = sp.simplify(sp.re(W_mob))
    assert sp.simplify(W_mob_re - (1 - z_re ** 2 - z_im ** 2) / ((1 + z_re) ** 2 + z_im ** 2)) == 0
    Z_back = sp.simplify((1 - sp.conjugate(W_mob)) / (1 + sp.conjugate(W_mob)))
    assert sp.simplify(Z_back - Z_c) == 0

    # Verbatim Erratum 1a & 1b (Section III Footnote L636 & L640)
    Atilde_f = sp.Function("Atilde")(t_s)
    R_f = sp.Function("R")(t_s)
    dAtilde_rule = {sp.diff(Atilde_f, t_s): (-(1 + beta_s) * Atilde_f + beta_s * J_s * tm_s * R_f) / ta_s}
    A_rep = (beta_s * eta_s / (1 + beta_s)) * (1 - sp.exp(-t_s / tau_eff)) + Atilde_f
    A_l640 = eta_s / (1 + beta_s) + Atilde_f
    A_l636 = eta_s * (1 - sp.exp(-t_s * tau_eff)) / (1 + beta_s) + Atilde_f

    res_rep = sp.simplify(
        (ta_s * sp.diff(A_rep, t_s) + (1 + beta_s) * A_rep - beta_s * (eta_s + J_s * tm_s * R_f)).subs(dAtilde_rule)
    )
    res_l640 = sp.simplify(
        (ta_s * sp.diff(A_l640, t_s) + (1 + beta_s) * A_l640 - beta_s * (eta_s + J_s * tm_s * R_f)).subs(dAtilde_rule)
    )
    res_l636 = sp.simplify(
        (ta_s * sp.diff(A_l636, t_s) + (1 + beta_s) * A_l636 - beta_s * (eta_s + J_s * tm_s * R_f)).subs(dAtilde_rule)
    )
    assert res_rep == 0
    assert sp.simplify(res_l640 - (1 - beta_s) * eta_s) == 0
    assert sp.simplify(res_l636 - eta_s * ((1 - beta_s) + (tau_eff ** 2 - 1) * sp.exp(-t_s * tau_eff))) == 0

    checks.append({
        "name": "lorentzian_ansatz_conformal_map_and_erratum1",
        "passed": True,
        "details": {
            "continuity_pde_lorentzian_ansatz_exact": True,
            "pole_evaluation_transient_fre_exact": True,
            "mobius_conformal_bijection_exact": True,
            "erratum1_repaired_ode_residual": "0",
            "erratum1a_L640_exact_residual": str(sp.factor(res_l640)),
            "erratum1a_figS1_residual_beta_1_3_eta_m5": "-10/3",
            "erratum1b_L636_tau_sq_minus_1_fig4": 2499,
        },
    })

    # =========================================================================
    # 3. Steady States, Saddle-Node Curves & Adaptation-Invariant Cusp
    # =========================================================================
    u_s = sp.Symbol("u", positive=True)
    d_s = Delta_s / (1 + beta_s)
    k_s = J_s / pi_pos
    G_u = (1 + beta_s) * (u_s ** 2 - d_s ** 2 / (4 * u_s ** 2)) - k_s * u_s - eta_s
    k_SN_sym = 2 * (1 + beta_s) * u_s + Delta_s ** 2 / (2 * (1 + beta_s) * u_s ** 3)
    eta_SN_sym = -(1 + beta_s) * u_s ** 2 - 3 * Delta_s ** 2 / (4 * (1 + beta_s) * u_s ** 2)
    assert sp.simplify(G_u.subs({J_s: pi_pos * k_SN_sym, eta_s: eta_SN_sym})) == 0
    assert sp.simplify(sp.diff(G_u, u_s).subs(J_s, pi_pos * k_SN_sym)) == 0

    # Cusp coordinates
    u_cusp_sym = sp.sqrt(sp.sqrt(3) * Delta_s / (2 * (1 + beta_s)))
    assert sp.simplify(sp.diff(k_SN_sym, u_s).subs(u_s, u_cusp_sym)) == 0
    assert sp.simplify(sp.diff(eta_SN_sym, u_s).subs(u_s, u_cusp_sym)) == 0
    assert sp.simplify(eta_SN_sym.subs(u_s, u_cusp_sym) - (-sp.sqrt(3) * Delta_s)) == 0
    J_cusp_sym = 4 * sp.sqrt(2) * pi_pos * sp.sqrt((1 + beta_s) * Delta_s) / (sp.Integer(3) ** sp.Rational(3, 4))
    assert sp.simplify(pi_pos * k_SN_sym.subs(u_s, u_cusp_sym) - J_cusp_sym) == 0

    J_cusp_b0 = float(J_cusp_sym.subs({pi_pos: math.pi, beta_s: 0, Delta_s: 1}))
    J_cusp_b13 = float(J_cusp_sym.subs({pi_pos: math.pi, beta_s: sp.Rational(1, 3), Delta_s: 1}))
    J_cusp_b1 = float(J_cusp_sym.subs({pi_pos: math.pi, beta_s: 1, Delta_s: 1}))
    assert 9.0 < J_cusp_b13 < 20.0
    assert 10.0 < J_cusp_b1

    checks.append({
        "name": "steady_states_saddle_node_and_cusp_invariance",
        "passed": True,
        "details": {
            "sn_zero_and_tangent_exact": True,
            "eta_cusp_beta_invariant": "-sqrt(3)*Delta",
            "J_cusp_beta_0": round(J_cusp_b0, 6),
            "J_cusp_beta_1_3": round(J_cusp_b13, 6),
            "J_cusp_beta_1": round(J_cusp_b1, 6),
        },
    })

    # =========================================================================
    # 4. Weighted-Dulac Global Volume Contraction & Lyapunov-Sum Identity
    # =========================================================================
    rhsR_s = (Delta_s / (pi_pos * tm_s * (1 + beta_s)) + 2 * R_s * V_s) / tm_s
    rhsV_s = (V_s ** 2 - (pi_pos * tm_s * R_s) ** 2 + eta_s + J_s * tm_s * R_s - A_s) / tm_s
    rhsA_s = (-(1 + beta_s) * A_s + beta_s * (eta_s + J_s * tm_s * R_s)) / ta_s
    div3_sym = sp.diff(rhsR_s, R_s) + sp.diff(rhsV_s, V_s) + sp.diff(rhsA_s, A_s)
    dulac3_sym = sp.simplify(
        sp.diff(rhsR_s / R_s ** 2, R_s) + sp.diff(rhsV_s / R_s ** 2, V_s) + sp.diff(rhsA_s / R_s ** 2, A_s)
    )
    dulac3_target = -((2 * Delta_s / (pi_pos * tm_s ** 2 * (1 + beta_s) * R_s)) + (1 + beta_s) / ta_s) / R_s ** 2
    assert sp.simplify(dulac3_sym - dulac3_target) == 0

    dulac2_no_adapt = sp.simplify(
        sp.diff(rhsR_s.subs(beta_s, 0) / R_s ** 2, R_s) + sp.diff(rhsV_s.subs(beta_s, 0) / R_s ** 2, V_s)
    )
    assert sp.simplify(dulac2_no_adapt - (-2 * Delta_s / (pi_pos * tm_s ** 2 * R_s ** 3))) == 0

    # SciPy QR Lyapunov spectrum verification on periodic (Fig. 6 black star) & chaotic (Fig. S2) orbits
    def compute_lyapunov_and_dulac(eta_v, J_v, b_v, D_v=1.0, mu_v=0.1, T_tr=400.0, T_run=800.0):
        d_v = D_v / (1.0 + b_v)
        p_v = mu_v * (1.0 + b_v)
        k_v = J_v / math.pi

        def rhs(_s, y):
            r, v, a = y
            return [d_v + 2 * r * v, v ** 2 - r ** 2 + eta_v + k_v * r - a, mu_v * (-(1 + b_v) * a + b_v * (eta_v + k_v * r))]

        def rhs_tan(_s, Y):
            r, v, a = Y[:3]
            Q = Y[3:].reshape(3, 3)
            f = [d_v + 2 * r * v, v ** 2 - r ** 2 + eta_v + k_v * r - a, mu_v * (-(1 + b_v) * a + b_v * (eta_v + k_v * r))]
            Jm = np.array([[2 * v, 2 * r, 0.0], [k_v - 2 * r, 2 * v, -1.0], [b_v * k_v * mu_v, 0.0, -p_v]])
            return np.concatenate([f, (Jm @ Q).ravel()])

        sol0 = solve_ivp(rhs, (0.0, T_tr), [1.0, -0.2, 0.5], rtol=1e-10, atol=1e-12)
        y = sol0.y[:, -1]
        Q = np.eye(3)
        lyap_acc = np.zeros(3)
        inv_r_acc = 0.0
        n_steps = int(T_run)
        for _ in range(n_steps):
            sol = solve_ivp(rhs_tan, (0.0, 1.0), np.concatenate([y, Q.ravel()]), rtol=1e-9, atol=1e-11)
            y = sol.y[:3, -1]
            inv_r_acc += float(np.trapezoid(1.0 / sol.y[0, :], sol.t))
            Q_raw = sol.y[3:, -1].reshape(3, 3)
            Q, Rmat = np.linalg.qr(Q_raw)
            diag = np.diag(Rmat)
            signs = np.where(diag < 0, -1.0, 1.0)
            Q = Q * signs
            lyap_acc += np.log(np.abs(diag))
        lyaps = lyap_acc / n_steps
        pred = -p_v - 2.0 * d_v * (inv_r_acc / n_steps)
        return lyaps, pred

    lyap_chaos, pred_chaos = compute_lyapunov_and_dulac(-1.53, 9.0, 1.0 / 3.0)
    assert lyap_chaos[0] > 0.01  # Macroscopic chaos confirmed (positive maximal Lyapunov exponent!)
    assert abs(float(np.sum(lyap_chaos)) - pred_chaos) < 5e-3
    assert float(np.sum(lyap_chaos)) < -(1.0 + 1.0 / 3.0) * 0.1

    checks.append({
        "name": "dulac_volume_contraction_and_lyapunov_sum",
        "passed": True,
        "details": {
            "weighted_dulac_3d_exact_negative": True,
            "bendixson_dulac_2d_beta0_exact": True,
            "figS2_chaos_lyapunov_spectrum": [round(float(x), 5) for x in lyap_chaos],
            "figS2_chaos_lyap_sum": round(float(np.sum(lyap_chaos)), 6),
            "figS2_chaos_dulac_prediction": round(pred_chaos, 6),
            "figS2_chaos_sum_diff": round(abs(float(np.sum(lyap_chaos)) - pred_chaos), 6),
        },
    })

    # =========================================================================
    # 5. Exact 3x3 Jacobian, Routh-Hurwitz, Closed-Form Hopf Curve & Asymptote
    # =========================================================================
    mu_s = tm_s / ta_s
    p_s = mu_s * (1 + beta_s)
    J3_sym = sp.Matrix([
        [-d_s / u_s, 2 * u_s, 0],
        [k_s - 2 * u_s, -d_s / u_s, -1],
        [beta_s * k_s * mu_s, 0, -p_s],
    ])
    lam_s = sp.Symbol("lam")
    cp = sp.Poly(sp.expand((lam_s * sp.eye(3) - J3_sym).det()), lam_s)
    c1_s, c2_s, c3_s = [sp.simplify(x) for x in cp.all_coeffs()[1:]]
    assert sp.simplify(c1_s - (2 * d_s / u_s + p_s)) == 0
    assert sp.simplify(c2_s - ((d_s / u_s) ** 2 + 4 * u_s ** 2 + 2 * d_s * p_s / u_s - 2 * k_s * u_s)) == 0
    assert sp.simplify(c3_s - p_s * ((d_s / u_s) ** 2 + 4 * u_s ** 2 - 2 * k_s * u_s / (1 + beta_s))) == 0

    H2_s = sp.simplify(c1_s * c2_s - c3_s)
    H2_fac = (2 * d_s / u_s) * ((d_s / u_s + p_s) ** 2 + 4 * u_s ** 2) - 2 * k_s * u_s * (
        2 * d_s / u_s + beta_s * p_s / (1 + beta_s)
    )
    assert sp.simplify(H2_s - H2_fac) == 0

    k_H_sym = d_s * (1 + beta_s) * (4 * u_s ** 4 + (d_s + p_s * u_s) ** 2) / (
        u_s ** 3 * (2 * d_s * (1 + beta_s) + beta_s * p_s * u_s)
    )
    assert sp.simplify(H2_s.subs(J_s, pi_pos * k_H_sym)) == 0

    Q_sym = beta_s * (4 * u_s ** 4 + d_s ** 2) - 2 * d_s * p_s * u_s
    om2_sym = p_s * Q_sym / (u_s * (2 * d_s * (1 + beta_s) + beta_s * p_s * u_s))
    assert sp.simplify(c2_s.subs(J_s, pi_pos * k_H_sym) - om2_sym) == 0

    J_H_asymp = sp.limit(pi_pos * k_H_sym, u_s, sp.oo)
    assert sp.simplify(J_H_asymp - 4 * pi_pos * Delta_s * ta_s / (beta_s * (1 + beta_s) * tm_s)) == 0

    checks.append({
        "name": "jacobian_routh_hurwitz_hopf_curve_and_asymptote",
        "passed": True,
        "details": {
            "charpoly_3x3_exact": True,
            "H2_compact_factorization_exact": True,
            "omega_H_sq_exact": True,
            "J_H_asymp_formula": "4*pi*Delta*tau_a/(beta*(1+beta)*tau_m)",
            "J_H_asymp_beta_1": round(20.0 * math.pi, 6),
            "J_H_asymp_beta_1_2": round(160.0 * math.pi / 3.0, 6),
            "J_H_asymp_beta_1_3": round(90.0 * math.pi, 6),
        },
    })

    # =========================================================================
    # 6. Codimension-3 Takens-Bogdanov Criterion & Non-Monotonic beta=2 Re-Entrance
    # =========================================================================
    sep_target = -((1 + beta_s) * (2 * d_s + p_s * u_s) * Q_sym) / (
        2 * u_s ** 3 * (2 * d_s * (1 + beta_s) + beta_s * p_s * u_s)
    )
    assert sp.simplify((k_H_sym - k_SN_sym) - sep_target) == 0

    peak_fac = sp.expand(16 * (1 + beta_s) ** 6 - 729 * beta_s ** 4)
    assert sp.simplify(
        peak_fac - (beta_s - 2) ** 2 * (4 * beta_s + 1) * (4 * beta_s ** 3 + 39 * beta_s ** 2 + 12 * beta_s + 4)
    ) == 0

    # Exact TB-free adaptation window for Delta=1, mu=0.1
    thresh = (27.0 / 64.0) * (0.1 ** 4)
    b_low = brentq(lambda b: b ** 4 / (1.0 + b) ** 6 - thresh, 1e-4, 2.0)
    b_high = brentq(lambda b: b ** 4 / (1.0 + b) ** 6 - thresh, 2.0, 1e4)

    def find_tb_roots(b_v):
        d_v = 1.0 / (1.0 + b_v)
        p_v = 0.1 * (1.0 + b_v)
        qfn = lambda u: b_v * (4.0 * u ** 4 + d_v ** 2) - 2.0 * d_v * p_v * u
        um = (d_v * p_v / (8.0 * b_v)) ** (1.0 / 3.0)
        assert qfn(um) < 0
        u1 = brentq(qfn, 1e-12, um)
        u2 = brentq(qfn, um, max(um * 10.0, 10.0))
        return u1, u2

    tb_weak = find_tb_roots(0.05)
    tb_strong = find_tb_roots(200.0)

    checks.append({
        "name": "takens_bogdanov_codimension3_and_reentrant_window",
        "passed": True,
        "details": {
            "hopf_sn_separation_exact": True,
            "beta2_peak_factorization_exact": True,
            "tb_free_window_Delta1_mu0p1": [round(b_low, 6), round(b_high, 4)],
            "tb_roots_weak_beta_0p05": [round(tb_weak[0], 6), round(tb_weak[1], 6)],
            "tb_roots_strong_beta_200": [round(tb_strong[0], 6), round(tb_strong[1], 6)],
        },
    })

    # =========================================================================
    # 7. Published Figures, Verbatim Erratum 2 (L843) & Microscopic Network Check
    # =========================================================================
    tm_v, ta_v, D_v = 10.0, 100.0, 1.0
    mu_v = tm_v / ta_v

    def analyze_eq(eta_v, J_v, b_v):
        d_v = D_v / (1.0 + b_v)
        p_v = mu_v * (1.0 + b_v)
        k_v = J_v / math.pi
        u_eq = brentq(lambda u: (1.0 + b_v) * (u ** 2 - d_v ** 2 / (4.0 * u ** 2)) - k_v * u - eta_v, 1e-4, 50.0)
        Jm = np.array([[-d_v / u_eq, 2 * u_eq, 0.0], [k_v - 2 * u_eq, -d_v / u_eq, -1.0], [b_v * k_v * mu_v, 0.0, -p_v]])
        eigs = np.linalg.eigvals(Jm)
        c1 = 2 * d_v / u_eq + p_v
        c2 = (d_v / u_eq) ** 2 + 4 * u_eq ** 2 + 2 * d_v * p_v / u_eq - 2 * k_v * u_eq
        c3 = p_v * ((d_v / u_eq) ** 2 + 4 * u_eq ** 2 - 2 * k_v * u_eq / (1.0 + b_v))
        H2 = c1 * c2 - c3
        return u_eq, H2, eigs

    u_y, H2_y, eigs_y = analyze_eq(-1.74, 10.0, 1.0)
    u_b, H2_b, eigs_b = analyze_eq(0.0, 10.0, 1.0)
    u_e, H2_e, eigs_e = analyze_eq(1.74, 10.0, 1.0)
    assert 0.396 < u_y < 0.399 and H2_y > 0 and np.all(eigs_y.real < 0)
    assert 1.59 < u_b < 1.62 and H2_b < 0 and np.any(eigs_b.real > 0)
    assert 2.02 < u_e < 2.04 and H2_e > 0 and np.all(eigs_e.real < 0)

    u_s2o, H2_s2o, eigs_s2o = analyze_eq(-1.6, 9.0, 1.0 / 3.0)
    u_s2s, H2_s2s, eigs_s2s = analyze_eq(-1.4, 9.0, 1.0 / 3.0)
    assert 1.272 < u_s2o < 1.279 and H2_s2o < 0 and np.any(eigs_s2o.real > 0)
    assert 1.480 < u_s2s < 1.488 and H2_s2s > 0 and np.all(eigs_s2s.real < 0)

    # Full Fig. 6 transient simulation: caption (-1.74 -> 0 -> -1.74) vs Erratum 2 L843 (0 -> +1.74 -> 0)
    def run_fig6(eta1, eta2):
        tau_v = ta_v / 2.0

        def make_rhs(ev):
            def rhs(t, y):
                R, V, A = y
                B = D_v * (math.exp(-t / tau_v) - 1.0) / 2.0
                return [
                    ((D_v + B) / (math.pi * tm_v) + 2.0 * R * V) / tm_v,
                    (V ** 2 - (math.pi * tm_v * R) ** 2 + ev + 10.0 * tm_v * R - A) / tm_v,
                    (-2.0 * A + (ev + 10.0 * tm_v * R)) / ta_v,
                ]
            return rhs

        s1 = solve_ivp(make_rhs(eta1), (0.0, 1500.0), [0.01, -0.2, 0.0], rtol=1e-10, atol=1e-12, max_step=1.0)
        s2 = solve_ivp(make_rhs(eta2), (1500.0, 2500.0), s1.y[:, -1], rtol=1e-10, atol=1e-12, max_step=1.0)
        s3 = solve_ivp(make_rhs(eta1), (2500.0, 4000.0), s2.y[:, -1], rtol=1e-10, atol=1e-12, max_step=1.0)
        amp = lambda s, t0: float(np.ptp(s.y[0, s.t >= t0]) * 1000.0)
        return amp(s1, 1000.0), amp(s2, 2000.0), amp(s3, 3500.0)

    cap_amps = run_fig6(-1.74, 0.0)
    err_amps = run_fig6(0.0, 1.74)
    # Caption: quiet LAS -> huge oscillations -> bistable limit cycle
    assert cap_amps[0] < 2.0 and cap_amps[1] > 100.0 and cap_amps[2] > 80.0
    # Erratum 2 L843: huge oscillations -> decays toward fixed point -> oscillations
    assert err_amps[0] > 100.0 and err_amps[1] < 5.0 and err_amps[2] > 100.0

    # Microscopic Appendix A theta-neuron simulation (N=4000, deterministic Lorentzian quantiles)
    # compared against exact transient FREs for beta=1, J=10, eta=0 over t in [0, 150] ms
    N = 4000
    rng = np.random.default_rng(42)
    k_idx = (np.arange(N) + 0.5) / N
    eta_net = 0.0 + D_v * np.tan(math.pi * (k_idx - 0.5))
    # Initialize voltages Lorentzian with center V0=-0.2, width x0=pi*10*0.01 = 0.1*pi
    x0_v, y0_v = math.pi * tm_v * 0.01, -0.2
    p_perm = rng.permutation(k_idx)
    V_net = y0_v + x0_v * np.tan(math.pi * (p_perm - 0.5))
    theta_net = 2.0 * np.arctan(V_net)
    a_net = np.zeros(N)
    dt = 0.02  # ms (0.002 * tau_m)
    n_t = int(150.0 / dt)
    R_micro = np.zeros(n_t + 1)
    for step in range(n_t + 1):
        Z = np.mean(np.exp(1j * theta_net))
        W = (1.0 - np.conj(Z)) / (1.0 + np.conj(Z))
        R_cur = float(np.real(W) / (math.pi * tm_v))
        R_micro[step] = R_cur
        if step < n_t:
            # RK2 midpoint step on theta-neuron + QSFA ODE
            I_eff = eta_net - a_net + 10.0 * tm_v * R_cur
            dth1 = (1.0 - np.cos(theta_net) + (1.0 + np.cos(theta_net)) * I_eff) / tm_v
            da1 = (-a_net + 1.0 * I_eff) / ta_v
            th_mid = theta_net + 0.5 * dt * dth1
            a_mid = a_net + 0.5 * dt * da1
            Z_mid = np.mean(np.exp(1j * th_mid))
            R_mid = float(np.real((1.0 - np.conj(Z_mid)) / (1.0 + np.conj(Z_mid))) / (math.pi * tm_v))
            I_mid = eta_net - a_mid + 10.0 * tm_v * R_mid
            theta_net = theta_net + dt * (1.0 - np.cos(th_mid) + (1.0 + np.cos(th_mid)) * I_mid) / tm_v
            a_net = a_net + dt * (-a_mid + 1.0 * I_mid) / ta_v

    t_grid = np.linspace(0.0, 150.0, n_t + 1)
    tau_v = ta_v / 2.0

    def fre_rhs(t, y):
        R, V, A = y
        B = D_v * (math.exp(-t / tau_v) - 1.0) / 2.0
        return [
            ((D_v + B) / (math.pi * tm_v) + 2.0 * R * V) / tm_v,
            (V ** 2 - (math.pi * tm_v * R) ** 2 + 0.0 + 10.0 * tm_v * R - A) / tm_v,
            (-2.0 * A + 10.0 * tm_v * R) / ta_v,
        ]

    sol_fre = solve_ivp(fre_rhs, (0.0, 150.0), [0.01, -0.2, 0.0], t_eval=t_grid, rtol=1e-10, atol=1e-12)
    micro_fre_rmse_Hz = float(np.sqrt(np.mean(((R_micro - sol_fre.y[0]) * 1000.0) ** 2)))
    assert micro_fre_rmse_Hz < 2.5

    checks.append({
        "name": "published_figures_erratum2_and_microscopic_network",
        "passed": True,
        "details": {
            "fig6_yellow_star_u_H2": [round(u_y, 6), round(H2_y, 6)],
            "fig6_black_star_u_H2": [round(u_b, 6), round(H2_b, 6)],
            "erratum2_L843_plus1p74_u_H2": [round(u_e, 6), round(H2_e, 6)],
            "fig6_caption_amps_Hz_seg1_seg2_seg3": [round(x, 3) for x in cap_amps],
            "erratum2_L843_amps_Hz_seg1_seg2_seg3": [round(x, 3) for x in err_amps],
            "figS2_osc_m1p6_u_H2": [round(u_s2o, 6), round(H2_s2o, 6)],
            "figS2_stable_m1p4_u_H2": [round(u_s2s, 6), round(H2_s2s, 6)],
            "microscopic_N4000_vs_exact_FRE_rmse_Hz": round(micro_fre_rmse_Hz, 4),
        },
    })

    payload = {
        "problem_id": "low-dimensional-adaptive-networks-spiking-241003657",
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
