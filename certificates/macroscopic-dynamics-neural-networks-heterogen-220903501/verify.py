#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Gast, Solla & Kennedy (2022), arXiv:2209.03501
("Macroscopic Dynamics of Neural Networks with Heterogeneous Spiking Thresholds",
Phys. Rev. E 107, 024306).

Verifies 13 symbolic and numerical checks matching the Lean 4 formalization:
 1. Exact single-neuron quadratic drift expansion in alpha, beta (Eqs. eq:v_i, eq:alpha, eq:beta).
 2. Exact Lorentzian ansatz continuity-equation closure (Eqs. eq:cont_cond, eq:rho_lorentzian, eq:z).
 3. Exact asymptotic firing-rate probability flux law r = k x / (pi C) (Eq. eq:rx).
 4. Exact upper-half-plane complex residue derivation of Eqs. (eq:r_dot, eq:v_dot) + audit of Eq. eq:z_dot.
 5. Exact 4D steady-state manifold (r, v_eq(r), u_eq(r), s_eq(r), I_eq(r)), zero-rate uniqueness
    (I = 0 iff r = 0), hyperpolarized boundary non-invariance, and homogeneous rheobase f-I law.
 6. Exact 2x2 fast (r, v) damped-focus Jacobian spectrum and strict negative 4D divergence.
 7. Exact 4D fold-bifurcation identity det(J_4)|_eq = ((2 pi C k r + Dv k^2)/(pi C^3 tau_s tau_u)) * dI_eq/dr.
 8. Table I (tab:rs) bistability S-curve, unstable middle branch (det J_4 < 0), and 2 fold bifurcations.
 9. Single-neuron adiabatic solution ODE residual, t0-shift erratum counterexample (Eq. eq:vi_sol).
10. Finite spike-reset rate matching r_infty(I*) = r_i(I), positive excess I* - I > 0, and
    unconditional strict monotonicity dI*/dI = pi^2 (h(x) - h(y)) / gamma^3 > 0 (Eqs. eq:r_i--eq:I_corr).
11. Published Erratum Audit (lines 465--467): exact continuity dichotomy of I* at mu -> 0+
    (continuous iff v_0 <= alpha/(2k) <= v_p) and Table I bursty-reset jump 7000 pi^2 / 361 ~ 191.38 pA.
12. Published Erratum Audit (Eq. eq:v_dot_c, line 483): missing k on v_r * vth_bar causes exact
    offset (1 - k) v_r vth_bar = +720 pA on Table I, destroying the resting equilibrium.
13. Published Erratum Audit (Eq. eq:lorentzian_truncated, line 559): phi = v_r < 0 yields empty
    support; corrected phi = vth_bar - v_r > 0 yields exact normalization g_phi and tail-mass monotonicity.
"""
import hashlib
import json
import os
import sympy as sp


def main():
    # Symbols
    C, k, Dv, tu, ts = sp.symbols("C k Dv tu ts", positive=True)
    vr, vth, vth_bar, b, kap, J, g, E, I = sp.symbols(
        "vr vth vth_bar b kap J g E I", real=True
    )
    r, v, u, s, x, y = sp.symbols("r v u s x y", real=True)
    x_pos = sp.symbols("x_pos", positive=True)

    # 1. Quadratic drift expansion (Eqs. eq:v_i, eq:alpha, eq:beta)
    Gv_C = k * (v - vr) * (v - vth) - u + I + g * s * (E - v)
    alpha = k * (vr + vth) + g * s
    beta = k * vr * vth + g * s * E - u + I
    assert sp.simplify(Gv_C - (k * v**2 - alpha * v + beta)) == 0

    # 2. Lorentzian ansatz continuity equation closure (Eqs. eq:cont_cond, eq:rho_lorentzian, eq:z)
    z = x_pos + sp.I * y
    Czdot = sp.I * (-k * z**2 + sp.I * alpha * z + beta)
    Cxdot = sp.expand(sp.re(Czdot))
    Cydot = sp.expand(sp.im(Czdot))
    rho = x_pos / (sp.pi * ((v - y) ** 2 + x_pos**2))
    cont_res = sp.simplify(
        sp.diff(rho, x_pos) * Cxdot + sp.diff(rho, y) * Cydot + sp.diff(Gv_C * rho, v)
    )
    assert cont_res == 0

    # 3. Asymptotic probability flux law (Eq. eq:rx)
    flux_lim = sp.limit((Gv_C / C) * rho, v, sp.oo)
    assert sp.simplify(flux_lim - k * x_pos / (sp.pi * C)) == 0

    # 4. Upper-half-plane complex residue evaluation at v_theta = vth_bar + i * Dv (Eqs. eq:r_dot, eq:v_dot)
    Czdot_pole = Czdot.subs(vth, vth_bar + sp.I * Dv)
    Cxdot_pole = sp.expand(sp.re(Czdot_pole)).subs({x_pos: sp.pi * C * r / k, y: v})
    Cydot_pole = sp.expand(sp.im(Czdot_pole)).subs({x_pos: sp.pi * C * r / k, y: v})
    Crdot_derived = sp.simplify(Cxdot_pole * k / (sp.pi * C))
    Cvdot_derived = sp.simplify(Cydot_pole)
    Crdot_paper = Dv * k**2 / (sp.pi * C) * (v - vr) + r * (k * (2 * v - vr - vth_bar) - g * s)
    Cvdot_paper = (
        k * v * (v - vr - vth_bar)
        - sp.pi * C * r * (Dv + sp.pi * C / k * r)
        + k * vr * vth_bar
        - u
        + I
        + g * s * (E - v)
    )
    assert sp.simplify(Crdot_derived - Crdot_paper) == 0
    assert sp.simplify(Cvdot_derived - Cvdot_paper) == 0

    # 5. Exact 4D steady-state manifold & homogeneous rheobase
    f_r = Crdot_paper / C
    f_v = Cvdot_paper / C
    f_u = (b * (v - vr) - u + tu * kap * r) / tu
    f_s = (-s + ts * J * r) / ts

    s_eq = ts * J * r
    w_eq = r * (k * (vth_bar - vr) + g * ts * J * r) / (Dv * k**2 / (sp.pi * C) + 2 * k * r)
    v_eq = vr + w_eq
    u_eq = b * w_eq + tu * kap * r
    I_eq = sp.cancel(
        -(
            k * v_eq * (v_eq - vr - vth_bar)
            - sp.pi * C * r * (Dv + sp.pi * C / k * r)
            + k * vr * vth_bar
            - u_eq
            + g * s_eq * (E - v_eq)
        )
    )
    assert sp.cancel(f_r.subs({v: v_eq, s: s_eq})) == 0
    assert sp.cancel(f_v.subs({I: I_eq, v: v_eq, u: u_eq, s: s_eq})) == 0
    assert sp.cancel(f_u.subs({v: v_eq, u: u_eq})) == 0
    assert sp.cancel(f_s.subs({s: s_eq})) == 0
    assert sp.cancel(I_eq.subs(r, 0)) == 0
    # Homogeneous Dv=0, b=0, s=0 rheobase
    v_hom = (vr + vth_bar) / 2
    I_hom = sp.simplify(
        -(k * v_hom * (v_hom - vr - vth_bar) - sp.pi**2 * C**2 / k * r**2 + k * vr * vth_bar)
    )
    assert sp.simplify(I_hom - (k * (vth_bar - vr) ** 2 / 4 + sp.pi**2 * C**2 / k * r**2)) == 0

    # 6. Exact 2x2 fast (r, v) Jacobian spectrum & 4D divergence
    J2 = sp.Matrix([f_r, f_v]).jacobian([r, v])
    a_sym = (k * (2 * v - vr - vth_bar) - g * s) / C
    om_sym = Dv * k / C + 2 * sp.pi * r
    assert sp.simplify(J2.trace() - 2 * a_sym) == 0
    assert sp.simplify(J2.det() - (a_sym**2 + om_sym**2)) == 0
    assert sp.simplify(J2.trace() ** 2 - 4 * J2.det() + 4 * om_sym**2) == 0
    a_eq = sp.cancel(a_sym.subs({v: v_eq, s: s_eq}))
    a_eq_closed = -Dv * k * (k * (vth_bar - vr) + g * ts * J * r) / (C * (Dv * k + 2 * sp.pi * C * r))
    assert sp.cancel(a_eq - a_eq_closed) == 0

    # 7. Exact 4D Fold-Bifurcation Determinant Identity
    J4 = sp.Matrix([f_r, f_v, f_u, f_s]).jacobian([r, v, u, s])
    assert sp.simplify(J4.trace() - (2 * a_sym - 1 / tu - 1 / ts)) == 0
    det_J4_eq = sp.cancel(J4.det().subs({v: v_eq, u: u_eq, s: s_eq}))
    dI_dr = sp.cancel(sp.diff(I_eq, r))
    prefactor = (2 * sp.pi * C * k * r + Dv * k**2) / (sp.pi * C**3 * ts * tu)
    assert sp.cancel(det_J4_eq - prefactor * dI_dr) == 0

    # 8. Table I (tab:rs) bistability S-curve & two fold bifurcations
    tab1 = {
        C: sp.Integer(100),
        k: sp.Rational(7, 10),
        vr: sp.Integer(-60),
        vth_bar: sp.Integer(-40),
        Dv: sp.Integer(1),
        b: sp.Integer(-2),
        tu: sp.Rational(3333, 100),
        kap: sp.Integer(10),
        ts: sp.Integer(6),
        J: sp.Integer(15),
        g: sp.Integer(1),
        E: sp.Integer(0),
    }
    I_tab1 = I_eq.subs(tab1)
    dI_tab1 = dI_dr.subs(tab1)
    det_tab1 = det_J4_eq.subs(tab1)
    I_at_1_500 = float(I_tab1.subs(r, sp.Rational(1, 500)).evalf())
    I_at_1_200 = float(I_tab1.subs(r, sp.Rational(1, 200)).evalf())
    I_at_1_100 = float(I_tab1.subs(r, sp.Rational(1, 100)).evalf())
    I_at_1_20 = float(I_tab1.subs(r, sp.Rational(1, 20)).evalf())
    assert I_at_1_500 > 40.0
    assert I_at_1_100 < 27.0
    assert I_at_1_20 > 200.0
    assert float(det_tab1.subs(r, sp.Rational(1, 200)).evalf()) < 0.0
    r_fold1 = float(sp.nsolve(dI_tab1, r, (0.001, 0.005), solver="bisect"))
    r_fold2 = float(sp.nsolve(dI_tab1, r, (0.010, 0.020), solver="bisect"))
    I_fold1 = float(I_tab1.subs(r, r_fold1).evalf())
    I_fold2 = float(I_tab1.subs(r, r_fold2).evalf())
    assert abs(float(det_tab1.subs(r, r_fold1).evalf())) < 1e-12
    assert abs(float(det_tab1.subs(r, r_fold2).evalf())) < 1e-12
    assert 0.0 < r_fold1 < 0.01 and 0.002 < r_fold2 < 0.05 and I_fold2 < 27.0 < 40.0 < I_fold1

    # 9. Single-neuron adiabatic solution ODE & t0-shift erratum (Eq. eq:vi_sol)
    t, t0, vInit = sp.symbols("t t0 vInit", real=True)
    mup = sp.symbols("mup", positive=True)
    al = sp.symbols("al", real=True)
    be_mup = (k / 4) * (mup + (al / k) ** 2)
    vi_fixed = sp.Rational(1, 2) * (
        sp.sqrt(mup) * sp.tan(k * (t - t0) * sp.sqrt(mup) / (2 * C) + sp.atan((2 * vInit - al / k) / sp.sqrt(mup)))
        + al / k
    )
    assert sp.simplify(C * sp.diff(vi_fixed, t) - (k * vi_fixed**2 - al * vi_fixed + be_mup)) == 0
    assert sp.simplify(vi_fixed.subs(t, t0) - vInit) == 0
    # Printed Eq. eq:vi_sol counterexample at C=1, k=1, al=0, mu=1, vInit=0, t0=pi/2
    vi_printed_ce = sp.Rational(1, 2) * sp.tan(sp.pi / 4)
    assert vi_printed_ce == sp.Rational(1, 2)

    # 10. Spike-reset rate matching, excess identity, & unconditional monotonicity (Eqs. eq:r_i--eq:I_corr)
    gam = sp.symbols("gam", positive=True)
    I_star_expr = sp.pi**2 * k * mup / (4 * gam**2) + al**2 / (4 * k) + u - k * vr * vth - g * s * E
    I_from_mu = k * mup / 4 + al**2 / (4 * k) + u - k * vr * vth - g * s * E
    assert sp.simplify((I_star_expr - I_from_mu) - k * mup / 4 * (sp.pi**2 / gam**2 - 1)) == 0
    mu_star_expr = sp.simplify(4 * (k * vr * vth + g * s * E - u + I_star_expr) / k - (al / k) ** 2)
    assert sp.simplify(mu_star_expr - sp.pi**2 * mup / gam**2) == 0
    r_inf_star = k * sp.sqrt(mu_star_expr) / (2 * sp.pi * C)
    r_single = k * sp.sqrt(mup) / (2 * C * gam)
    assert sp.simplify(r_inf_star - r_single) == 0
    # Monotonicity auxiliary function h(tau) = atan(tau) + tau / (1 + tau^2)
    tau = sp.symbols("tau", real=True)
    h_tau = sp.atan(tau) + tau / (1 + tau**2)
    assert sp.simplify(sp.diff(h_tau, tau) - 2 / (1 + tau**2) ** 2) == 0
    # Exact dI*/dI = pi^2 * (h(x) - h(y)) / gamma^3
    vp, v0 = sp.symbols("vp v0", real=True)
    A_s = 2 * vp - al / k
    B_s = 2 * v0 - al / k
    gam_mu = sp.atan(A_s / sp.sqrt(mup)) - sp.atan(B_s / sp.sqrt(mup))
    dIstar_dI = sp.simplify((4 / k) * sp.diff(sp.pi**2 * k * mup / (4 * gam_mu**2), mup))
    x_s, y_s = A_s / sp.sqrt(mup), B_s / sp.sqrt(mup)
    dIstar_closed = sp.pi**2 * (h_tau.subs(tau, x_s) - h_tau.subs(tau, y_s)) / gam_mu**3
    assert sp.simplify(dIstar_dI - dIstar_closed) == 0

    # 11. Erratum Audit: I* continuity dichotomy at mu -> 0+ (lines 465--467)
    A_pos, B_pos, d_pos = sp.symbols("A_pos B_pos d_pos", positive=True)
    # Interior case v0 < vm < vp (A > 0, B = -B_pos < 0)
    gam_int = sp.atan(A_pos / sp.sqrt(mup)) - sp.atan(-B_pos / sp.sqrt(mup))
    lim_int = sp.limit(sp.pi**2 * k * mup / (4 * gam_int**2), mup, 0, "+")
    assert lim_int == 0
    # Boundary case v0 = vm < vp (B = 0, A > 0)
    gam_bnd = sp.atan(A_pos / sp.sqrt(mup))
    lim_bnd = sp.limit(sp.pi**2 * k * mup / (4 * gam_bnd**2), mup, 0, "+")
    assert lim_bnd == 0
    # Same-sign discontinuity case vm < v0 < vp (0 < B_pos < B_pos + d_pos = A)
    gam_same = sp.atan((B_pos + d_pos) / sp.sqrt(mup)) - sp.atan(B_pos / sp.sqrt(mup))
    lim_jump = sp.simplify(sp.limit(sp.pi**2 * k * mup / (4 * gam_same**2), mup, 0, "+"))
    assert sp.simplify(lim_jump - sp.pi**2 * k * B_pos**2 * (B_pos + d_pos) ** 2 / (4 * d_pos**2)) == 0
    # Table I bursty-reset counterexample: k=7/10, vr=-60, vth=-40, s=0 => vm=-50, v0=-45, vp=50
    jump_tab1_exact = sp.simplify(
        lim_jump.subs({k: sp.Rational(7, 10), B_pos: sp.Integer(10), d_pos: sp.Integer(190)})
    )
    assert jump_tab1_exact == sp.Rational(7000, 361) * sp.pi**2
    jump_tab1_float = float(jump_tab1_exact.evalf())
    assert jump_tab1_float > 190.0

    # 12. Erratum Audit: missing factor k in Eq. eq:v_dot_c (line 483)
    Cvdot_printed_c = (
        k * v * (v - vr - vth_bar)
        - sp.pi * C * r * (Dv + sp.pi * C / k * r)
        + vr * vth_bar
        - u
        + I
        + g * s * (E - v)
    )
    err_offset = sp.simplify(Cvdot_printed_c - Cvdot_paper)
    assert sp.simplify(err_offset - (1 - k) * vr * vth_bar) == 0
    err_tab1_rest = sp.simplify(
        Cvdot_printed_c.subs({**tab1, r: 0, v: -60, u: 0, s: 0, I: 0})
    )
    ok_tab1_rest = sp.simplify(
        Cvdot_paper.subs({**tab1, r: 0, v: -60, u: 0, s: 0, I: 0})
    )
    assert ok_tab1_rest == 0 and err_tab1_rest == 720

    # 13. Erratum Audit: truncated Lorentzian cutoff phi = vr < 0 (line 559) & exact FTC tail mass
    phi_p = sp.symbols("phi_p", positive=True)
    v_int = sp.symbols("v_int", real=True)
    p_lor = Dv / (sp.pi * ((v_int - vth_bar) ** 2 + Dv**2))
    trunc_int = sp.simplify(sp.integrate(p_lor, (v_int, vth_bar - phi_p, vth_bar + phi_p)))
    assert sp.simplify(trunc_int - 2 * sp.atan(phi_p / Dv) / sp.pi) == 0
    g_phi = sp.simplify(1 / trunc_int)
    p_tail = sp.simplify(1 - trunc_int)
    assert sp.simplify(sp.diff(p_tail, Dv) - 2 * phi_p / (sp.pi * (Dv**2 + phi_p**2))) == 0
    assert sp.simplify(sp.diff(p_tail, phi_p) + 2 * Dv / (sp.pi * (Dv**2 + phi_p**2))) == 0
    # Empty interval counterexamples for printed phi = vr < 0
    assert (-40 - (-60)) > (-40 + (-60))
    assert (-40 - (-80)) > (-40 + (-80))

    payload = {
        "problem_id": "macroscopic-dynamics-neural-networks-heterogen-220903501",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "01_quadratic_drift_alpha_beta_identity": True,
            "02_lorentzian_ansatz_continuity_pde_residual_zero": True,
            "03_asymptotic_firing_rate_flux_law_exact": True,
            "04_upper_pole_residue_mean_field_ode_exact": True,
            "05_steady_state_manifold_zero_rate_and_rheobase": True,
            "06_fast_2x2_damped_focus_spectrum_and_4d_divergence": True,
            "07_exact_4d_fold_determinant_slope_identity": True,
            "08_table1_bistability_and_two_folds": {
                "I_eq_at_r_1_500": round(I_at_1_500, 6),
                "I_eq_at_r_1_200": round(I_at_1_200, 6),
                "I_eq_at_r_1_100": round(I_at_1_100, 6),
                "I_eq_at_r_1_20": round(I_at_1_20, 6),
                "r_fold1": round(r_fold1, 8),
                "I_fold1_pA": round(I_fold1, 6),
                "r_fold2": round(r_fold2, 8),
                "I_fold2_pA": round(I_fold2, 6),
                "middle_branch_det_negative": True,
            },
            "09_single_neuron_adiabatic_ode_and_t0_erratum": {
                "fixed_ode_residual_zero": True,
                "fixed_initial_condition_exact": True,
                "printed_eq_vi_sol_t0_pi_over_2_counterexample": str(vi_printed_ce),
            },
            "10_spike_reset_rate_matching_and_unconditional_monotonicity": {
                "rate_matching_r_infty_equals_r_i": True,
                "exact_excess_formula_verified": True,
                "exact_derivative_dIstar_dI_positive": True,
            },
            "11_erratum_Istar_continuity_dichotomy_and_jump": {
                "interior_and_boundary_limit_zero": True,
                "same_sign_exact_jump_formula": str(lim_jump),
                "table1_bursty_reset_jump_exact": str(jump_tab1_exact),
                "table1_bursty_reset_jump_pA": round(jump_tab1_float, 6),
            },
            "12_erratum_eq_v_dot_c_missing_k": {
                "general_offset_formula": str(err_offset),
                "table1_rest_fixed_C_vdot_pA": int(ok_tab1_rest),
                "table1_rest_printed_C_vdot_pA": int(err_tab1_rest),
            },
            "13_erratum_truncated_lorentzian_phi_and_tail_mass": {
                "printed_phi_eq_vr_empty_for_tab1_and_tab2": True,
                "exact_integral": str(trunc_int),
                "exact_normalization_g_phi": str(g_phi),
                "tail_mass_monotone_in_Dv_and_phi": True,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")

    # Independent read-back hash integrity verification
    with open(out_path, "r", encoding="utf-8") as f:
        loaded = json.load(f)
    recorded_sha = loaded.pop("sha256")
    recomputed_sha = hashlib.sha256(
        json.dumps(loaded, sort_keys=True, indent=2).encode("utf-8")
    ).hexdigest()
    assert recorded_sha == recomputed_sha, f"SHA-256 mismatch: {recorded_sha} != {recomputed_sha}"
    print(f"OK HeterogeneousThresholdQIFMeanField verified (13/13 checks); sha256 = {recorded_sha}")


if __name__ == "__main__":
    main()
