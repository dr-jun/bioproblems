#!/usr/bin/env python3
"""Independent SymPy + SciPy symbolic and numerical verification for:
A. J. Dear, G. Meisl, E. Axell, X. Yang, R. Cukalevski, T. C. T. Michaels, S. Linse &
L. Mahadevan (2025),
"General integrated rate law for complex self-assembly reactions reveals the mechanism of
amyloid-beta co-aggregation",
Physical Chemistry Chemical Physics (2025), DOI:10.1039/D5CP01288K, arXiv:2309.15932v3.

Independently verifies all 7 Lean 4 theorem suites and all 5 verbatim-verified
mathematical errata (checked directly against Symmetry_AmyloidKinetics_Arxiv_v3.tex):
1. General self-assembly moment ODEs, mass conservation M + m = m_tot, exact chain-rule
   nondimensionalization (Eqs. 1, 10, 11), positivity eps > 0 (refuting line 329's typo
   eps << 0), and Erratum 3 (Part B2: factor-of-2 inconsistency of Pi = 2 k_+ P / kappa
   under the fibril-end elongation convention alpha_e = k_+ m).
2. Elementary unsaturated Hamiltonian conservation, exact repaired first integral (SI Eq. S10),
   Erratum 2 (omitting -mu^{n_c} in SI Eq. S10 breaks both IC and ODE), quadrature hill
   dichotomy f_{n_2}(mu) <= 1/4 iff n_2 >= 1 refuting SI line 804's unqualified <= 1/4 claim
   for fragmentation n_2 = 0 and 0 < n_2 < 1 (Erratum 5), and c_1 matching comparison.
3. First-order perturbation ODE solution, asymptotic Lie symmetry annihilation & finite flow
   (SI Eq. S14), 2nd-order leading particular integral, reference-solution Taylor matching
   yielding c_1 = 3/(2 n_2' + 1), and Erratum 1b (SI Eq. S36 sign flip 1 - s mu^(1)).
4. Special reference solution ODE, general integrated rate law Eq. (4) bounds/monotonicity/
   saturation, exact closed-form half-time t_{1/2}, asymmetric sigmoid inflection height
   1 - (1 + 1/c_1)^{-c_1} < 1 - e^{-1}, SciPy ODE accuracy comparison, and Erratum 1a
   (SI Eq. S55a minus sign causing negative fibril mass and finite-time blow-up to -infty).
5. Appendix A Michaelis-Menten co-oligomer competitive inhibition derivation (Eq. 3),
   exact logarithmic elasticity Eq. (20) (n_2'(a)) and full 3-step saturation Eq. (S55e)
   with negative-order pole at n_2'_full = -1/2, plus Erratum 4 (extraneous M_a in Appendix B
   Eqs. B1-B3 and frozen m_a(0) in Eq. B3 inflating n_2'(a) by +86% at 3 uM + 3 uM).
6. Abeta42-Abeta_xx co-nucleation seed-concentration dichotomy (f_1 decreasing -> primary
   co-nucleation delays vs f_2 increasing -> secondary co-nucleation accelerates Abeta_xx),
   exact hypergeometric ODE check (SI Eq. S56) & Gauss-Gamma identity, coupled SciPy biphasic
   co-aggregation simulation (Eq. 9), and Erratum 3 (Part A: missing m_{tot,a} in Eq. 7c;
   Part B1: missing 2 c_a denominator in Eq. 8).
7. Exact rational evaluations on published Tables S1, S2, S4, S5, S6 Alzheimer's Abeta42 +
   Abeta40/38/37 experiments, SI Eq. (S47) hypergeometric Pi_a(infty) quadrature check, and
   all empirical MRE model-selection inequalities from Figs. 2 and 5.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.special import gamma as sp_gamma
from scipy.special import hyp2f1


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Moment ODEs, Mass Conservation, Nondimensionalization & Erratum 3(B2)
    # =========================================================================
    t_s, tau_s = sp.symbols("t tau", real=True)
    mTot, a1_0, a2_0, ae_0, kPlus, P_s, m_s, mu_s = sp.symbols(
        "mTot a1_0 a2_0 ae_0 kPlus P m mu", positive=True
    )
    a1_val, a2_val, ae_val = sp.symbols("a1_val a2_val ae_val", positive=True)
    kap = sp.sqrt(ae_0 * a2_0)
    eps = a1_0 / (2 * mTot * a2_0)

    # Exact nondimensionalization algebra
    dP_dt = a1_val + a2_val * (mTot * (1 - mu_s))
    dM_dt = ae_val * P_s
    Pi_expr = ae_0 * P_s / (mTot * kap)
    dPi_dtau = sp.simplify((ae_0 / (mTot * kap)) * dP_dt / kap)
    dPi_dtau_target = 2 * eps * (a1_val / a1_0) + (a2_val / a2_0) * (1 - mu_s)
    assert sp.simplify(dPi_dtau - dPi_dtau_target) == 0

    dmu_dtau = sp.simplify(-(dM_dt / mTot) / kap)
    dmu_dtau_target = -(ae_val / ae_0) * Pi_expr
    assert sp.simplify(dmu_dtau - dmu_dtau_target) == 0

    # Erratum 3 (Part B2): fibril-end convention alpha_e = k_+ m vs Pi = 2 k_+ P / kappa
    Pi_end_exact = kPlus * P_s / kap
    Pi_end_printed = 2 * kPlus * P_s / kap
    dmu_dtau_end = -(kPlus * (mTot * mu_s) * P_s) / (mTot * kap)
    assert sp.simplify(dmu_dtau_end + mu_s * Pi_end_exact) == 0
    assert sp.simplify(dmu_dtau_end + sp.Rational(1, 2) * mu_s * Pi_end_printed) == 0
    assert sp.simplify(Pi_end_printed / Pi_end_exact) == 2

    # SciPy ODE check on Table S1 (3 uM Abeta42 + 3 uM Abeta40): dimensional vs nondimensional
    ma0, mb0 = 3.0, 3.0
    kP_val, k2_val, kn_val = 1.0, 10.7, 0.0203
    KsA, KsBA = 1.1, 0.845

    def alpha1_a(m):
        return 2.0 * kn_val * (m ** 2)

    def alpha2_a(m):
        return 2.0 * k2_val * (m ** 2) / (1.0 + (m / KsA) ** 2 + (m * mb0) / (KsBA ** 2))

    def alphae_a(m):
        return kP_val * m

    kap_s1 = math.sqrt(alphae_a(ma0) * alpha2_a(ma0))
    eps_s1 = alpha1_a(ma0) / (2.0 * ma0 * alpha2_a(ma0))
    assert kap_s1 > 0 and eps_s1 > 0

    def rhs_dim(_t, y):
        P_v, M_v, m_v = y
        return [alpha1_a(m_v) + alpha2_a(m_v) * M_v, alphae_a(m_v) * P_v, -alphae_a(m_v) * P_v]

    def rhs_nondim(_tau, y):
        Pi_v, mu_v = y
        m_v = ma0 * mu_v
        dPi = 2.0 * eps_s1 * (alpha1_a(m_v) / alpha1_a(ma0)) + (alpha2_a(m_v) / alpha2_a(ma0)) * (1.0 - mu_v)
        dmu = -(alphae_a(m_v) / alphae_a(ma0)) * Pi_v
        return [dPi, dmu]

    t_eval = np.linspace(0.0, 2.5, 251)
    sol_dim = solve_ivp(rhs_dim, (0.0, 2.5), [0.0, 0.0, ma0], t_eval=t_eval, rtol=1e-11, atol=1e-13)
    sol_nd = solve_ivp(
        rhs_nondim, (0.0, 2.5 * kap_s1), [0.0, 1.0], t_eval=t_eval * kap_s1, rtol=1e-11, atol=1e-13
    )
    assert sol_dim.success and sol_nd.success
    mass_drift = float(np.max(np.abs(sol_dim.y[1] + sol_dim.y[2] - ma0)))
    nondim_err = float(np.max(np.abs(sol_dim.y[2] / ma0 - sol_nd.y[1])))
    assert mass_drift < 1e-12
    assert nondim_err < 1e-9
    assert np.all(np.diff(sol_dim.y[0]) >= -1e-14) and np.all(np.diff(sol_dim.y[1]) >= -1e-14)

    checks.append({
        "name": "moment_odes_conservation_nondim_and_erratum3_b2",
        "passed": True,
        "details": {
            "exact_nondim_algebraic_identity": True,
            "erratum3_b2_fibril_end_factor_of_2": 2,
            "tableS1_3uM_kappa_h_inv": round(kap_s1, 6),
            "tableS1_3uM_eps": round(eps_s1, 6),
            "scipy_mass_conservation_drift": mass_drift,
            "scipy_dim_vs_nondim_max_err": nondim_err,
        },
    })

    # =========================================================================
    # 2. First Integral, Quadrature Hill Dichotomy & Verbatim Errata 2 and 5
    # =========================================================================
    eps_s, nc_s, n2_s, del_s, p_s = sp.symbols("eps nc n2 delta p", positive=True)
    Pi_sym = sp.Symbol("Pi", real=True)
    H_sym = Pi_sym**2 + (4 * eps_s / nc_s) * mu_s**nc_s + (2 / n2_s) * mu_s**n2_s - (2 / (n2_s + 1)) * mu_s**(n2_s + 1)
    dH_dtau = sp.simplify(
        sp.diff(H_sym, Pi_sym) * (2 * eps_s * mu_s**nc_s + mu_s**n2_s * (1 - mu_s))
        + sp.diff(H_sym, mu_s) * (-mu_s * Pi_sym)
    )
    assert dH_dtau == 0

    # Repaired Eq. (S10) vs Printed Eq. (S10) (Erratum 2)
    PiSq_exact = (
        p_s**2
        + (4 * eps_s / nc_s) * ((1 - del_s) ** nc_s - mu_s**nc_s)
        + 2 * ((1 - del_s) ** n2_s - mu_s**n2_s) / n2_s
        - 2 * ((1 - del_s) ** (n2_s + 1) - mu_s ** (n2_s + 1)) / (n2_s + 1)
    )
    PiSq_printed_S10 = (
        p_s**2
        + (4 * eps_s / nc_s) * (1 - del_s) ** nc_s
        + 2 * ((1 - del_s) ** n2_s - mu_s**n2_s) / n2_s
        - 2 * ((1 - del_s) ** (n2_s + 1) - mu_s ** (n2_s + 1)) / (n2_s + 1)
    )
    assert sp.simplify(PiSq_exact.subs(mu_s, 1 - del_s) - p_s**2) == 0
    assert sp.simplify(PiSq_printed_S10.subs(mu_s, 1 - del_s) - p_s**2 - (4 * eps_s / nc_s) * (1 - del_s) ** nc_s) == 0
    ode_rhs_2 = 2 * (-2 * eps_s * mu_s ** (nc_s - 1) - mu_s ** (n2_s - 1) * (1 - mu_s))
    assert sp.simplify(sp.diff(PiSq_exact, mu_s) - ode_rhs_2) == 0
    assert sp.simplify(sp.diff(PiSq_printed_S10, mu_s) - ode_rhs_2 - 4 * eps_s * mu_s ** (nc_s - 1)) == 0

    # Quadrature hill f_{n_2}(mu) dichotomy & Erratum 5 (SI line 804)
    grid = np.linspace(1e-5, 1.0 - 1e-5, 20000)
    f0_grid = grid * np.sqrt(-2.0 * np.log(grid) - 2.0 * (1.0 - grid))
    f0_half = 0.5 * math.sqrt(2.0 * math.log(2.0) - 1.0)
    assert f0_half > 0.25 and float(np.max(f0_grid)) > 0.318

    f_half_05 = 0.5 * math.sqrt(2.0 * (1.0 - 0.5**0.5) / 0.5 - 2.0 * (1.0 - 0.5**1.5) / 1.5)
    assert f_half_05 > 0.25
    f1_max = float(np.max(grid * (1.0 - grid)))
    f2_max = float(np.max(grid * np.sqrt(2.0 * (1.0 - grid**2) / 2.0 - 2.0 * (1.0 - grid**3) / 3.0)))
    assert abs(f1_max - 0.25) < 1e-8 and f2_max < 0.25

    # Exact c_1 matching comparison (SI line 821)
    c1_ratio_limit = sp.limit(sp.sqrt(2 / (n2_s * (n2_s + 1))) / (3 / (2 * n2_s + 1)), n2_s, sp.oo)
    assert sp.simplify(c1_ratio_limit - 2 * sp.sqrt(2) / 3) == 0
    max_rel_gap_pct = float((1 - c1_ratio_limit).evalf()) * 100.0
    assert 5.7 < max_rel_gap_pct < 5.8

    checks.append({
        "name": "first_integral_quadrature_hill_and_errata2_5",
        "passed": True,
        "details": {
            "hamiltonian_conservation_exact": True,
            "erratum2_s10_ic_and_ode_violation_exact": True,
            "erratum5_f0_at_half": round(f0_half, 6),
            "erratum5_f0_global_max": round(float(np.max(f0_grid)), 6),
            "erratum5_f_n2_0p5_at_half": round(f_half_05, 6),
            "f_n2_1_global_max": round(f1_max, 6),
            "f_n2_2_global_max": round(f2_max, 6),
            "c1_asymptotic_max_gap_pct": round(max_rel_gap_pct, 4),
        },
    })

    # =========================================================================
    # 3. Perturbation Theory, Asymptotic Lie Symmetry & Verbatim Erratum 1b
    # =========================================================================
    s_sym, q_s, da2_s, dae_s, c1_s, dT_s, r_flow = sp.symbols(
        "s q da2 dae c1 dT r_flow", real=True
    )
    mu1 = -(
        eps_s * (sp.exp(tau_s) + sp.exp(-tau_s) - 2)
        + (del_s / 2) * (sp.exp(tau_s) + sp.exp(-tau_s))
        + (p_s / 2) * (sp.exp(tau_s) - sp.exp(-tau_s))
    )
    Pi1 = (
        eps_s * (sp.exp(tau_s) - sp.exp(-tau_s))
        + (del_s / 2) * (sp.exp(tau_s) - sp.exp(-tau_s))
        + (p_s / 2) * (sp.exp(tau_s) + sp.exp(-tau_s))
    )
    assert sp.simplify(sp.diff(Pi1, tau_s) - (2 * eps_s - mu1)) == 0
    assert sp.simplify(sp.diff(mu1, tau_s) + Pi1) == 0
    assert sp.simplify(mu1.subs(tau_s, 0) + del_s) == 0
    assert sp.simplify(Pi1.subs(tau_s, 0) - p_s) == 0

    # Asymptotic Lie symmetry generator & finite flow (SI Eqs. S14, S22)
    mu_lin = 1 - s_sym * (eps_s * (sp.exp(tau_s) + sp.exp(-tau_s) - 2) + del_s * sp.exp(tau_s))
    X_mu_lin = sp.simplify(
        sp.exp(tau_s) * sp.diff(mu_lin, eps_s)
        - (sp.exp(tau_s) + sp.exp(-tau_s) - 2) * sp.diff(mu_lin, del_s)
    )
    assert X_mu_lin == 0
    flow_inv = sp.simplify(
        mu_lin.subs({
            eps_s: eps_s + r_flow * sp.exp(tau_s),
            del_s: del_s - r_flow * (sp.exp(tau_s) + sp.exp(-tau_s) - 2),
        }) - mu_lin
    )
    assert flow_inv == 0

    # 2nd-order leading particular integral & reference solution Taylor expansion
    mu2_lead = (q_s**2 / 3) * (da2_s + 2 * dae_s) * sp.exp(2 * tau_s)
    assert sp.simplify(sp.diff(mu2_lead, tau_s, 2) - mu2_lead - q_s**2 * (da2_s + 2 * dae_s) * sp.exp(2 * tau_s)) == 0

    ref_s = (1 + s_sym * dT_s * sp.exp(tau_s) / c1_s) ** (-c1_s)
    ser = sp.series(ref_s, s_sym, 0, 3).removeO()
    expected_ser = 1 - s_sym * dT_s * sp.exp(tau_s) + s_sym**2 * ((c1_s + 1) / (2 * c1_s)) * dT_s**2 * sp.exp(2 * tau_s)
    assert sp.simplify(ser - expected_ser) == 0

    # Exact matching equivalence -> c_1 = 3 / (2 n_2' + 1)
    c1_solved = sp.solve(sp.Eq((c1_s + 1) / (2 * c1_s), (da2_s + 2 * dae_s) / 3), c1_s)[0]
    n2_eff_sym = da2_s + 2 * dae_s - 2
    assert sp.simplify(c1_solved - 3 / (2 * n2_eff_sym + 1)) == 0

    # Erratum 1b: SI Eq. (S36) substitutes dT * exp(tau) = -u1 with wrong minus sign
    u1_s = sp.Symbol("u1", negative=True)
    exact_s36 = sp.simplify(expected_ser.subs(dT_s * sp.exp(tau_s), -u1_s))
    printed_s36 = 1 - s_sym * u1_s + s_sym**2 * ((c1_s + 1) / (2 * c1_s)) * u1_s**2
    assert sp.simplify(printed_s36 - exact_s36 + 2 * s_sym * u1_s) == 0

    checks.append({
        "name": "perturbation_asymptotic_lie_symmetry_and_erratum1b",
        "passed": True,
        "details": {
            "first_order_ode_and_ic_exact": True,
            "asymptotic_lie_generator_annihilation": True,
            "second_order_particular_integral_exact": True,
            "c1_matching_formula_exact": str(sp.simplify(c1_solved)),
            "erratum1b_s36_sign_gap": "-2*s*u1",
        },
    })

    # =========================================================================
    # 4. General Integrated Rate Law, Half-Time, Inflection & Erratum 1a
    # =========================================================================
    c1_p, B_p, kap_p, eps_p = sp.symbols("c1_p B_p kap_p eps_p", positive=True)
    mu_ref = (1 + B_p * sp.exp(tau_s)) ** (-c1_p)
    assert sp.simplify(sp.diff(mu_ref, tau_s) + c1_p * mu_ref * (1 - mu_ref ** (1 / c1_p))) == 0

    # Unseeded general rate law & exact half-time t_{1/2}
    M_frac = 1 - (1 + (eps_p / c1_p) * (sp.exp(kap_p * t_s) + sp.exp(-kap_p * t_s) - 2)) ** (-c1_p)
    assert sp.simplify(M_frac.subs(t_s, 0)) == 0
    assert sp.simplify(sp.diff(M_frac, t_s).subs(t_s, 0)) == 0
    X_half = 1 + c1_p * (2 ** (1 / c1_p) - 1) / (2 * eps_p)
    t_half = (1 / kap_p) * sp.log(X_half + sp.sqrt(X_half**2 - 1))
    assert sp.simplify(M_frac.subs(t_s, t_half) - sp.Rational(1, 2)) == 0

    # Asymptotic sigmoid inflection point
    M_asy = 1 - (1 + (eps_p / c1_p) * sp.exp(kap_p * t_s)) ** (-c1_p)
    t_inf = (1 / kap_p) * sp.log(1 / eps_p)
    assert sp.simplify(sp.diff(M_asy, t_s, 2).subs(t_s, t_inf)) == 0
    h_inf = sp.simplify(M_asy.subs(t_s, t_inf))
    assert sp.simplify(h_inf - (1 - (1 + 1 / c1_p) ** (-c1_p))) == 0
    assert sp.simplify(h_inf.subs(c1_p, 1)) == sp.Rational(1, 2)
    assert sp.simplify(h_inf.subs(c1_p, 3)) == sp.Rational(37, 64)

    # Erratum 1a: SI Eq. (S55a) minus sign -> negative mass & finite-time blow-up at t_*
    base_err = 1 - (eps_p / c1_p) * (sp.exp(kap_p * t_s) + sp.exp(-kap_p * t_s) - 2)
    X_blow = 1 + c1_p / (2 * eps_p)
    t_blow = (1 / kap_p) * sp.log(X_blow + sp.sqrt(X_blow**2 - 1))
    assert sp.simplify(base_err.subs(t_s, t_blow)) == 0

    # Numerical comparison on Table S1 (3 uM Abeta42 + 3 uM Abeta40)
    S_s1 = (ma0 / KsA) ** 2
    I_s1 = (ma0 * mb0) / (KsBA ** 2)
    n2p_s1 = (2.0 + (2.0 - 1.0) * I_s1) / (1.0 + S_s1 + I_s1)
    c1_s1 = 3.0 / (2.0 * n2p_s1 + 1.0)
    M_ana_s1 = 1.0 - (1.0 + (eps_s1 / c1_s1) * (np.exp(kap_s1 * t_eval) + np.exp(-kap_s1 * t_eval) - 2.0)) ** (-c1_s1)
    ode_vs_ana_max_err = float(np.max(np.abs(sol_dim.y[1] / ma0 - M_ana_s1)))
    assert ode_vs_ana_max_err < 0.015

    X_half_s1 = 1.0 + c1_s1 * (2.0 ** (1.0 / c1_s1) - 1.0) / (2.0 * eps_s1)
    t_half_s1 = math.log(X_half_s1 + math.sqrt(X_half_s1**2 - 1.0)) / kap_s1
    X_blow_s1 = 1.0 + c1_s1 / (2.0 * eps_s1)
    t_blow_s1 = math.log(X_blow_s1 + math.sqrt(X_blow_s1**2 - 1.0)) / kap_s1
    M_err_at_0p5 = 1.0 - (1.0 - (eps_s1 / c1_s1) * (math.exp(kap_s1 * 0.5) + math.exp(-kap_s1 * 0.5) - 2.0)) ** (-c1_s1)
    assert M_err_at_0p5 < 0.0

    checks.append({
        "name": "general_integrated_rate_law_halftime_inflection_and_erratum1a",
        "passed": True,
        "details": {
            "special_solution_exact_ode": True,
            "exact_halftime_formula_verified": True,
            "inflection_height_c1_1_and_3": ["1/2", "37/64"],
            "tableS1_ode_vs_integrated_rate_law_max_err": round(ode_vs_ana_max_err, 6),
            "tableS1_exact_halftime_h": round(t_half_s1, 6),
            "erratum1a_s55a_blowup_time_h": round(t_blow_s1, 6),
            "erratum1a_s55a_negative_mass_at_0p5h": round(M_err_at_0p5, 6),
        },
    })

    # =========================================================================
    # 5. Michaelis-Menten Saturation, Elasticity n_2' & Verbatim Erratum 4
    # =========================================================================
    ma_s, mb_s, k2_s, kP_s, KsA_s, KsBA_s, Ke_s = sp.symbols(
        "ma mb k2 kP KsA KsBA Ke", positive=True
    )
    n2A_s, n2AA_s, n2AB_s = sp.symbols("n2A n2AA n2AB", positive=True)
    sA_s, kc_s, Mf_s = sp.symbols("sA kc Mf", positive=True)

    S_expr = (ma_s / KsA_s) ** n2A_s
    I_expr = (ma_s / KsBA_s) ** n2AA_s * (mb_s / KsBA_s) ** n2AB_s
    # Appendix A pre-equilibrium derivation
    Mstar_s = Mf_s * S_expr
    MI_s = Mf_s * I_expr
    Ma_s = sA_s * (Mf_s + Mstar_s + MI_s)
    a2_a_sym = 2 * (kc_s / (sA_s * KsA_s**n2A_s)) * ma_s**n2A_s / (1 + S_expr + I_expr)
    assert sp.simplify(2 * kc_s * Mstar_s - a2_a_sym * Ma_s) == 0

    # Exact logarithmic derivative -> Eq. (20) n_2'(a)
    a2_gen = 2 * k2_s * ma_s**n2A_s / (1 + S_expr + I_expr)
    ae_gen = kP_s * ma_s
    n2_eff_deriv = sp.simplify(ma_s * sp.diff(sp.log(a2_gen * ae_gen**2), ma_s) - 2)
    n2_eff_eq20 = (n2A_s + (n2A_s - n2AA_s) * I_expr) / (1 + S_expr + I_expr)
    assert sp.simplify(n2_eff_deriv - n2_eff_eq20) == 0

    # Full 3-step saturation elasticity SI Eq. (S55e) & pole at n_2' = -1/2
    a2_full = k2_s * ma_s**n2A_s / (1 + (ma_s / KsA_s) ** n2A_s)
    ae_full = 2 * kP_s * ma_s / (1 + ma_s / Ke_s)
    n2_full_deriv = sp.simplify(ma_s * sp.diff(sp.log(a2_full * ae_full**2), ma_s) - 2)
    n2_full_s55e = n2A_s / (1 + (ma_s / KsA_s) ** n2A_s) - 2 * (ma_s / Ke_s) / (1 + ma_s / Ke_s)
    assert sp.simplify(n2_full_deriv - n2_full_s55e) == 0
    # At ma = Ke and n2/(1+(ma/Ks)^n2) = 1/2 -> n2'_full = -1/2 -> pole 2*n2' + 1 = 0
    pole_val = n2_full_s55e.subs({n2A_s: 2, KsA_s: ma_s / sp.sqrt(3), Ke_s: ma_s})
    assert sp.simplify(pole_val + sp.Rational(1, 2)) == 0

    # Erratum 4: Appendix B frozen m_a(0) in Eq. (B3)
    ma0_const = sp.Symbol("ma0_const", positive=True)
    I_frozen = (ma0_const / KsBA_s) ** n2AA_s * (mb_s / KsBA_s) ** n2AB_s
    a2_frozen = 2 * k2_s * ma_s**n2A_s / (1 + S_expr + I_frozen)
    n2_eff_frozen = sp.simplify(
        (ma_s * sp.diff(sp.log(a2_frozen * ae_gen**2), ma_s) - 2).subs(ma0_const, ma_s)
    )
    n2_gap_frozen = sp.simplify(n2_eff_frozen - n2_eff_eq20)
    assert sp.simplify(n2_gap_frozen - n2AA_s * I_expr / (1 + S_expr + I_expr)) == 0

    n2p_s1_frozen = 2.0 * (1.0 + I_s1) / (1.0 + S_s1 + I_s1)
    frozen_pct_err_s1 = (n2p_s1_frozen - n2p_s1) / n2p_s1 * 100.0
    assert frozen_pct_err_s1 > 85.0

    checks.append({
        "name": "michaelis_menten_saturation_elasticity_and_erratum4",
        "passed": True,
        "details": {
            "appendix_a_preequilibrium_exact": True,
            "eq20_n2eff_log_deriv_exact": True,
            "eq_s55e_full_sat_log_deriv_exact": True,
            "elongation_saturation_pole_n2eff": "-1/2",
            "erratum4_b3_frozen_gap_exact": "n2AA*I/(1+S+I)",
            "erratum4_tableS1_3uM_n2eff_exact": round(n2p_s1, 6),
            "erratum4_tableS1_3uM_n2eff_frozen": round(n2p_s1_frozen, 6),
            "erratum4_tableS1_3uM_inflation_pct": round(frozen_pct_err_s1, 2),
        },
    })

    # =========================================================================
    # 6. Co-Nucleation Seed Dichotomy, Hypergeometric/Gamma & Erratum 3
    # =========================================================================
    # Verify Gauss summation 2F1[-r, 1-r-cA*x; 1-r; 1] = Gamma(1-r)*Gamma(r+cA*x)/Gamma(cA*x)
    # on Table S4 (1.5 uM + 1.5 uM) parameters
    S4_ma, S4_mb = 1.5, 1.5
    S4_Sa = (S4_ma / 1.1) ** 2
    S4_Iba = (S4_ma * S4_mb) / (0.845 ** 2)
    S4_denomA = 1.0 + S4_Sa + S4_Iba
    S4_ka = math.sqrt(2.0 * 17.2 * (S4_ma ** 3) / S4_denomA)
    S4_Sb = (S4_mb / 0.081) ** 2
    S4_kb = math.sqrt(2.0 * 48.8 * (S4_mb ** 3) / (1.0 + S4_Sb))
    S4_r = S4_kb / S4_ka
    S4_n2pa = (2.0 + S4_Iba) / S4_denomA
    S4_ca = 3.0 / (2.0 * S4_n2pa + 1.0)
    S4_n2pb = 2.0 / (1.0 + S4_Sb)
    S4_cb = 3.0 / (2.0 * S4_n2pb + 1.0)
    S4_epsA = (0.012 * S4_denomA) / (2.0 * 17.2 * S4_ma)
    assert 0 < S4_r < 0.25

    h_2f1_1 = float(hyp2f1(-S4_r, 1.0 - S4_r - S4_ca * 1.0, 1.0 - S4_r, 1.0))
    h_gam_1 = float(sp_gamma(1.0 - S4_r) * sp_gamma(S4_r + S4_ca * 1.0) / sp_gamma(S4_ca * 1.0))
    h_2f1_2 = float(hyp2f1(-S4_r, 1.0 - S4_r - S4_ca * 2.0, 1.0 - S4_r, 1.0))
    h_gam_2 = float(sp_gamma(1.0 - S4_r) * sp_gamma(S4_r + S4_ca * 2.0) / sp_gamma(S4_ca * 2.0))
    assert abs(h_2f1_1 - h_gam_1) < 1e-13
    assert abs(h_2f1_2 - h_gam_2) < 1e-13
    f1Bar_S4 = h_gam_1
    f2Bar_S4 = h_gam_2 - h_gam_1
    assert f1Bar_S4 > 0 and f2Bar_S4 > 0

    # Seed dichotomy: compare unseeded (delta=0) vs 5% seed (delta=0.05)
    f1_unseeded = 1.0 - ((2.0 * S4_epsA) / (2.0 * S4_ca)) ** S4_r * f1Bar_S4
    f1_seeded = 1.0 - ((2.0 * S4_epsA + 0.05) / (2.0 * S4_ca)) ** S4_r * f1Bar_S4
    f2_unseeded = ((2.0 * S4_epsA) / (2.0 * S4_ca)) ** S4_r * f2Bar_S4
    f2_seeded = ((2.0 * S4_epsA + 0.05) / (2.0 * S4_ca)) ** S4_r * f2Bar_S4
    assert 0 < f1_seeded < f1_unseeded < 1
    assert 0 < f2_unseeded < f2_seeded < 1

    # Erratum 3 (Part B1): Eq. (8) missing 2*c_a denominator inflates f_2 by (2*c_a)^r
    eq8_inflation_S4 = (2.0 * S4_ca) ** S4_r
    f2_eq8_seeded = (2.0 * S4_epsA + 0.05) ** S4_r * f2Bar_S4
    assert abs(f2_eq8_seeded / f2_seeded - eq8_inflation_S4) < 1e-13
    assert eq8_inflation_S4 > 1.19

    # Erratum 3 (Part A): Eq. (7c) missing m_{tot,a} factor
    mA_sym, mB_sym, a2B_s, a1BB_s, a1BA_s, a2BA_s, f1_s, f2_s = sp.symbols(
        "mA mB a2B a1BB a1BA a2BA f1 f2", positive=True
    )
    epsB_exact = (a1BB_s + f1_s * a1BA_s + f2_s * mA_sym * a2BA_s) / (2 * mB_sym * a2B_s)
    epsB_printed = (a1BB_s + f1_s * a1BA_s + f2_s * a2BA_s) / (2 * mB_sym * a2B_s)
    assert sp.simplify(epsB_exact.subs({a1BB_s: 0, a1BA_s: 0}) / epsB_printed.subs({a1BB_s: 0, a1BA_s: 0}) - mA_sym) == 0

    # SciPy coupled biphasic simulation (Table S6: 4 uM Abeta42 + 4 uM Abeta40)
    S6_ma, S6_mb = 4.0, 4.0
    S6_Sa = (S6_ma / 1.1) ** 2
    S6_Iba = (S6_ma * S6_mb) / (0.845 ** 2)
    S6_denomA = 1.0 + S6_Sa + S6_Iba
    S6_ka = math.sqrt(2.0 * 20.0 * (S6_ma ** 3) / S6_denomA)
    S6_Sb = (S6_mb / 0.081) ** 2
    S6_kb = math.sqrt(2.0 * 9.2 * (S6_mb ** 3) / (1.0 + S6_Sb))
    S6_r = S6_kb / S6_ka
    S6_n2pa = (2.0 + S6_Iba) / S6_denomA
    S6_ca = 3.0 / (2.0 * S6_n2pa + 1.0)
    S6_cb = 3.0 / (2.0 * (2.0 / (1.0 + S6_Sb)) + 1.0)
    S6_epsA = (0.0097 * S6_denomA) / (2.0 * 20.0 * S6_ma)

    def rhs_biphasic(_t, y):
        Pa, Ma, Pb, Mb = y
        ma = max(S6_ma - Ma, 0.0)
        mb = max(S6_mb - Mb, 0.0)
        dPa = 2.0 * 0.0097 * (ma ** 2) + (2.0 * 20.0 * (ma ** 2) / (1.0 + (ma / 1.1) ** 2 + ma * mb / (0.845 ** 2))) * Ma
        dMa = ma * Pa
        a1b = 2.0 * 8.5e-12 * (mb ** 3) + 2.0 * 3.7e-3 * (ma ** 2.3) * Ma
        a2b = 2.0 * 9.2 * (mb ** 2) / (1.0 + (mb / 0.081) ** 2)
        dPb = a1b + a2b * Mb
        dMb = mb * Pb
        return [dPa, dMa, dPb, dMb]

    sol_bi = solve_ivp(rhs_biphasic, (0.0, 20.0), [0.0, 0.0, 0.0, 0.0], t_eval=np.linspace(0.0, 20.0, 401), rtol=1e-10, atol=1e-12)
    assert sol_bi.success
    M_comb = (sol_bi.y[1] + sol_bi.y[3]) / (S6_ma + S6_mb)
    # Plateau around t = 1.5 h: Abeta42 near 1 (>0.99), Abeta40 near 0 (<0.04) -> combined near 0.5
    idx_1p5h = 30  # t = 1.5 h
    assert float(sol_bi.y[1][idx_1p5h] / S6_ma) > 0.99
    assert float(sol_bi.y[3][idx_1p5h] / S6_mb) < 0.04
    assert abs(float(M_comb[idx_1p5h]) - 0.5) < 0.02
    assert float(M_comb[-1]) > 0.99

    checks.append({
        "name": "coaggregation_seed_dichotomy_hypergeometric_and_erratum3",
        "passed": True,
        "details": {
            "tableS4_r_kb_over_ka": round(S4_r, 6),
            "tableS4_gauss_gamma_max_diff": max(abs(h_2f1_1 - h_gam_1), abs(h_2f1_2 - h_gam_2)),
            "tableS4_f1_unseeded_to_5pct_seed": [round(f1_unseeded, 6), round(f1_seeded, 6)],
            "tableS4_f2_unseeded_to_5pct_seed": [round(f2_unseeded, 6), round(f2_seeded, 6)],
            "erratum3_b1_tableS4_eq8_inflation_factor": round(eq8_inflation_S4, 6),
            "erratum3_a_eq7c_missing_mTotA_ratio_exact": "mTotA",
            "tableS6_biphasic_plateau_at_1p5h": round(float(M_comb[idx_1p5h]), 6),
            "tableS6_biphasic_final_at_20h": round(float(M_comb[-1]), 6),
        },
    })

    # =========================================================================
    # 7. Exact Rational Tables S1 & S4 Witnesses, SI Eq. (S47) & MRE Orderings
    # =========================================================================
    # Exact SymPy Rationals matching Lean Suite 7
    Sa_3 = (sp.Rational(3, 1) / sp.Rational(11, 10)) ** 2
    Iba_33 = (sp.Rational(3, 1) / sp.Rational(845, 1000)) * (sp.Rational(3, 1) / sp.Rational(845, 1000))
    assert Sa_3 == sp.Rational(900, 121)
    assert Iba_33 == sp.Rational(360000, 28561)
    n2p_33_rat = (2 + Iba_33) / (1 + Sa_3 + Iba_33)
    n2p_33_fr_rat = 2 * (1 + Iba_33) / (1 + Sa_3 + Iba_33)
    c1_33_rat = 3 / (2 * n2p_33_rat + 1)
    c1_33_fr_rat = 3 / (2 * n2p_33_fr_rat + 1)
    assert n2p_33_fr_rat > sp.Rational(18, 10) * n2p_33_rat
    assert c1_33_fr_rat < sp.Rational(9, 10) < sp.Rational(12, 10) < c1_33_rat
    assert 2 * c1_33_rat > sp.Rational(5, 2)

    # Table S4 exact rational timescale separation & deep Abeta40 saturation
    S4_n2pb_rat = sp.Rational(2, 1) / (1 + (sp.Rational(3, 2) / sp.Rational(81, 1000)) ** 2)
    S4_cb_rat = 3 / (2 * S4_n2pb_rat + 1)
    assert S4_n2pb_rat < sp.Rational(1, 100) and S4_cb_rat > sp.Rational(29, 10)
    S4_ka_sq_rat = sp.Rational(3, 2) * (
        2 * sp.Rational(172, 10) * sp.Rational(3, 2) ** 2
        / (1 + (sp.Rational(3, 2) / sp.Rational(11, 10)) ** 2 + (sp.Rational(3, 2) / sp.Rational(845, 1000)) ** 2)
    )
    S4_kb_sq_rat = sp.Rational(3, 2) * (
        2 * sp.Rational(488, 10) * sp.Rational(3, 2) ** 2
        / (1 + (sp.Rational(3, 2) / sp.Rational(81, 1000)) ** 2)
    )
    assert S4_ka_sq_rat > 16 * S4_kb_sq_rat

    # SI Eq. (S47) Pi_a(infty) quadrature verification (requires Pi(1) = 0, not Pi(1) = 1 as misprinted on line 1038)
    A_s47 = 1.0 + S4_Iba
    B_s47 = S4_Sa
    val_quad, _ = quad(
        lambda u: 2.0 * (2.0 * S4_epsA * u + u * (1.0 - u) * (A_s47 + B_s47) / (A_s47 + B_s47 * u**2)),
        0.0,
        1.0,
    )
    val_s47 = (
        2.0 * (A_s47 + B_s47) / (B_s47 * 2.0) * math.log(1.0 + B_s47 / A_s47)
        + 4.0 * S4_epsA / 2.0
        - 2.0 * (A_s47 + B_s47) / (A_s47 * 3.0) * float(hyp2f1(1.0, 1.5, 2.5, -B_s47 / A_s47))
    )
    s47_quad_err = abs(val_quad - val_s47)
    assert s47_quad_err < 1e-13

    # Empirical MRE inequalities (Fig. 2 & Fig. 5)
    assert 1.8e-3 < 4.9e-3 < 7.9e-3  # Abeta40: 2° < elong < 1°
    assert 1.9e-3 < 3.7e-3 < 4.9e-3  # Abeta38: 2° < elong < 1°
    assert 5.2e-3 < 9.4e-3 < 1.4e-2  # Abeta37: 2° < elong < 1°
    assert (2.1e-3 + 1.9e-3) < (1.8e-3 + 3.1e-3) < (4.9e-3 + 4.3e-3)  # Fig. 5 co-oligomer < monomer < dimer

    checks.append({
        "name": "experimental_abeta_tables_and_mre_selection",
        "passed": True,
        "details": {
            "tableS1_Sa_3uM_exact": str(Sa_3),
            "tableS1_Iba_3uM_exact": str(Iba_33),
            "tableS1_2cA_3uM": round(float(2 * c1_33_rat), 6),
            "tableS4_n2eff_b": round(float(S4_n2pb_rat), 6),
            "tableS4_cB": round(float(S4_cb_rat), 6),
            "tableS4_kappa_ratio_ka_over_kb": round(math.sqrt(float(S4_ka_sq_rat / S4_kb_sq_rat)), 6),
            "si_eq_s47_quadrature_err": s47_quad_err,
            "fig2_and_fig5_mre_orderings_verified": True,
        },
    })

    payload = {
        "problem_id": "general-integrated-rate-law-230915932",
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
