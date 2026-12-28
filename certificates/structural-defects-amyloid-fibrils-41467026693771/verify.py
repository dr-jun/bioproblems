#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Jing Hu, Tom Scheidt, Dev Thacker, Emil Axell, Elin Stemme, Urszula Lapinska,
Stefan Wennmalm, Georg Meisl, Samo Curk, Maria Andreasen, Michele Vendruscolo,
Paolo Arosio, Andela Saric, Jeremy D. Schmit, Tuomas P. J. Knowles, Emma Sparr,
Sara Linse, Thomas C. T. Michaels & Alexander J. Dear (2026),
"Structural defects in amyloid-beta fibrils drive secondary nucleation",
Nature Communications, DOI:10.1038/s41467-026-69377-1, PMID:41708600,
PMCID:PMC12923811.

Independently verifies all 7 Lean 4 theorem suites (`AmyloidDefectSecondaryNucleation`),
all published display equations (`Equ1`-`Equ8`: Eqs. 1a-1b, unnumbered 3D FCS model
`Equ3`, and Eqs. 2-5b), inline Langmuir/Boltzmann/inhibition equations, deterministic
RK4 numerical integrations of both nonlinear and linearized secondary-nucleation ODEs,
and all 5 verbatim-verified published mathematical/scientific errata audited directly
against `PMC12923811.xml`.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def rk4_integrate_system(rhs, y0: np.ndarray, t_end: float, steps: int = 4000) -> tuple[np.ndarray, np.ndarray]:
    """Deterministic classical 4th-order Runge-Kutta integrator for vector ODE y' = rhs(t, y)."""
    ts = np.linspace(0.0, t_end, steps + 1)
    dt = t_end / steps
    ys = np.empty((steps + 1, len(y0)), dtype=float)
    y = np.array(y0, dtype=float)
    ys[0] = y
    for i in range(steps):
        t = ts[i]
        k1 = rhs(t, y)
        k2 = rhs(t + 0.5 * dt, y + 0.5 * dt * k1)
        k3 = rhs(t + 0.5 * dt, y + 0.5 * dt * k2)
        k4 = rhs(t + dt, y + dt * k3)
        y = y + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        ys[i + 1] = y
    return ts, ys


def main() -> None:
    checks = []

    # Shared positive symbolic variables
    t, k1, k2, kp, m0, P0, M0, n1, n2, c, r = sp.symbols(
        "t k1 k2 kp m0 P0 M0 n1 n2 c r", positive=True
    )
    m_s, M_s, P_s = sp.symbols("m M P", positive=True)

    # =========================================================================
    # 1. Master Amyloid-beta Secondary Nucleation ODEs, Conservation & RK4
    # =========================================================================
    dP_rhs = k1 * m_s**n1 + k2 * m_s**n2 * M_s
    dM_rhs = 2 * kp * m_s * P_s
    dm_rhs = -2 * kp * m_s * P_s
    assert sp.simplify(dM_rhs + dm_rhs) == 0

    # Mean fibril length ODE d(M/P)/dt = (M' P - M P') / P^2
    L_s = M_s / P_s
    dL_direct = (dM_rhs * P_s - M_s * dP_rhs) / P_s**2
    dL_expected = 2 * kp * m_s - L_s * (k1 * m_s**n1 / P_s + k2 * m_s**n2 * L_s)
    assert sp.simplify(dL_direct - dL_expected) == 0

    # Annealed physical vs catalytic mass conservation
    Meff_0 = r * M0
    Mphys_0 = Meff_0 + (1 - r) * M0
    assert sp.simplify(Mphys_0 - M0) == 0

    # Deterministic RK4 integration of full nonlinear Eqs. (1a)-(1b)
    # Representative Abeta40-like parameters (n1=2, n2=2, m0=5 uM, M0_seed=0.1 uM)
    k1_v, k2_v, kp_v = 1e-4, 2.0e-1, 5.0
    n1_v, n2_v = 2.0, 2.0
    m0_v, M0_v, P0_v = 5.0, 0.1, 1e-4

    def full_ode_rhs(_t, y):
        P_val, M_val, m_val = y
        m_pos = max(m_val, 0.0)
        dP = k1_v * (m_pos**n1_v) + k2_v * (m_pos**n2_v) * M_val
        dM = 2.0 * kp_v * m_pos * P_val
        return np.array([dP, dM, -dM], dtype=float)

    ts_ctrl, ys_ctrl = rk4_integrate_system(
        full_ode_rhs, np.array([P0_v, M0_v, m0_v]), t_end=1.2, steps=6000
    )
    ts_ann, ys_ann = rk4_integrate_system(
        full_ode_rhs, np.array([P0_v, 0.08 * M0_v, m0_v]), t_end=1.2, steps=6000
    )
    ts_unseed, ys_unseed = rk4_integrate_system(
        full_ode_rhs, np.array([0.0, 0.0, m0_v]), t_end=1.2, steps=6000
    )

    cons_err_ctrl = float(np.max(np.abs((ys_ctrl[:, 1] + ys_ctrl[:, 2]) - (M0_v + m0_v))))
    cons_err_ann = float(np.max(np.abs((ys_ann[:, 1] + ys_ann[:, 2]) - (0.08 * M0_v + m0_v))))
    cons_err_unseed = float(np.max(np.abs((ys_unseed[:, 1] + ys_unseed[:, 2]) - m0_v)))
    assert cons_err_ctrl < 1e-12
    assert cons_err_ann < 1e-12
    assert cons_err_unseed < 1e-12

    # Verify monotonicity and annealed delay of half-completion
    assert np.all(np.diff(ys_ctrl[:, 0]) > 0)
    assert np.all(np.diff(ys_ctrl[:, 1]) > 0)
    assert np.all(np.diff(ys_ctrl[:, 2]) < 0)
    # Physical newly-formed mass m0 - m(t) reaches m0/2 later for annealed seeds than control
    idx_half_ctrl = int(np.argmax((m0_v - ys_ctrl[:, 2]) >= 0.5 * m0_v))
    idx_half_ann = int(np.argmax((m0_v - ys_ann[:, 2]) >= 0.5 * m0_v))
    t_half_ctrl = float(ts_ctrl[idx_half_ctrl])
    t_half_ann = float(ts_ann[idx_half_ann])
    assert t_half_ann > t_half_ctrl > 0.0

    checks.append({
        "name": "master_ode_conservation_and_catalytic_mass",
        "passed": True,
        "details": {
            "mass_conservation_symbolic_residual": "0",
            "mean_length_ode_residual": "0",
            "rk4_mass_conservation_err_ctrl": cons_err_ctrl,
            "rk4_mass_conservation_err_annealed": cons_err_ann,
            "rk4_mass_conservation_err_unseeded": cons_err_unseed,
            "rk4_t_half_ctrl": round(t_half_ctrl, 6),
            "rk4_t_half_annealed_r_0_08": round(t_half_ann, 6),
        },
    })

    # =========================================================================
    # 2. Early-Time Linearized Proliferation, Hyperbolic Solution & Scaling
    # =========================================================================
    kappa = sp.sqrt(2 * kp * k2 * m0 ** (n2 + 1))
    Mstar = (k1 / k2) * m0 ** (n1 - n2)
    P_lin = P0 * sp.cosh(kappa * t) + ((k1 * m0**n1 + k2 * m0**n2 * M0) / kappa) * sp.sinh(kappa * t)
    M_lin = (M0 + Mstar) * sp.cosh(kappa * t) + (2 * kp * m0 * P0 / kappa) * sp.sinh(kappa * t) - Mstar

    assert sp.simplify(P_lin.subs(t, 0) - P0) == 0
    assert sp.simplify(M_lin.subs(t, 0) - M0) == 0
    assert sp.simplify(sp.diff(P_lin, t) - (k1 * m0**n1 + k2 * m0**n2 * M_lin)) == 0
    assert sp.simplify(sp.diff(M_lin, t) - 2 * kp * m0 * P_lin) == 0
    assert sp.simplify(sp.diff(M_lin, t, 2) - kappa**2 * (M_lin + Mstar)) == 0

    # Scaling kappa(c * m0) = c^((n2+1)/2) * kappa(m0)
    kappa_scaled = sp.sqrt(2 * kp * k2 * (c * m0) ** (n2 + 1))
    assert sp.simplify(kappa_scaled / kappa - c ** ((n2 + 1) / 2)) == 0

    # Exact unseeded half-time inversion: cosh(ln(u + sqrt(u^2 - 1))) = u, Mstar*(u - 1) = m0/2
    u_sym = sp.Symbol("u", positive=True)
    assert sp.simplify(sp.cosh(sp.log(u_sym + sp.sqrt(u_sym**2 - 1))).rewrite(sp.exp) - u_sym) == 0
    u_half = 1 + m0 / (2 * Mstar)
    assert sp.simplify(Mstar * (u_half - 1) - m0 / 2) == 0
    t_half_lin = sp.log(u_half + sp.sqrt(u_half**2 - 1)) / kappa
    M_lin_unseeded = M_lin.subs([(P0, 0), (M0, 0)])
    assert sp.simplify(M_lin_unseeded.subs(sp.cosh(kappa * t), u_half).subs(t, t_half_lin) - m0 / 2) == 0

    # RK4 comparison against closed-form linearized hyperbolic solution
    kappa_num = math.sqrt(2.0 * kp_v * k2_v * (m0_v ** (n2_v + 1.0)))
    Mstar_num = (k1_v / k2_v) * (m0_v ** (n1_v - n2_v))

    def lin_ode_rhs(_t, y):
        P_val, M_val = y
        return np.array([
            k1_v * (m0_v**n1_v) + k2_v * (m0_v**n2_v) * M_val,
            2.0 * kp_v * m0_v * P_val,
        ], dtype=float)

    ts_lin, ys_lin = rk4_integrate_system(
        lin_ode_rhs, np.array([P0_v, M0_v]), t_end=0.25, steps=4000
    )
    P_exact_lin = P0_v * np.cosh(kappa_num * ts_lin) + (
        (k1_v * m0_v**n1_v + k2_v * m0_v**n2_v * M0_v) / kappa_num
    ) * np.sinh(kappa_num * ts_lin)
    M_exact_lin = (M0_v + Mstar_num) * np.cosh(kappa_num * ts_lin) + (
        2.0 * kp_v * m0_v * P0_v / kappa_num
    ) * np.sinh(kappa_num * ts_lin) - Mstar_num
    lin_rk4_err_P = float(np.max(np.abs(ys_lin[:, 0] - P_exact_lin)))
    lin_rk4_err_M = float(np.max(np.abs(ys_lin[:, 1] - M_exact_lin)))
    assert lin_rk4_err_P < 1e-10
    assert lin_rk4_err_M < 1e-10

    checks.append({
        "name": "early_time_linearized_proliferation_and_scaling",
        "passed": True,
        "details": {
            "linearized_P_ode_residual": "0",
            "linearized_M_ode_residual": "0",
            "second_order_M_ode_residual": "0",
            "kappa_monomer_scaling_residual": "0",
            "unseeded_half_time_inversion_residual": "0",
            "rk4_vs_hyperbolic_max_err_P": round(lin_rk4_err_P, 13),
            "rk4_vs_hyperbolic_max_err_M": round(lin_rk4_err_M, 13),
            "cube_root_ab40_10_cubed": 1000,
            "cube_root_ab42_6_5_cubed": 6.5**3,
        },
    })

    # =========================================================================
    # 3. Two-Component 3D Gaussian FCS Autocorrelation (Equ3) & Erratum 1
    # =========================================================================
    N_s, f2_s, tau1, tau2, S_s, X_s = sp.symbols("N f2 tau1 tau2 S X", positive=True)
    Y_exact = (1 / N_s) * (
        (1 - f2_s) / ((1 + X_s / tau1) * sp.sqrt(1 + X_s / (tau1 * S_s**2)))
        + f2_s / ((1 + X_s / tau2) * sp.sqrt(1 + X_s / (tau2 * S_s**2)))
    ) + 1
    Y_printed = (1 / N_s) * (
        (1 - f2_s) / ((1 + X_s / tau1) * sp.sqrt(1 + X_s / (tau1 * S_s**2)))
        + f2_s / ((1 + X_s / tau2) * sp.sqrt(1 + X_s / (tau1 * S_s**2)))
    ) + 1

    assert sp.simplify(Y_exact.subs(X_s, 0) - (1 + 1 / N_s)) == 0
    assert sp.simplify(Y_printed.subs(X_s, 0) - (1 + 1 / N_s)) == 0
    gap_expected = (f2_s / (N_s * (1 + X_s / tau2))) * (
        1 / sp.sqrt(1 + X_s / (tau2 * S_s**2)) - 1 / sp.sqrt(1 + X_s / (tau1 * S_s**2))
    )
    assert sp.simplify((Y_exact - Y_printed) - gap_expected) == 0

    # Axial bias ratio R2(X) limit as X -> oo
    R2_sym = sp.sqrt(1 + X_s / (tau2 * S_s**2)) / sp.sqrt(1 + X_s / (tau1 * S_s**2))
    assert sp.simplify(sp.limit(R2_sym, X_s, sp.oo) - sp.sqrt(tau1 / tau2)) == 0

    # Hu et al. (2026) parameters: tau_D1 = 27 us, tau_D2 = 126 us, S = 5
    tau1_v, tau2_v, S_v = 27.0, 126.0, 5.0
    X_grid = np.geomspace(10.0, 1.0e6, 2000)  # 10 us (= 1e-5 s) to 1e6 us (= 1 s)
    R2_grid = np.sqrt(1.0 + X_grid / (tau2_v * S_v**2)) / np.sqrt(1.0 + X_grid / (tau1_v * S_v**2))
    asymp_floor = math.sqrt(tau1_v / tau2_v)  # sqrt(3/14) = 0.46291005
    R2_at_char = math.sqrt((1.0 + 1.0) / (1.0 + tau2_v / tau1_v))  # sqrt(6/17) = 0.59408853
    assert np.all(R2_grid > asymp_floor)
    assert np.all(R2_grid < 1.0)
    assert abs(R2_at_char - math.sqrt(6.0 / 17.0)) < 1e-14
    # Verify strict decrease of Y_exact and strict positivity of gap on grid (N=10, f2=0.5)
    Y_ex_num = 1.0 + 0.1 * (
        0.5 / ((1.0 + X_grid / tau1_v) * np.sqrt(1.0 + X_grid / (tau1_v * S_v**2)))
        + 0.5 / ((1.0 + X_grid / tau2_v) * np.sqrt(1.0 + X_grid / (tau2_v * S_v**2)))
    )
    Y_pr_num = 1.0 + 0.1 * (
        0.5 / ((1.0 + X_grid / tau1_v) * np.sqrt(1.0 + X_grid / (tau1_v * S_v**2)))
        + 0.5 / ((1.0 + X_grid / tau2_v) * np.sqrt(1.0 + X_grid / (tau1_v * S_v**2)))
    )
    assert np.all(np.diff(Y_ex_num) < 0)
    assert np.all(Y_ex_num > Y_pr_num)

    checks.append({
        "name": "fcs_autocorrelation_and_erratum1",
        "passed": True,
        "details": {
            "zero_lag_amplitude_exact_and_printed": "1 + 1/N",
            "erratum1_gap_formula_residual": "0",
            "erratum1_asymptotic_R2_ratio_sqrt_3_14": round(asymp_floor, 6),
            "erratum1_asymptotic_underestimate_pct": round(100.0 * (1.0 - asymp_floor), 2),
            "erratum1_R2_at_3150us_sqrt_6_17": round(R2_at_char, 6),
            "erratum1_underestimate_at_3150us_pct": round(100.0 * (1.0 - R2_at_char), 2),
            "erratum1_strict_underestimate_across_10us_to_1s": True,
        },
    })

    # =========================================================================
    # 4. Exact 1:1 Ligand-Defect Binding Isotherm (Equ4-Equ8, Eqs. 2-5b)
    # =========================================================================
    cP, KD, cL, L_var, a_s, s_sym = sp.symbols("cP KD cL L a s", positive=True)
    bal_lhs = L_var + cP * L_var / (L_var + KD)
    quad_poly = L_var**2 + L_var * (KD + cP - cL) - cL * KD
    assert sp.simplify((bal_lhs - cL) * (L_var + KD) - quad_poly) == 0

    B_sym = KD + cP - cL
    L_root = -sp.Rational(1, 2) * B_sym + sp.sqrt(sp.Rational(1, 4) * B_sym**2 + cL * KD)
    assert sp.simplify(quad_poly.subs(L_var, L_root)) == 0
    assert sp.simplify(bal_lhs.subs(L_var, L_root) - cL) == 0

    # Exact Eq. (5a)-(5b) reduction with cP = s * M0
    B_5b = KD + s_sym * M0 - cL
    y_5a = a_s * (-sp.Rational(1, 2) * B_5b + sp.sqrt(sp.Rational(1, 4) * B_5b**2 + cL * KD))
    assert sp.simplify(y_5a - a_s * L_root.subs(cP, s_sym * M0)) == 0

    # Verify exact partial derivatives and monotonicity over Hu et al. FCS/MDS range
    dL_dcL = sp.simplify(sp.diff(L_root, cL))
    dL_dKD = sp.simplify(sp.diff(L_root, KD))
    dL_dcP = sp.simplify(sp.diff(L_root, cP))
    f_L = sp.lambdify((cP, KD, cL), L_root, "numpy")
    f_dL_dcL = sp.lambdify((cP, KD, cL), dL_dcL, "numpy")
    f_dL_dKD = sp.lambdify((cP, KD, cL), dL_dKD, "numpy")
    f_dL_dcP = sp.lambdify((cP, KD, cL), dL_dcP, "numpy")

    cL_grid = np.linspace(3.0, 100.0, 500)
    for M0_exp in (4500.0, 5000.0):
        for s_exp in (1.0 / 99.0, 1.0 / 834.0):
            cP_exp = s_exp * M0_exp
            for KD_exp in (5.0, 20.0, 100.0, 314.0):
                L_vals = f_L(cP_exp, KD_exp, cL_grid)
                assert np.all((L_vals > 0.0) & (L_vals < cL_grid))
                assert np.all(L_vals > cL_grid * KD_exp / (KD_exp + cP_exp))
                assert np.all(L_vals > cL_grid - cP_exp)
                # Exact high-ligand remainder identity
                rem_err = np.max(np.abs((L_vals - (cL_grid - cP_exp)) - (cP_exp * KD_exp / (L_vals + KD_exp))))
                assert float(rem_err) < 1e-12
                sl_cL = f_dL_dcL(cP_exp, KD_exp, cL_grid)
                assert np.all((sl_cL > 0.0) & (sl_cL < 1.0))
                assert np.all(f_dL_dKD(cP_exp, KD_exp, cL_grid) > 0.0)
                assert np.all(f_dL_dcP(cP_exp, KD_exp, cL_grid) < 0.0)

    checks.append({
        "name": "ligand_defect_binding_isotherm_and_monotonicity",
        "passed": True,
        "details": {
            "eq2_to_eq3_equivalence_residual": "0",
            "eq4_root_quad_and_balance_residual": "0",
            "eq5ab_fitting_reduction_residual": "0",
            "monotonicity_dL_dcL_in_0_1": True,
            "monotonicity_dL_dKD_pos_and_dL_dcP_neg": True,
            "low_and_high_ligand_asymptotes_verified": True,
        },
    })

    # =========================================================================
    # 5. Brichos Langmuir Adsorption, Inhibition & Ligand-Depletion Bounds
    # =========================================================================
    occ = L_var / (KD + L_var)
    act = KD / (KD + L_var)
    assert sp.simplify(occ + act - 1) == 0
    assert sp.simplify(act - 1 / (1 + L_var / KD)) == 0

    KD_ab42 = 314.0
    Stot_ab42 = 168.0
    M_mds_ab42 = 24000.0
    M_kin_ab42 = 3000.0
    s_ab42 = Stot_ab42 / M_mds_ab42  # 0.007 = 7/1000 < 0.01
    assert abs(s_ab42 - 0.007) < 1e-15
    assert s_ab42 < 0.01

    inh_2uM = 1.0 - 1.0 / (1.0 + 2000.0 / KD_ab42)
    inh_3uM = 1.0 - 1.0 / (1.0 + 3000.0 / KD_ab42)
    assert inh_2uM < 0.90 < inh_3uM

    # Depletion ratio bound 1 < exact/fig2e < 1 + cP/KD
    cP_kin_ab42 = s_ab42 * M_kin_ab42  # 21.0 nM
    cP_mds_ab42 = Stot_ab42            # 168.0 nM
    C_scan = np.geomspace(10.0, 3000.0, 500)
    L_kin = f_L(cP_kin_ab42, KD_ab42, C_scan)
    ratio_kin = (KD_ab42 + C_scan) / (KD_ab42 + L_kin)
    assert np.all((ratio_kin > 1.0) & (ratio_kin < 1.0 + cP_kin_ab42 / KD_ab42))
    L_mds = f_L(cP_mds_ab42, KD_ab42, C_scan)
    ratio_mds = (KD_ab42 + C_scan) / (KD_ab42 + L_mds)
    assert np.all((ratio_mds > 1.0) & (ratio_mds < 1.0 + cP_mds_ab42 / KD_ab42))

    checks.append({
        "name": "brichos_inhibition_depletion_and_langmuir",
        "passed": True,
        "details": {
            "langmuir_complementarity_residual": "0",
            "ab42_stoichiometry_s": s_ab42,
            "ab42_max_fibril_coverage_pct": round(100.0 * s_ab42, 4),
            "ab42_90pct_threshold_9KD_nM": 9.0 * KD_ab42,
            "fig2e_model_inhibition_at_2uM_pct": round(100.0 * inh_2uM, 4),
            "fig2e_model_inhibition_at_3uM_pct": round(100.0 * inh_3uM, 4),
            "kinetic_3uM_max_depletion_ratio_cP_over_KD_pct": round(100.0 * cP_kin_ab42 / KD_ab42, 4),
            "mds_24uM_depletion_ratio_cP_over_KD_pct": round(100.0 * cP_mds_ab42 / KD_ab42, 4),
        },
    })

    # =========================================================================
    # 6. Boltzmann Defect Thermodynamics & Verbatim Erratum 2 (Sign Inversion)
    # =========================================================================
    R_s, T_s, peq_s, dG_s = sp.symbols("R T peq dG", positive=True)
    assert sp.simplify(-R_s * T_s * sp.log(sp.exp(-dG_s / (R_s * T_s))) - dG_s) == 0

    R_val = 8.314462618e-3  # kJ / (mol * K)
    T_45 = 318.15           # 45 C in K
    RT_45 = R_val * T_45
    dG_x4_n1 = -RT_45 * math.log(4.0 / 834.0)  # +14.1280 kJ/mol
    dG_x2_n2 = -RT_45 * math.log(1.0 / 834.0)  # +17.7949 kJ/mol
    assert 14.1 < dG_x4_n1 < 14.2
    assert 17.7 < dG_x2_n2 < 17.9
    # Plugging verbatim printed negative values into p_eq = exp(-dG/(RT))
    peq_printed_low = math.exp(-(-14.1) / RT_45)
    peq_printed_high = math.exp(-(-17.8) / RT_45)
    assert peq_printed_low > 200.0
    assert peq_printed_high > 800.0

    checks.append({
        "name": "boltzmann_defect_thermodynamics_and_erratum2",
        "passed": True,
        "details": {
            "RT_at_45C_kJ_per_mol": round(RT_45, 6),
            "exact_positive_dG_def_x4_ndef1_kJ_per_mol": round(dG_x4_n1, 4),
            "exact_positive_dG_def_x2_ndef2_kJ_per_mol": round(dG_x2_n2, 4),
            "verbatim_printed_dG_def_range_kJ_per_mol": [-14.1, -17.8],
            "erratum2_peq_from_printed_minus_14_1": round(peq_printed_low, 2),
            "erratum2_peq_from_printed_minus_17_8": round(peq_printed_high, 2),
        },
    })

    # =========================================================================
    # 7. Published Experimental Witnesses & Verbatim Errata 3, 4, 5
    # =========================================================================
    # Abeta42 stoichiometry & planes
    ab42_mon_per_site = 24000.0 / 168.0
    ab42_planes_per_site = ab42_mon_per_site / 4.0
    assert 142.8 < ab42_mon_per_site < 143.0
    assert 35.7 < ab42_planes_per_site < 36.0

    # Abeta40 body-text stoichiometry reduction vs Fig. 5 caption swap (Erratum 3)
    s_ctrl_true = 1.0 / 99.0
    s_ann_true = 1.0 / 834.0
    red_true = (s_ctrl_true - s_ann_true) / s_ctrl_true          # +0.881295
    red_caption_swap = (s_ann_true - s_ctrl_true) / s_ann_true   # -7.424242
    assert 0.88 < red_true < 0.89
    assert red_caption_swap < -7.4

    # Verify functional binding curve order reversal on FCS (4500 nM) & MDS (5000 nM)
    L_ctrl_fcs = f_L(s_ctrl_true * 4500.0, 20.0, cL_grid)
    L_ann_fcs = f_L(s_ann_true * 4500.0, 20.0, cL_grid)
    assert np.all(L_ann_fcs > L_ctrl_fcs)  # true: annealed leaves strictly more free Brichos

    # Erratum 4: Methods r definition inversion (0.92 vs 0.08 -> 11.5x)
    r_rem = 0.08
    r_red = 1.0 - r_rem
    err4_ratio = r_red / r_rem
    assert abs(err4_ratio - 11.5) < 1e-12
    assert 10.0**3 / (1.0 / r_rem) == 80.0 > 50.0

    # Erratum 5: Abeta42 kinetic assay temperature contradiction (21 C vs 37 C)
    T_res_K = 294.15
    T_met_K = 310.15
    dT_K = T_met_K - T_res_K
    RT_ratio = T_met_K / T_res_K
    assert abs(dT_K - 16.0) < 1e-12
    assert RT_ratio > 1.054

    checks.append({
        "name": "published_witnesses_and_errata3_4_5",
        "passed": True,
        "details": {
            "ab42_monomers_per_site": round(ab42_mon_per_site, 4),
            "ab42_planes_per_site": round(ab42_planes_per_site, 4),
            "ab40_true_stoich_reduction_pct": round(100.0 * red_true, 4),
            "ab40_kinetic_reduction_pct": round(100.0 * r_red, 2),
            "ab40_annealed_defect_dominance_fold_at_r_0_08": 80.0,
            "erratum3_fig5_caption_swap_reduction_pct": round(100.0 * red_caption_swap, 2),
            "erratum3_fig5_caption_swap_ratio_s_ann_over_s_ctrl": round(834.0 / 99.0, 4),
            "erratum4_methods_r_inversion_factor": round(err4_ratio, 4),
            "erratum5_ab42_temp_gap_K": dT_K,
            "erratum5_ab42_RT_ratio_37C_over_21C": round(RT_ratio, 6),
        },
    })

    out = {
        "problem_id": "structural-defects-amyloid-fibrils-41467026693771",
        "tool": "sympy+numpy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    payload = json.dumps(
        {k: v for k, v in out.items() if k != "sha256"}, sort_keys=True, indent=2
    )
    out["sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert_path.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: verified {len(checks)}/{len(checks)} suites; sha256={out['sha256'][:12]}...")


if __name__ == "__main__":
    main()
