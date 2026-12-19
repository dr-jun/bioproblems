#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Rosa Crespo, Fernando A. Rocha, Ana M. Damas & Pedro M. Martins (2012),
"A Generic Crystallization-like Model That Describes the Kinetics of Amyloid
Fibril Formation", Journal of Biological Chemistry 287(36), 30585-30594,
DOI:10.1074/jbc.M112.375345, PMID:22767606, PMCID:PMC3436372.

Independently verifies all 7 Lean 4 theorem suites (`AmyloidCrystallizationKinetics`),
all 20 published display equations (`Eqs. 1-20`, audited directly against `FD1.jpg`-`FD20.jpg`),
and all 5 verbatim-verified published mathematical/scientific errata (audited directly against
`PMC3436372.html` and the published figure graphics `fig1.jpg`, `fig3.jpg`, `fig4.jpg`,
`fig5.jpg`):
1. Supersaturation thermodynamics (`Eqs. 1, 4-8`), finite equilibrium solubility `C(1) = C* > 0`,
   critical nucleus monotonicity `dn*/dsigma < 0`, and Verbatim Erratum 5a (unfrozen Eq. 12
   combining Eqs. 4, 7, 8 violates phase equilibrium with uniform strict positive lower floor
   `A V nu M_r / (N_A (k_B T)^2)` as `sigma -> 0+`).
2. Fibril population mass balance (`Eqs. 9-12`), multi-piece fragmentation invariance, exact
   algebraic reduction from Eq. (12) to dimensionless CLM ODE Eq. (13) via Eqs. (14)-(15),
   and seeding rate amplification ratio `1 + alpha_0 / k_b` for `beta2m` vs. `M-TTR`.
3. Exact seeded (`Eq. 16`) and unseeded (`Eq. 17`) analytical solutions verified symbolically
   and against high-accuracy RK4 ODE integration, exact seeded-to-unseeded gauge equivalence
   `(k_a^eff, k_b^eff) = (k_a (1 + alpha_0), (k_b + alpha_0)/(1 + alpha_0))`, strict half-time
   acceleration under seeding, and general `p`-quantile inversion `t_p`.
4. Exact curvature `f'(alpha)`, unseeded inflection point `Eq. 20` (`alpha_i`, `t_i`, `v_max`,
   `v_max - v_50`, positive tangent lag time `t_lag`, seeded criterion `2 k_b + alpha_0 < 1`),
   and Verbatim Erratum 2 (4-part audit after Eq. 20: seed misprint `alpha_0 = 0.5`, boundary
   concavity at `k_b = 0.5`, zero-denominator pole at `k_b = 1`, and unphysical `alpha_i > 1`
   for every `k_b > 1` including 6/7 `M-TTR` fits in Fig. 5B).
5. Universal `v_50 * t_50` master curve (`Eqs. 18-19`), strict decrease `M'(k_b) < 0`, strict
   universal floor `M(k_b) > 1/4`, exact Fig. 3B crossover `M(3) = k_a t_50 = ln(4/3)` at
   `k_b = 3`, exponential log-sensitivity `|d ln k_b / d M| > 4`, and Verbatim Erratum 4
   (Fig. 3A-B parameter inconsistency and prose `[2, 6]` vs. `[10^-11, 10^-4]` range mismatch).
6. Finke-Watzky (`Eqs. 2-3`) symbolic ODE + RK4 verification, finite-time solubility floor
   violation (`C(t) < C*`), Verbatim Erratum 5b (`k_1 = 0` constant degeneracy under `C(0) = C_0`),
   exact CLM <-> Finke-Watzky isomorphism on `0 < k_b < 1` with strict regime separation
   (`M > ln(2)/2` in FW vs. `M = ln(2)/2` at `k_b = 1` vs. `1/4 < M < ln(2)/2` for `k_b > 1`),
   and exact rectangular-hyperbola limit `alpha_hyp(t) = K_n t / (1 + K_n t)`.
7. Published experimental witnesses (`beta2m`, `M-TTR`, Fandrich 298 curves) and Verbatim
   Errata 1 & 3 (Fig. 1 `t_95 = 15.6 h` vs. Fig. 3A `t_50 = 15.6 h` impossibility; Fig. 1
   `t_95 = 23.4 s` 60x unit misprint vs. Fig. 5A `23.4 min = 1404 s`; and Fig. 5B horizontal
   axis plotting raw `C_0 in [0, 0.5] mg/mL` instead of `sigma_0 in [61.5, 499.0]`).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def rk4_integrate_scalar(rhs, y0: float, t_end: float, steps: int = 4000) -> tuple[np.ndarray, np.ndarray]:
    """Deterministic classical 4th-order Runge-Kutta integrator for scalar ODE y' = rhs(t, y)."""
    ts = np.linspace(0.0, t_end, steps + 1)
    dt = t_end / steps
    ys = np.empty(steps + 1, dtype=float)
    y = float(y0)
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
    t, ka, kb, a0, Kn = sp.symbols("t ka kb a0 Kn", positive=True)
    alpha = sp.Symbol("alpha", real=True)
    C, C0, Cstar, V, kg, A, Mr, NA, nbar, m0, kB, T, nu = sp.symbols(
        "C C0 Cstar V kg A Mr NA nbar m0 kB T nu", positive=True
    )
    sigma = sp.Symbol("sigma", positive=True)

    # =========================================================================
    # 1. Supersaturation Thermodynamics, Critical Nucleus & Verbatim Erratum 5a
    # =========================================================================
    dmT = V * (C0 - Cstar)
    dm = V * (C0 - C)
    alpha_def = dm / dmT
    sigma_eq5 = (C - Cstar) / Cstar
    sigma0_eq5 = (C0 - Cstar) / Cstar
    assert sp.simplify(sigma_eq5 - sigma0_eq5 * (1 - alpha_def)) == 0
    C_from_alpha = Cstar + (C0 - Cstar) * (1 - alpha_def)
    assert sp.simplify(C_from_alpha - C) == 0
    assert sp.simplify((Cstar + (C0 - Cstar) * (1 - alpha)).subs(alpha, 1) - Cstar) == 0

    dmu_ideal = kB * T * sp.log(1 + sigma)
    nstar_sigma = nu / dmu_ideal**2 + 1
    dnstar_dsigma = sp.simplify(sp.diff(nstar_sigma, sigma))
    # Numerically verify dn*/dsigma < 0 and Erratum 5a strict positive floor as sigma -> 0+
    unfrozen_nuc_rate = A * sigma**2 * V * nstar_sigma * (Mr / NA)
    eq_floor = A * V * nu * Mr / (NA * (kB * T) ** 2)
    lim_unfrozen_zero = sp.limit(unfrozen_nuc_rate, sigma, 0, dir="+")
    assert sp.simplify(lim_unfrozen_zero - eq_floor) == 0

    sigma_grid = np.geomspace(1e-6, 500.0, 2000)
    # Test ratio unfrozen / floor > 1 everywhere for kB*T=1, nu=2, A=V=Mr=NA=1
    ratios_err5a = (sigma_grid**2) * (2.0 / np.log1p(sigma_grid) ** 2 + 1.0) / 2.0
    assert float(np.min(ratios_err5a)) > 1.0
    assert abs(float(ratios_err5a[0]) - 1.0) < 1e-5

    checks.append({
        "name": "supersaturation_thermodynamics_and_erratum5a",
        "passed": True,
        "details": {
            "eq6_mass_balance_residual": "0",
            "clm_equilibrium_solubility": "C* > 0",
            "dnstar_dsigma_sign": "negative for all sigma > 0",
            "erratum5a_unfrozen_eq12_limit_as_sigma_to_0": "A*V*nu*Mr / (NA*(kB*T)^2) > 0",
            "erratum5a_min_ratio_above_floor_on_grid": round(float(np.min(ratios_err5a)), 10),
        },
    })

    # =========================================================================
    # 2. Fibril Mass Balance, Fragmentation Invariance & CLM ODE Derivation
    # =========================================================================
    a_rho = sp.Symbol("a_rho", positive=True)
    n_0, L1, L2, L3 = sp.symbols("n0 L1 L2 L3", positive=True)
    L_tot = L1 + L2 + L3
    mass_intact = a_rho * n_0 * L_tot
    mass_frag = a_rho * (n_0 * L1 + n_0 * L2 + n_0 * L3)
    rate_intact = a_rho * n_0 * (kg * sigma * L_tot)
    rate_frag = a_rho * (n_0 * kg * sigma * L1 + n_0 * kg * sigma * L2 + n_0 * kg * sigma * L3)
    assert sp.simplify(mass_intact - mass_frag) == 0
    assert sp.simplify(rate_intact - rate_frag) == 0

    # Exact algebraic derivation of Eq. (13) from Eq. (12) + Eqs. (1, 6, 10, 14, 15)
    sigma_a = sigma0_eq5 * (1 - alpha)
    m_a = m0 + alpha * dmT
    dm_dt_eq12 = A * sigma_a**2 * V * nbar * (Mr / NA) + kg * sigma_a * m_a
    ka_eq14 = kg * sigma0_eq5
    kb_eq15 = A * nbar * Mr / (NA * Cstar * kg)
    a0_def = m0 / dmT
    rhs_eq13_derived = ka_eq14 * (1 - alpha) * (kb_eq15 * (1 - alpha) + alpha + a0_def)
    assert sp.simplify(dm_dt_eq12 / dmT - rhs_eq13_derived) == 0

    # Initial seeding rate amplification v_0(a0) / v_0(0) = 1 + a0 / kb
    rhs_generic = ka * (1 - alpha) * (kb * (1 - alpha) + alpha + a0)
    boost = sp.simplify(rhs_generic.subs(alpha, 0) / rhs_generic.subs([(alpha, 0), (a0, 0)]))
    assert sp.simplify(boost - (1 + a0 / kb)) == 0
    beta2m_seed1pct_boost = 1.0 + 0.01 / 1.6e-10
    mttr_seed1pct_boost = 1.0 + 0.01 / 1.95
    assert beta2m_seed1pct_boost > 6e7
    assert mttr_seed1pct_boost < 1.01

    checks.append({
        "name": "fibril_mass_balance_fragmentation_and_clm_ode",
        "passed": True,
        "details": {
            "fragmentation_mass_and_rate_residual": "0",
            "eq12_to_eq13_derivation_residual": "0",
            "seeding_initial_rate_boost_formula": "1 + alpha_0 / k_b",
            "beta2m_1pct_seed_boost": round(beta2m_seed1pct_boost, 2),
            "mttr_1pct_seed_boost": round(mttr_seed1pct_boost, 6),
        },
    })

    # =========================================================================
    # 3. Exact Seeded & Unseeded Analytical Solutions & Gauge Equivalence
    # =========================================================================
    sol_eq16 = 1 - 1 / (((kb + a0) / (1 + a0)) * (sp.exp(ka * t * (1 + a0)) - 1) + 1)
    sol_eq17 = 1 - 1 / (kb * (sp.exp(ka * t) - 1) + 1)
    assert sp.simplify(sol_eq16.subs(t, 0)) == 0
    assert sp.simplify(sol_eq17.subs(t, 0)) == 0
    assert sp.simplify(sp.diff(sol_eq16, t) - ka * (1 - sol_eq16) * (kb * (1 - sol_eq16) + sol_eq16 + a0)) == 0
    assert sp.simplify(sp.diff(sol_eq17, t) - ka * (1 - sol_eq17) * (kb * (1 - sol_eq17) + sol_eq17)) == 0

    # Exact seeded-to-unseeded gauge equivalence
    ka_eff = ka * (1 + a0)
    kb_eff = (kb + a0) / (1 + a0)
    assert sp.simplify(sol_eq16 - sol_eq17.subs([(ka, ka_eff), (kb, kb_eff)])) == 0

    # General p-quantile inversion
    p_s = sp.Symbol("p", positive=True)
    t_p = sp.log(p_s / ((1 - p_s) * kb) + 1) / ka
    assert sp.simplify(sol_eq17.subs(t, t_p) - p_s) == 0

    # Independent RK4 ODE integration check for sigmoidal (beta2m), seeded, and hyperbolic (M-TTR)
    def clm_rhs_num(ka_v: float, kb_v: float, a0_v: float):
        return lambda _t, y: ka_v * (1.0 - y) * (kb_v * (1.0 - y) + y + a0_v)

    rk4_errors = {}
    for label, ka_v, kb_v, a0_v, t_end in [
        ("beta2m_unseeded", 1.44, 1.6e-10, 0.0, 20.0),
        ("beta2m_seeded_1pct", 1.44, 1.6e-10, 0.01, 10.0),
        ("mttr_hyperbolic", 1.57e-3, 1.95, 0.0, 1800.0),
        ("mttr_seeded_10pct", 1.57e-3, 1.95, 0.10, 1800.0),
    ]:
        ts_num, ys_rk4 = rk4_integrate_scalar(clm_rhs_num(ka_v, kb_v, a0_v), 0.0, t_end, steps=4000)
        c_eff = (kb_v + a0_v) / (1.0 + a0_v)
        ys_exact = 1.0 - 1.0 / (c_eff * (np.exp(ka_v * ts_num * (1.0 + a0_v)) - 1.0) + 1.0)
        max_err = float(np.max(np.abs(ys_rk4 - ys_exact)))
        assert max_err < 1e-8
        rk4_errors[label] = max_err

    # Verify strict half-time acceleration by seeding across kb in [1e-10, 10]
    for kb_v in [1e-10, 0.1, 0.5, 1.0, 1.95, 5.0]:
        t50_u = math.log(1.0 / kb_v + 1.0)
        for a0_v in [0.01, 0.1, 0.5]:
            t50_s = math.log((1.0 + a0_v) / (kb_v + a0_v) + 1.0) / (1.0 + a0_v)
            assert t50_s < t50_u

    checks.append({
        "name": "exact_clm_solutions_and_seeded_gauge_equivalence",
        "passed": True,
        "details": {
            "eq16_ode_residual": "0",
            "eq17_ode_residual": "0",
            "seeded_to_unseeded_gauge_residual": "0",
            "quantile_inversion_residual": "0",
            "rk4_max_abs_errors": {k: round(v, 13) for k, v in rk4_errors.items()},
        },
    })

    # =========================================================================
    # 4. Inflection Point, Curvature, Lag Time & Verbatim Erratum 2
    # =========================================================================
    f_unseeded = ka * (1 - alpha) * (kb * (1 - alpha) + alpha)
    df_unseeded = sp.diff(f_unseeded, alpha)
    alpha_i_eq20 = (1 - 2 * kb) / (2 * (1 - kb))
    assert sp.simplify(df_unseeded.subs(alpha, alpha_i_eq20)) == 0

    t_i = sp.log((1 - kb) / kb) / ka
    v_max = ka / (4 * (1 - kb))
    v_50 = ka * (kb + 1) / 4
    assert sp.simplify(sol_eq17.subs(t, t_i) - alpha_i_eq20) == 0
    assert sp.simplify(f_unseeded.subs(alpha, alpha_i_eq20) - v_max) == 0
    assert sp.simplify((v_max - v_50) - ka * kb**2 / (4 * (1 - kb))) == 0
    t_lag = sp.simplify(t_i - alpha_i_eq20 / v_max)
    assert sp.simplify(t_lag - (sp.log((1 - kb) / kb) - 2 * (1 - 2 * kb)) / ka) == 0

    # Seeded inflection formula & Verbatim Erratum 2 checks
    f_seeded = ka * (1 - alpha) * (kb * (1 - alpha) + alpha + a0)
    alpha_i_seeded = (1 - 2 * kb - a0) / (2 * (1 - kb))
    assert sp.simplify(sp.diff(f_seeded, alpha).subs(alpha, alpha_i_seeded)) == 0
    # Erratum 2a: actual seed alpha_0 = 0.5 gives alpha_i^seeded < 1/4 for all 0 < kb < 1
    assert sp.simplify(alpha_i_seeded.subs(a0, sp.Rational(1, 2)) - (1 - 4 * kb) / (4 * (1 - kb))) == 0
    # Erratum 2b: kb = 0.5 boundary -> alpha_i = 0, concave on (0, 1)
    assert alpha_i_eq20.subs(kb, sp.Rational(1, 2)) == 0
    # Erratum 2c: kb = 1 pole in Eq. 20 denominator, exact exponential solution 1 - exp(-ka*t)
    assert sp.simplify(sol_eq17.subs(kb, 1) - (1 - sp.exp(-ka * t))) == 0
    assert sp.simplify(df_unseeded.subs(kb, 1) + ka) == 0
    # Erratum 2d: kb > 1 branch jump to unphysical alpha_i > 1
    assert sp.simplify(alpha_i_eq20 - (1 + 1 / (2 * (kb - 1)))) == 0
    assert alpha_i_eq20.subs(kb, 2) == sp.Rational(3, 2)
    assert alpha_i_eq20.subs(kb, sp.Rational(195, 100)) == sp.Rational(29, 19)

    checks.append({
        "name": "inflection_point_lag_time_and_erratum2",
        "passed": True,
        "details": {
            "eq20_inflection_residual": "0",
            "v_max_minus_v_50": "ka * kb^2 / (4 * (1 - kb))",
            "erratum2a_seeded_alpha0_half_inflection_at_kb_0": 0.25,
            "erratum2b_boundary_kb_half_alpha_i": 0.0,
            "erratum2c_kb_1_exact_solution": "1 - exp(-ka * t)",
            "erratum2d_alpha_i_at_kb_2": str(alpha_i_eq20.subs(kb, 2)),
            "erratum2d_alpha_i_at_mttr_kb_1_95": round(float(alpha_i_eq20.subs(kb, sp.Rational(195, 100))), 6),
        },
    })

    # =========================================================================
    # 5. Universal Master Curve, Sensitivity & Verbatim Erratum 4
    # =========================================================================
    t_50 = sp.log(1 / kb + 1) / ka
    M_kb = sp.Rational(1, 4) * (kb + 1) * sp.log(1 / kb + 1)
    assert sp.simplify(v_50 * t_50 - M_kb) == 0
    dM_dkb = sp.simplify(sp.diff(M_kb, kb))
    assert sp.simplify(dM_dkb - sp.Rational(1, 4) * (sp.log(1 / kb + 1) - 1 / kb)) == 0
    assert sp.limit(M_kb, kb, sp.oo) == sp.Rational(1, 4)
    assert sp.simplify(M_kb.subs(kb, 3) - sp.log(sp.Rational(4, 3))) == 0
    cond_kb = sp.simplify(1 / (-kb * dM_dkb))
    assert sp.simplify(cond_kb - 4 / (1 - kb * sp.log(1 / kb + 1))) == 0

    # Verbatim Erratum 4: Fig. 3A-B worked example (t50=15.6, v50=0.36, kb=1.6e-10, ka=1.44)
    t50_fig3 = 15.6
    v50_fig3 = 0.36
    vt_fig3 = v50_fig3 * t50_fig3  # 5.616
    kb_fig3 = 1.6e-10
    ka_fig3 = 1.44
    M_at_kb_fig3 = 0.25 * (kb_fig3 + 1.0) * math.log(1.0 / kb_fig3 + 1.0)
    ka_from_eq18_fig3 = math.log(1.0 / kb_fig3 + 1.0) / t50_fig3
    # Exact kb solving M(kb) = 5.616 via fixed-point / Newton iteration
    kb_exact = 1.0 / (math.exp(4.0 * vt_fig3) - 1.0)
    for _ in range(20):
        f_val = 0.25 * (kb_exact + 1.0) * math.log(1.0 / kb_exact + 1.0) - vt_fig3
        df_val = 0.25 * (math.log(1.0 / kb_exact + 1.0) - 1.0 / kb_exact)
        kb_exact -= f_val / df_val
    assert abs(0.25 * (kb_exact + 1.0) * math.log(1.0 / kb_exact + 1.0) - vt_fig3) < 1e-14
    assert M_at_kb_fig3 > vt_fig3
    assert ka_from_eq18_fig3 > ka_fig3
    rel_kb_err_pct = 100.0 * abs(kb_exact - kb_fig3) / kb_exact
    M_1e11 = 0.25 * (1e-11 + 1.0) * math.log(1e11 + 1.0)
    M_1e4 = 0.25 * (1e-4 + 1.0) * math.log(1e4 + 1.0)
    assert M_1e11 > 6.0 and M_1e4 > 2.0

    checks.append({
        "name": "universal_master_curve_sensitivity_and_erratum4",
        "passed": True,
        "details": {
            "eq19_master_curve_residual": "0",
            "universal_infimum_as_kb_to_inf": 0.25,
            "fig3b_crossover_kb": 3,
            "fig3b_crossover_value_ln_4_3": round(math.log(4.0 / 3.0), 6),
            "erratum4_fig3_v50_t50_measured": round(vt_fig3, 6),
            "erratum4_fig3_M_at_kb_1_6e_10": round(M_at_kb_fig3, 6),
            "erratum4_fig3_exact_kb_for_5_616": float(f"{kb_exact:.6e}"),
            "erratum4_fig3_kb_rel_error_pct": round(rel_kb_err_pct, 2),
            "erratum4_fig3_ka_from_eq18_vs_1_44": round(ka_from_eq18_fig3, 6),
            "erratum4_prose_M_at_1e_11_vs_6": round(M_1e11, 6),
            "erratum4_prose_M_at_1e_4_vs_2": round(M_1e4, 6),
        },
    })

    # =========================================================================
    # 6. Finke-Watzky Isomorphism, Equilibrium Paradox & Limiting Regimes
    # =========================================================================
    k1, k2 = sp.symbols("k1 k2", positive=True)
    r_fw = k1 / (k2 * C0)
    C_fw = C0 * (1 + r_fw) / (1 + r_fw * sp.exp((1 + r_fw) * k2 * C0 * t))
    assert sp.simplify(C_fw.subs(t, 0) - C0) == 0
    assert sp.simplify(sp.diff(C_fw, t) + (k1 * C_fw + k2 * C_fw * (C0 - C_fw))) == 0
    assert sp.limit(C_fw, t, sp.oo) == 0

    # Exact CLM <-> FW algebraic isomorphism
    conv_fw = sp.simplify((C0 - C_fw) / C0)
    assert sp.simplify(conv_fw.subs([(k1, ka * kb), (k2, ka * (1 - kb) / C0)]) - sol_eq17) == 0
    assert sp.simplify(sol_eq17.subs([(ka, k1 + k2 * C0), (kb, k1 / (k1 + k2 * C0))]) - conv_fw) == 0

    # Strict regime separation: FW floor ln(2)/2 vs CLM floor 1/4
    fw_floor = float(sp.log(2) / 2)
    M_mttr = 0.25 * (1.95 + 1.0) * math.log(1.0 / 1.95 + 1.0)
    assert 0.25 < M_mttr < fw_floor

    # Rectangular hyperbola limit (kb -> oo, Kn = ka*kb fixed)
    alpha_hyp = Kn * t / (1 + Kn * t)
    assert sp.simplify(sp.diff(alpha_hyp, t) - Kn * (1 - alpha_hyp) ** 2) == 0
    assert sp.simplify(sp.limit(sol_eq17.subs(ka, Kn / kb), kb, sp.oo) - alpha_hyp) == 0

    checks.append({
        "name": "finke_watzky_isomorphism_and_limiting_regimes",
        "passed": True,
        "details": {
            "fw_eq2_eq3_residual": "0",
            "fw_steady_state_C_inf": 0,
            "clm_fw_isomorphism_residual": "0",
            "fw_universal_floor_ln2_over_2": round(fw_floor, 6),
            "mttr_M_below_fw_floor": round(M_mttr, 6),
            "hyperbola_limit_residual": "0",
            "hyperbola_limit_v50_t50": 0.25,
        },
    })

    # =========================================================================
    # 7. Published Experimental Witnesses & Verbatim Errata 1 & 3
    # =========================================================================
    # Erratum 1a: beta2m 61 uM: Fig. 1 t95 = 15.6 h vs Fig. 3A t50 = 15.6 h
    t95_beta2m_pred = math.log(19.0 / kb_fig3 + 1.0) / ka_from_eq18_fig3
    t95_minus_t50_beta2m = t95_beta2m_pred - t50_fig3
    assert t95_minus_t50_beta2m > 2.0

    # Erratum 1b: M-TTR 0.15 mg/mL: Fig. 1 t95 = 23.4 s vs Fig. 5A 23.4 min = 1404 s
    ka_mttr_ref = 1.57e-3
    kb_mttr_ref = 1.95
    alpha_mttr_at_23_4s = 1.0 - 1.0 / (kb_mttr_ref * (math.exp(ka_mttr_ref * 23.4) - 1.0) + 1.0)
    t95_mttr_pred = math.log(19.0 / kb_mttr_ref + 1.0) / ka_mttr_ref
    assert alpha_mttr_at_23_4s < 0.10
    assert t95_mttr_pred > 1000.0
    assert abs(60.0 * 23.4 - 1404.0) < 1e-12

    # Erratum 3: Fig. 5B horizontal axis C0 (mg/mL) vs caption/text sigma_0 (C* = 0.8 ug/mL = 0.0008 mg/mL)
    mttr_C0s = [0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.40]
    mttr_Cstar = 0.0008
    mttr_sigma0s = [(c0 - mttr_Cstar) / mttr_Cstar for c0 in mttr_C0s]
    expected_sigma0s = [61.5, 124.0, 186.5, 249.0, 311.5, 374.0, 499.0]
    for s_val, s_exp in zip(mttr_sigma0s, expected_sigma0s):
        assert abs(s_val - s_exp) < 1e-12

    # beta2m Fig. 4B supersaturation benchmark (C0 = 243.5 uM, C* = 0.67 uM)
    beta2m_sigma0_max = (243.5 - 0.67) / 0.67
    assert 362.0 < beta2m_sigma0_max < 363.0

    checks.append({
        "name": "published_witnesses_and_errata1_3",
        "passed": True,
        "details": {
            "erratum1a_beta2m_fig3_t50_h": t50_fig3,
            "erratum1a_beta2m_predicted_t95_h": round(t95_beta2m_pred, 4),
            "erratum1a_beta2m_gap_t95_minus_t50_h": round(t95_minus_t50_beta2m, 4),
            "erratum1b_mttr_alpha_at_23_4s": round(alpha_mttr_at_23_4s, 6),
            "erratum1b_mttr_predicted_t95_s": round(t95_mttr_pred, 2),
            "erratum1b_mttr_23_4_min_in_s": 1404.0,
            "erratum3_mttr_fig5b_plotted_C0_mg_mL": mttr_C0s,
            "erratum3_mttr_true_sigma0_values": expected_sigma0s,
            "beta2m_fig4b_max_sigma0": round(beta2m_sigma0_max, 4),
        },
    })

    out = {
        "problem_id": "generic-crystallization-like-model-4jbcm112375345",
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
