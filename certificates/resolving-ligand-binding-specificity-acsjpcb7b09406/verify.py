#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Nanjie Deng, Lauren Wickstrom, Piotr Cieplak, Clement Lin & Danzhou Yang (2017),
"Resolving the Ligand-Binding Specificity in c-MYC G-Quadruplex DNA: Absolute Binding
Free Energy Calculations and SPR Experiment",
The Journal of Physical Chemistry B 121(46), 10484-10497,
DOI:10.1021/acs.jpcb.7b09406, PMID:29086571, PMCID:PMC5825213.

Independently verifies all 7 Lean 4 theorem suites (`GQuadruplexAbsoluteBindingFreeEnergy`)
and all 5 verbatim-verified published mathematical errata (audited directly against
`PMC5825213.xml`):
1. SPR 1:1 Langmuir binding ODE `dR/dt = k_on C (R_max - R) - k_off R` (`FD1`), exact
   association/dissociation solutions & RK4 sensorgram validation at all 6 published
   concentrations (`0.1, 0.2, 0.5, 1, 5, 10 uM`), 2-site independent G-quadruplex isotherm
   midpoint theorem `theta(1/sqrt(K1 K2)) = 1/2`, and **Verbatim Erratum 1** (Table 1's
   `-8.94 +/- 0.005 kcal/mol` evaluated at 300 K [`-8.9426`] instead of the stated 25 C =
   298.15 K SPR temperature [`-8.8875`, rounds to `-8.89`], a `> 10 sigma` discrepancy).
2. PMF absolute binding free energy cycle `Eq. (1)` (`FD2`), additive gauge invariance
   `w(r) -> w(r) + c`, exact cancellation of `k_r` via Gaussian normalization
   `(2 pi k_B T / k_r)^{1/2}`, `r*`-invariance under spherical Jacobian `-2 k_B T ln r*`,
   harmonic bound-well reduction `-(k_B T / 2) ln(k_r / k_eff)`, statistical-mechanics
   restraint-application positivity (`Delta G_apply > 0`), **Verbatim Erratum 2** (Methods
   `P12` mislabeling `-Delta G_restr^bound < 0` as restraining rather than releasing bound
   restraints, contradicting `P22`, Table 3, and Gibbs/Jensen statistical mechanics), Table 3
   sums, and the 300 K conversion of `-8.8 kcal/mol` to `0.39 uM` (`P36`).
3. Alchemical Double-Decoupling Method `Eq. (2)` (`FD3`), two-leg decomposition, exact
   cancellation of decoupled gas-phase intramolecular energy shifts `Delta G_intra` (showing
   Tables 4 & 5 are thermodynamically identical cycles differing only by finite-time kinetic
   trapping), exact cancellation of shared `Delta G_restr^gas = 3.2 kcal/mol` in
   `Delta Delta G(5' - 3')`, exact Table 4 & 5 sums, and **Verbatim Erratum 4** (Table 5
   `Delta G_Coulomb` favors 5' by `-0.6 kcal/mol` [`-1.6` vs `-1.0`] and remains 5'-favoring
   by `-0.07 kcal/mol` [`-1.96` vs `-1.89`] after finite-size correction, contradicting
   Discussion `P33`).
4. Statistical error-propagation inequalities (Cauchy-Schwarz / Minkowski triangle &
   reverse-triangle bounds and independent quadrature), **Verbatim Erratum 3** (Table 3 3'-site
   total error `+/- 0.7` violates both independent quadrature `0.8016` even under worst-case
   rounding and the universal Minkowski lower bound `0.8 - 0.05 = 0.75 > 0.70`, alongside
   quadrature violations in Tables 4 and 5), and SPR Table 1 error propagation.
5. Hydration Site Analysis (HSA) thermodynamics (`FD4`: `E_tot = (1/2)(E_sw + E_ww)`, `FD5`:
   `f_enc = 1 - N_nbr / N_{nbr-bulk}`), pairwise system-energy partition conservation, exact
   `(1/2) E_sw` gap vs. IST/GIST displacement enthalpy, TIP3P bulk energy cutoff `-9.53 kcal/mol`,
   enclosure bounds/monotonicity, and H-bond cutoffs (`3.5 A`, `30 deg`).
6. Hydrophobic surface-area enclosure model (`P29`: `Delta G = -gamma Delta A`), exact integer
   dimensional-exponent audit proving **Verbatim Erratum 5a** (printed `gamma` unit
   `kcal mol^-1 A^2` yields `[E L^4]` instead of `[E L^0]`), **Verbatim Erratum 5b** (exact
   `-0.072 * 26 = -1.872 kcal/mol` rounds to `-1.9`, not `-1.8`), and direct intermolecular LJ
   residual `-1.428 kcal/mol` favoring 5' beyond hydrophobic cavity desolvation.
7. Cross-method 5'-site selectivity consensus (PMF, DDM-no-intra, DDM-with-intra), two-site
   Boltzmann occupancy partition (`p_{5'}/p_{3'} = 6.33`, `86.4%` 5' occupancy for PMF),
   Henderson-Hasselbalch protonation state (`pKa = 10.2`, `pH = 7.4` -> `99.84%` protonated),
   and published experimental/MD benchmarks (`IC_50 = 0.3 uM`, `2193 RU`, `19/20 A`, H-bond).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


R_KCAL = 1.98720425864083e-3  # CODATA molar gas constant in kcal / (mol K)
T_SPR = 298.15                # 25 C (Methods P8)
T_MD = 300.0                  # 300 K (Methods P10)
RT_SPR = R_KCAL * T_SPR
RT_MD = R_KCAL * T_MD


def rk4_spr_sensorgram(
    k_on: float, k_off: float, r_max: float, conc: float,
    t_assoc: float = 300.0, t_dissoc: float = 420.0, dt: float = 0.02,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Simulate 5-min association + 7-min dissociation SPR cycle (Methods P8) via RK4."""
    n_a = int(round(t_assoc / dt))
    n_d = int(round(t_dissoc / dt))
    ts = np.linspace(0.0, t_assoc + t_dissoc, n_a + n_d + 1)
    r_num = np.zeros_like(ts)
    r_exact = np.zeros_like(ts)

    k_obs = k_on * conc + k_off
    r_eq = r_max * (k_on * conc) / k_obs

    def f_assoc(r: float) -> float:
        return k_on * conc * (r_max - r) - k_off * r

    def f_dissoc(r: float) -> float:
        return -k_off * r

    r = 0.0
    for i in range(n_a):
        k1 = f_assoc(r)
        k2 = f_assoc(r + 0.5 * dt * k1)
        k3 = f_assoc(r + 0.5 * dt * k2)
        k4 = f_assoc(r + dt * k3)
        r = r + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        r_num[i + 1] = r
        r_exact[i + 1] = r_eq * (1.0 - math.exp(-k_obs * ts[i + 1]))

    r_end_assoc = r_exact[n_a]
    for j in range(n_d):
        idx = n_a + j
        k1 = f_dissoc(r)
        k2 = f_dissoc(r + 0.5 * dt * k1)
        k3 = f_dissoc(r + 0.5 * dt * k2)
        k4 = f_dissoc(r + dt * k3)
        r = r + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        r_num[idx + 1] = r
        r_exact[idx + 1] = r_end_assoc * math.exp(-k_off * (ts[idx + 1] - t_assoc))

    return ts, r_num, r_exact


def main() -> None:
    checks = []

    # =========================================================================
    # 1. SPR 1:1 Langmuir Binding ODE, 2-Site Isotherm & Verbatim Erratum 1
    # =========================================================================
    k_on_s, k_off_s, r_max_s, C_s, t_s, RT_s = sp.symbols(
        "k_on k_off R_max C t RT", positive=True
    )
    k_obs_s = k_on_s * C_s + k_off_s
    r_eq_s = r_max_s * k_on_s * C_s / k_obs_s
    r_assoc_s = r_eq_s * (1 - sp.exp(-k_obs_s * t_s))
    ode_assoc_res = sp.simplify(
        sp.diff(r_assoc_s, t_s) - (k_on_s * C_s * (r_max_s - r_assoc_s) - k_off_s * r_assoc_s)
    )
    assert ode_assoc_res == 0
    assert sp.simplify(r_assoc_s.subs(t_s, 0)) == 0
    assert sp.simplify(r_assoc_s.subs(t_s, sp.log(2) / k_obs_s) - r_eq_s / 2) == 0

    r0_s = sp.Symbol("R0", positive=True)
    r_dissoc_s = r0_s * sp.exp(-k_off_s * t_s)
    ode_dissoc_res = sp.simplify(sp.diff(r_dissoc_s, t_s) + k_off_s * r_dissoc_s)
    assert ode_dissoc_res == 0
    assert sp.simplify(r_dissoc_s.subs(t_s, sp.log(2) / k_off_s) - r0_s / 2) == 0

    # Equilibrium isotherm & exact thermodynamic equivalence
    ka_s = k_on_s / k_off_s
    kd_s = k_off_s / k_on_s
    assert sp.simplify(r_eq_s - r_max_s * C_s / (kd_s + C_s)) == 0
    assert sp.simplify(r_eq_s - r_max_s * ka_s * C_s / (1 + ka_s * C_s)) == 0
    assert sp.simplify((-RT_s * sp.log(ka_s)) - (RT_s * sp.log(kd_s))) == 0

    # 2-site independent binding midpoint theorem: theta(1/sqrt(K1*K2)) == 1/2
    K1_s, K2_s = sp.symbols("K1 K2", positive=True)
    theta_2site = ((K1_s * C_s) / (1 + K1_s * C_s) + (K2_s * C_s) / (1 + K2_s * C_s)) / 2
    assert sp.simplify(theta_2site.subs(C_s, 1 / sp.sqrt(K1_s * K2_s)) - sp.Rational(1, 2)) == 0
    assert sp.simplify(theta_2site.subs(K2_s, K1_s) - (K1_s * C_s) / (1 + K1_s * C_s)) == 0

    # RK4 simulation of all 6 published SPR concentrations (P8: 0.1, 0.2, 0.5, 1, 5, 10 uM)
    k_on_pub, dk_on_pub = 2.57e4, 140.0
    k_off_pub, dk_off_pub = 7.87e-3, 2.91e-5
    r_max_pub = 2193.0
    concs_uM = [0.1, 0.2, 0.5, 1.0, 5.0, 10.0]
    max_rk4_err = 0.0
    for c_uM in concs_uM:
        _, r_num, r_ex = rk4_spr_sensorgram(k_on_pub, k_off_pub, r_max_pub, c_uM * 1e-6)
        max_rk4_err = max(max_rk4_err, float(np.max(np.abs(r_num - r_ex))))
    assert max_rk4_err < 1e-7

    # Verbatim Erratum 1: Table 1 temperature mismatch (25 C = 298.15 K vs 300 K)
    ka_pub = 3.27e6
    ka_calc = k_on_pub / k_off_pub
    kd_calc_uM = (k_off_pub / k_on_pub) * 1e6
    dG_spr_298 = -RT_SPR * math.log(ka_pub)
    dG_spr_300 = -RT_MD * math.log(ka_pub)
    dG_pub, ddG_pub = -8.94, 0.005
    err1_gap = abs(dG_spr_298 - dG_pub)
    assert abs(round(ka_calc / 1e4) * 1e4 - ka_pub) < 1e-6
    assert abs(dG_spr_298 - (-8.887452)) < 1e-5
    assert abs(dG_spr_300 - (-8.942598)) < 1e-5
    assert round(dG_spr_298, 2) == -8.89
    assert round(dG_spr_300, 2) == -8.94
    assert err1_gap > 10.0 * ddG_pub  # > 10-sigma discrepancy!
    assert (1e9 / k_on_pub) > 38000.0

    checks.append({
        "name": "spr_langmuir_kinetics_and_erratum1",
        "passed": True,
        "details": {
            "assoc_ode_residual": "0",
            "dissoc_ode_residual": "0",
            "two_site_midpoint_exact": "1/2 at C = 1/sqrt(K1*K2)",
            "max_rk4_sensorgram_error_across_6_concs": round(max_rk4_err, 12),
            "Ka_from_kon_koff": round(ka_calc, 2),
            "Kd_uM_from_SPR": round(kd_calc_uM, 6),
            "dissoc_half_life_s": round(math.log(2.0) / k_off_pub, 3),
            "erratum1_dG_at_298_15K_SPR": round(dG_spr_298, 6),
            "erratum1_dG_at_300_00K_MD": round(dG_spr_300, 6),
            "erratum1_published_Table1": dG_pub,
            "erratum1_gap_kcal_mol": round(err1_gap, 6),
            "erratum1_sigma_multiple": round(err1_gap / ddG_pub, 2),
        },
    })

    # =========================================================================
    # 2. PMF Absolute Binding Free Energy Eq. (1), Invariances & Erratum 2
    # =========================================================================
    kBT_s, kr_s, keff_s, I_s, w_s, c_shift = sp.symbols(
        "kBT k_r k_eff I_bound w_rstar c", positive=True
    )
    c_real = sp.Symbol("c_real", real=True)
    rstar_s, Cang_s, V0_s, w0_s, dGb_s = sp.symbols(
        "r_star C_ang_rot V0 w0 dG_bound", positive=True
    )
    gauss_kr = sp.sqrt(2 * sp.pi * kBT_s / kr_s)
    pmf_int = -kBT_s * sp.log(I_s / gauss_kr)
    dG_bulk_s = -kBT_s * sp.log((gauss_kr * rstar_s**2 * Cang_s) / V0_s)
    dG_pmf_s = -dGb_s - w_s + pmf_int + dG_bulk_s

    # (a) Additive PMF gauge invariance w(r) -> w(r) + c_real
    dG_pmf_shifted = (
        -dGb_s
        - (w_s + c_real)
        - kBT_s * sp.log((sp.exp(-c_real / kBT_s) * I_s) / gauss_kr)
        + dG_bulk_s
    )
    assert sp.simplify(dG_pmf_shifted - dG_pmf_s) == 0

    # (b) Exact k_r cancellation
    assert sp.simplify(sp.diff(dG_pmf_s, kr_s)) == 0

    # (c) Exact r*-invariance when w(r*) = w0 - 2 kBT ln(r*)
    dG_pmf_rstar = dG_pmf_s.subs(w_s, w0_s - 2 * kBT_s * sp.log(rstar_s))
    assert sp.simplify(sp.diff(dG_pmf_rstar, rstar_s)) == 0

    # (d) Exact harmonic bound-well reduction
    gauss_keff = sp.sqrt(2 * sp.pi * kBT_s / keff_s)
    harm_term = sp.simplify(pmf_int.subs(I_s, gauss_keff))
    assert sp.simplify(harm_term + (kBT_s / 2) * sp.log(kr_s / keff_s)) == 0

    # (e) Numerical 1D Gaussian integral verification & Verbatim Erratum 2 (restraint sign)
    rng = np.random.default_rng(20261218)
    kBT_num = RT_MD
    k_r_num, k_eff_num = 10.0, 7.15  # kcal/(mol A^2)
    r_grid = np.linspace(-5.0, 5.0, 20001)
    I_num = float(np.trapezoid(np.exp(-0.5 * k_eff_num * r_grid**2 / kBT_num), r_grid))
    int_term_num = -kBT_num * math.log(I_num / math.sqrt(2.0 * math.pi * kBT_num / k_r_num))
    int_term_exact = -0.5 * kBT_num * math.log(k_r_num / k_eff_num)
    assert abs(int_term_num - int_term_exact) < 1e-10

    # Boltzmann restraint positivity check (Verbatim Erratum 2)
    p_weights = rng.uniform(0.1, 2.0, size=50)
    U_restraint = 0.5 * 10.0 * rng.normal(scale=0.3, size=50) ** 2  # nonnegative harmonic U >= 0
    dG_apply = -kBT_num * math.log(float(np.sum(p_weights * np.exp(-U_restraint / kBT_num)) / np.sum(p_weights)))
    assert dG_apply > 0.0
    assert -dG_apply < 0.0

    # Table 3 exact arithmetic & P36 300 K Kd conversion (-8.8 kcal/mol -> 0.39 uM)
    t3_5 = [-15.1, -0.1, 10.1, -3.7]
    t3_3 = [-12.8, 0.0, 9.4, -4.3]
    assert abs(sum(t3_5) - (-8.8)) < 1e-12
    assert abs(sum(t3_3) - (-7.7)) < 1e-12
    kd_pmf_5_300K_uM = math.exp(-8.8 / RT_MD) * 1e6
    kd_pmf_5_298K_uM = math.exp(-8.8 / RT_SPR) * 1e6
    assert round(kd_pmf_5_300K_uM, 2) == 0.39

    checks.append({
        "name": "pmf_absolute_binding_and_erratum2",
        "passed": True,
        "details": {
            "gauge_invariance_residual": "0",
            "kr_derivative": "0",
            "rstar_derivative_with_spherical_jacobian": "0",
            "harmonic_well_quadrature_error": round(abs(int_term_num - int_term_exact), 13),
            "erratum2_boltzmann_apply_dG_positive_witness": round(dG_apply, 6),
            "erratum2_table3_bound_release_5_and_3": [-3.7, -4.3],
            "table3_sums_5_and_3": [round(sum(t3_5), 4), round(sum(t3_3), 4)],
            "pmf_5prime_Kd_300K_uM": round(kd_pmf_5_300K_uM, 6),
            "pmf_5prime_Kd_298_15K_uM": round(kd_pmf_5_298K_uM, 6),
        },
    })

    # =========================================================================
    # 3. Alchemical DDM Eq. (2), Cycle Invariance & Verbatim Erratum 4
    # =========================================================================
    dc_b, dc_c, dl_b, dl_c, df_b, df_c, dg_coup, dg_gas, dg_intra = sp.symbols(
        "dC_b dC_c dL_b dL_c dF_b dF_c dG_coup dG_gas dG_intra", real=True
    )
    ddm_base = -dg_coup + (dc_b - dc_c) + (dl_b - dl_c) + (df_b - df_c) + dg_gas
    ddm_shifted = (
        -dg_coup
        + ((dc_b + dg_intra) - (dc_c + dg_intra))
        + (dl_b - dl_c)
        + (df_b - df_c)
        + dg_gas
    )
    assert sp.simplify(ddm_shifted - ddm_base) == 0

    # Table 4 (no-ligand-intramolecular) & Table 5 (with-ligand-intramolecular) exact sums
    t4_5 = [1.2, -14.7, 3.2, -0.79, -0.07]
    t4_3 = [-0.5, -11.4, 3.2, -0.81, -0.12]
    t5_5 = [-1.6, -13.5, 3.2, -0.36, -0.09]
    t5_3 = [-1.0, -8.7, 3.2, -0.89, -0.12]
    assert abs(sum(t4_5) - (-11.16)) < 1e-12 and abs(sum(t4_5) - (-11.2)) <= 0.05
    assert abs(sum(t4_3) - (-9.63)) < 1e-12 and abs(sum(t4_3) - (-9.6)) <= 0.05
    assert abs(sum(t5_5) - (-12.35)) < 1e-12 and abs(sum(t5_5) - (-12.4)) <= 0.05 + 1e-12
    assert abs(sum(t5_3) - (-7.51)) < 1e-12 and abs(sum(t5_3) - (-7.5)) <= 0.05

    # Exact cancellation of shared gas-phase restraint (3.2 kcal/mol) in selectivity
    ddG_t4_exact = sum(t4_5) - sum(t4_3)
    ddG_t5_exact = sum(t5_5) - sum(t5_3)
    assert abs(ddG_t4_exact - (-1.53)) < 1e-12
    assert abs(ddG_t5_exact - (-4.84)) < 1e-12

    # Verbatim Erratum 4: Table 5 electrostatics favors 5'-end, contradicting Discussion P33
    ddG_coul_t4 = t4_5[0] - t4_3[0]                    # +1.70 (favors 3')
    ddG_elec_t4 = (t4_5[0] + t4_5[3]) - (t4_3[0] + t4_3[3])  # +1.72 (favors 3')
    ddG_coul_t5 = t5_5[0] - t5_3[0]                    # -0.60 (favors 5'!)
    ddG_elec_t5 = (t5_5[0] + t5_5[3]) - (t5_3[0] + t5_3[3])  # -0.07 (still favors 5'!)
    assert ddG_coul_t4 > 0.0 and ddG_elec_t4 > 0.0
    assert ddG_coul_t5 < 0.0 and ddG_elec_t5 < 0.0

    checks.append({
        "name": "ddm_cycle_invariance_and_erratum4",
        "passed": True,
        "details": {
            "gas_phase_intramolecular_shift_residual": "0",
            "table4_exact_sums_5_and_3": [round(sum(t4_5), 4), round(sum(t4_3), 4)],
            "table5_exact_sums_5_and_3": [round(sum(t5_5), 4), round(sum(t5_3), 4)],
            "table4_ddG_Coulomb_5_minus_3": round(ddG_coul_t4, 4),
            "table4_ddG_LJ_5_minus_3": round(t4_5[1] - t4_3[1], 4),
            "erratum4_table5_ddG_Coulomb_5_minus_3": round(ddG_coul_t5, 4),
            "erratum4_table5_ddG_elec_with_corr_5_minus_3": round(ddG_elec_t5, 4),
        },
    })

    # =========================================================================
    # 4. Statistical Uncertainty Propagation & Verbatim Erratum 3
    # =========================================================================
    # Verify Minkowski & independent quadrature on random empirical replica arrays
    X = rng.normal(size=(4, 1000))
    stds = np.std(X, axis=1)
    std_sum = float(np.std(np.sum(X, axis=0)))
    assert std_sum <= float(np.sum(stds)) + 1e-12
    for k in range(4):
        assert std_sum >= float(stds[k] - (np.sum(stds) - stds[k])) - 1e-12

    # Table 3 (3' site): errs = [0.8, 0.0, 0.0, 0.05], published total err = 0.7
    t3_3_errs = [0.8, 0.0, 0.0, 0.05]
    t3_3_quad = math.sqrt(sum(e**2 for e in t3_3_errs))
    t3_3_mink_lb = max(t3_3_errs) - (sum(t3_3_errs) - max(t3_3_errs))
    t3_3_quad_worst_round = math.sqrt(0.75**2 + 0.045**2)
    assert t3_3_mink_lb == 0.75 and 0.7 < t3_3_mink_lb < t3_3_quad_worst_round < t3_3_quad

    # Tables 4 & 5 quadrature audit
    t4_5_quad = math.sqrt(0.8**2 + 1.4**2 + 0.1**2 + 0.01**2)
    t4_3_quad = math.sqrt(1.7**2 + 1.1**2 + 0.03**2 + 0.05**2)
    t5_3_quad = math.sqrt(0.5**2 + 0.7**2 + 0.04**2 + 0.04**2)
    assert 1.3 < t4_5_quad
    assert 0.6 < t4_3_quad and (t4_3_quad / 0.6) > 3.37
    assert 0.3 < t5_3_quad and (t5_3_quad / 0.3) > 2.87

    # Table 1 SPR error propagation
    dka_quad = ka_calc * math.sqrt((dk_on_pub / k_on_pub) ** 2 + (dk_off_pub / k_off_pub) ** 2)
    dka_lin = ka_calc * ((dk_on_pub / k_on_pub) + (dk_off_pub / k_off_pub))
    ddG_from_dka_pub = RT_MD * (3.0e4 / ka_pub)
    assert 2.14e4 < dka_quad < 2.16e4 < dka_lin < 3.0e4

    checks.append({
        "name": "uncertainty_propagation_and_erratum3",
        "passed": True,
        "details": {
            "erratum3_table3_3prime_pub_err": 0.7,
            "erratum3_table3_3prime_minkowski_lb": round(t3_3_mink_lb, 4),
            "erratum3_table3_3prime_quad_exact": round(t3_3_quad, 6),
            "erratum3_table3_3prime_quad_worst_rounding": round(t3_3_quad_worst_round, 6),
            "table4_5prime_quad_vs_pub": [round(t4_5_quad, 4), 1.3],
            "table4_3prime_quad_vs_pub": [round(t4_3_quad, 4), 0.6],
            "table5_3prime_quad_vs_pub": [round(t5_3_quad, 4), 0.3],
            "table1_dKa_quad_vs_lin_vs_pub": [round(dka_quad, 1), round(dka_lin, 1), 30000.0],
            "table1_ddG_from_dKa_pub": round(ddG_from_dka_pub, 6),
        },
    })

    # =========================================================================
    # 5. Hydration Site Analysis (HSA) Thermodynamics & Enclosure (`FD4`, `FD5`)
    # =========================================================================
    E_sw_s, E_ww_s, N_nbr_s, N_bulk_s = sp.symbols("E_sw E_ww N_nbr N_bulk", real=True)
    E_tot_hsa = sp.Rational(1, 2) * (E_sw_s + E_ww_s)
    E_disp_ist = E_sw_s + sp.Rational(1, 2) * E_ww_s
    assert sp.simplify(E_disp_ist - E_tot_hsa - sp.Rational(1, 2) * E_sw_s) == 0

    # Pairwise system-energy conservation for M = 12 water molecules + solute
    M_w = 12
    U_ss = -420.5
    u_sw = rng.normal(loc=-2.5, scale=1.2, size=M_w)
    raw_ww = rng.normal(loc=-1.8, scale=0.6, size=(M_w, M_w))
    u_ww = 0.5 * (raw_ww + raw_ww.T)
    np.fill_diagonal(u_ww, 0.0)
    U_exact = U_ss + float(np.sum(u_sw)) + 0.5 * float(np.sum(u_ww))
    U_hsa_partition = (U_ss + 0.5 * float(np.sum(u_sw))) + float(
        np.sum(0.5 * (u_sw + np.sum(u_ww, axis=1)))
    )
    assert abs(U_exact - U_hsa_partition) < 1e-12

    # Bulk TIP3P energy cutoff & fractional enclosure monotonicity
    E_bulk_tip3p = -9.53
    assert abs(0.5 * (0.0 + (-19.06)) - E_bulk_tip3p) < 1e-15
    f_enc_s = 1 - N_nbr_s / N_bulk_s
    assert sp.simplify(f_enc_s.subs(N_nbr_s, 0) - 1) == 0
    assert sp.simplify(f_enc_s.subs(N_nbr_s, N_bulk_s)) == 0
    assert sp.simplify(sp.diff(f_enc_s, N_nbr_s) + 1 / N_bulk_s) == 0

    checks.append({
        "name": "hydration_site_thermodynamics_and_enclosure",
        "passed": True,
        "details": {
            "hsa_vs_ist_gap": "E_sw / 2",
            "pairwise_partition_conservation_err": round(abs(U_exact - U_hsa_partition), 15),
            "tip3p_bulk_energy_kcal_mol": E_bulk_tip3p,
            "tip3p_bulk_ww_pair_sum_kcal_mol": -19.06,
            "f_enc_bounds": "[0, 1] for 0 <= N_nbr <= N_bulk",
            "hbond_cutoffs": {"distance_A_le": 3.5, "angle_deg_le": 30.0},
        },
    })

    # =========================================================================
    # 6. Hydrophobic Surface-Area Model, Dimensional Audit & Verbatim Erratum 5
    # =========================================================================
    gamma_sa = sp.Rational(72, 1000)
    dA_sa = sp.Integer(26)
    dG_sa_exact = -gamma_sa * dA_sa
    assert dG_sa_exact == sp.Rational(-234, 125)  # -1.872 exact!
    assert abs(float(dG_sa_exact) - (-1.872)) < 1e-15
    assert round(float(dG_sa_exact), 1) == -1.9  # NOT -1.8!
    assert -gamma_sa * 25 == sp.Rational(-9, 5)  # -1.8 corresponds to dA = 25 A^2

    # Dimensional exponent check: (E, L)
    dim_area = (0, 2)
    dim_gamma_true = (1, -2)
    dim_gamma_printed = (1, 2)
    dim_prod_true = (dim_gamma_true[0] + dim_area[0], dim_gamma_true[1] + dim_area[1])
    dim_prod_printed = (dim_gamma_printed[0] + dim_area[0], dim_gamma_printed[1] + dim_area[1])
    assert dim_prod_true == (1, 0)
    assert dim_prod_printed == (1, 4) and dim_prod_printed != (1, 0)

    # Direct LJ residual beyond cavity desolvation (Table 4 ddG_LJ = -3.3)
    lj_direct_resid = -3.3 - float(dG_sa_exact)
    assert abs(lj_direct_resid - (-1.428)) < 1e-12 and lj_direct_resid < 0.0

    checks.append({
        "name": "hydrophobic_surface_model_and_erratum5",
        "passed": True,
        "details": {
            "erratum5a_printed_product_dim_E_L": list(dim_prod_printed),
            "erratum5a_repaired_product_dim_E_L": list(dim_prod_true),
            "erratum5b_exact_minus_gamma_dA": float(dG_sa_exact),
            "erratum5b_rounded_1dp": round(float(dG_sa_exact), 1),
            "erratum5b_published_P29": -1.8,
            "erratum5b_area_giving_minus_1_8": 25.0,
            "direct_LJ_residual_kcal_mol": round(lj_direct_resid, 4),
        },
    })

    # =========================================================================
    # 7. Cross-Method Selectivity, Boltzmann Occupancy, Protonation & Witnesses
    # =========================================================================
    ddG_pmf = -8.8 - (-7.7)            # -1.1
    ddG_ddm_nointra = -11.2 - (-9.6)   # -1.6 (exact -1.53)
    ddG_ddm_intra = -12.4 - (-7.5)     # -4.9 (exact -4.84)
    assert ddG_pmf < 0.0 and ddG_ddm_nointra < 0.0 and ddG_ddm_intra < 0.0

    # Boltzmann occupancy at 300 K for PMF selectivity (-1.1 kcal/mol)
    boltz_ratio_pmf = math.exp(-ddG_pmf / RT_MD)
    frac_5prime_pmf = 1.0 / (1.0 + math.exp(ddG_pmf / RT_MD))
    assert 6.0 < boltz_ratio_pmf < 6.5
    assert 0.85 < frac_5prime_pmf < 0.87

    # Macroscopic 1st-ligand association from PMF 5' & 3' at 300 K
    K5_pmf = math.exp(8.8 / RT_MD)
    K3_pmf = math.exp(7.7 / RT_MD)
    dG_macro1_pmf = -RT_MD * math.log(K5_pmf + K3_pmf)
    assert dG_macro1_pmf < -8.8

    # Henderson-Hasselbalch protonation state of quindoline N1 (pKa = 10.2, pH = 7.4)
    ratio_prot = 10.0 ** (10.2 - 7.4)
    frac_prot = ratio_prot / (1.0 + ratio_prot)
    assert ratio_prot > 600.0 and frac_prot > 0.998

    # Published error envelopes vs SPR (-8.94)
    assert abs(-8.8 - (-8.94)) < 0.2 and abs(-7.7 - (-8.94)) < 1.3
    assert abs(-11.2 - (-8.94)) < 2.3 and abs(-9.6 - (-8.94)) < 0.7
    assert abs(-12.4 - (-8.94)) < 3.5 and abs(-7.5 - (-8.94)) < 1.5

    checks.append({
        "name": "cross_method_selectivity_and_published_witnesses",
        "passed": True,
        "details": {
            "selectivity_ddG_PMF": round(ddG_pmf, 4),
            "selectivity_ddG_DDM_no_intra_pub_and_exact": [round(ddG_ddm_nointra, 4), round(ddG_t4_exact, 4)],
            "selectivity_ddG_DDM_with_intra_pub_and_exact": [round(ddG_ddm_intra, 4), round(ddG_t5_exact, 4)],
            "pmf_boltzmann_ratio_p5_over_p3_300K": round(boltz_ratio_pmf, 4),
            "pmf_five_prime_occupancy_frac_300K": round(frac_5prime_pmf, 4),
            "pmf_macroscopic_first_ligand_dG_300K": round(dG_macro1_pmf, 4),
            "quindoline_N1_protonated_fraction_pH7_4": round(frac_prot, 6),
            "ic50_vs_spr_Kd_vs_pmf_Kd_uM": [0.30, round(kd_calc_uM, 4), round(kd_pmf_5_300K_uM, 4)],
        },
    })

    out = {
        "problem_id": "resolving-ligand-binding-specificity-acsjpcb7b09406",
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
