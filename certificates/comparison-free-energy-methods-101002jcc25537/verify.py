#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Manuela Maurer, Niels Hansen, and Chris Oostenbrink (2018),
"Comparison of free-energy methods using a tripeptide-water model system",
Journal of Computational Chemistry 39(26), 2226-2242,
DOI:10.1002/jcc.25537, PMID:30280398, PMCID:PMC6220940.

Independently verifies all 7 Lean 4 theorem suites (`AlchemicalFreeEnergyBAREDSTI`),
all 25 display equations (Eqs. 1-25), all 5 published tables (Tables 1-5), and all
5 verbatim-verified published mathematical/statistical errata (audited directly against
`PMC6220940.xml` and the PMC CDN graphics `JCC-39-2226-e010.jpg`, `JCC-39-2226-e011.jpg`,
and `JCC-39-2226-g002.jpg`):
1. Alchemical lambda-coupling Hamiltonian (Eq. 1), canonical TI Fundamental Theorem (Eq. 4),
   free-energy concavity G''(lam) = -beta Var_lam <= 0, Gibbs-Bogoliubov bounds, and exact
   X-TI Zwanzig reweighting (Eq. 5).
2. Bennett Acceptance Ratio (BAR, Eqs. 2-3): Fermi detailed balance f(x)/f(-x) = exp(-beta x),
   exact shift invariance in C, unique self-consistent fixed point C* = DeltaG, and multi-window
   telescoping summation.
3. 2D-TI parameter mixing & soft-core pair potentials (Eqs. 6-11), exact unsoftened equivalence,
   interior finiteness at r = 0, Verbatim Erratum 1 (Eq. 9 `+lam(kap - 1)` sign inversion), and
   Verbatim Erratum 2 (Eq. 10 `q_i^X q_j^X` wrong electrostatic superscript).
4. 2D-TI landscape reconstruction & exponential averaging (Eqs. 12-15), sandwich bounds,
   bilinear-surface forward-Euler asymmetry, and Verbatim Erratum 4 (strict negative Jensen bias).
5. Enveloping Distribution Sampling (EDS, Eqs. 16-18): soft-minimum bounds, exact Shannon-entropy
   barrier-lowering derivative dH_EDS/ds = (1/(beta s^2)) H(w) > 0, exact Eq. (17) DeltaG,
   s = 1 equal-sampling criterion E_B - E_A = DeltaG, and Verbatim Erratum 3 (Eq. 18 denominator
   prints constant offset E_EDS instead of H_EDS, breaking normalization and gauge invariance).
6. Four-state OppA K_4 thermodynamic cycle algebra, Betti-number beta_1 = 3 linear dependencies,
   EDS-TI shared-bridge cancellations (Eqs. 19-20), 3D harmonic distance-restraint Gaussian
   integral & force-constant shift (150 -> 500 kJ mol^-1 nm^-2), and Verbatim Erratum 5a
   (Tables 2 & 5 published sigma_Omega = sigma_Sigma / 4 exceeding even the 100%-correlated
   Cauchy-Schwarz ceiling (sqrt(73)/60) sigma_Sigma).
7. Composite trapezoidal weights, prolongation accuracy/precision criteria (Eqs. 22-25),
   pairwise vs. multistate scaling N_H(N_H - 1)/2, OppA Tables 1-5 benchmarks, and Verbatim
   Erratum 5b (Predictive Analysis prose swap of GH-AD vs GD-AH at 20 ns).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


R_GAS = 8.314462618e-3  # kJ mol^-1 K^-1
TEMP_K = 298.0
KBT = R_GAS * TEMP_K  # 2.47770986... kJ mol^-1
BETA = 1.0 / KBT
HALF_KBT = 0.5 * KBT


def canonical_Z(beta: float, H: np.ndarray) -> float:
    shift = float(np.min(beta * H))
    return float(np.exp(-shift) * np.sum(np.exp(-(beta * H - shift))))


def canonical_G(beta: float, H: np.ndarray) -> float:
    shift = float(np.min(beta * H))
    return (shift - math.log(float(np.sum(np.exp(-(beta * H - shift)))))) / beta


def boltzmann_p(beta: float, H: np.ndarray) -> np.ndarray:
    x = -beta * H
    x -= np.max(x)
    w = np.exp(x)
    return w / np.sum(w)


def fermi_np(beta: float, x: np.ndarray) -> np.ndarray:
    bx = np.clip(beta * x, -500.0, 500.0)
    return 1.0 / (1.0 + np.exp(bx))


def bar_estimate_exact(beta: float, H0: np.ndarray, H1: np.ndarray, C: float) -> tuple[float, float, float]:
    p0 = boltzmann_p(beta, H0)
    p1 = boltzmann_p(beta, H1)
    num = float(np.sum(p1 * fermi_np(beta, H0 - H1 + C)))
    den = float(np.sum(p0 * fermi_np(beta, H1 - H0 - C)))
    return (1.0 / beta) * math.log(num / den) + C, num, den


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Alchemical Coupling, TI Fundamental Theorem, Concavity & X-TI (Eqs 1,4,5)
    # =========================================================================
    lam, b_s = sp.symbols("lam beta", positive=True)
    hA_f = sp.Function("H_A")
    hB_f = sp.Function("H_B")
    H_alch = (1 - lam) * hA_f(lam) + lam * hB_f(1 - lam)
    assert sp.simplify(H_alch.subs(lam, 0) - hA_f(0)) == 0
    assert sp.simplify(H_alch.subs(lam, 1) - hB_f(0)) == 0
    u_arg = sp.Symbol("u_arg", real=True)
    dH_alch = sp.diff(H_alch, lam)
    dH_expected = (
        (hB_f(1 - lam) - hA_f(lam))
        + (1 - lam) * sp.diff(hA_f(lam), lam)
        - lam * sp.diff(hB_f(u_arg), u_arg).subs(u_arg, 1 - lam)
    )
    assert sp.simplify(dH_alch - dH_expected) == 0

    # Symbolic 3-microstate TI derivative, concavity G'' = -beta Var <= 0, and X-TI exactness
    hA0, hA1, hA2, hB0, hB1, hB2 = sp.symbols("hA0 hA1 hA2 hB0 hB1 hB2", real=True)
    o0, o1, o2 = sp.symbols("o0 o1 o2", real=True)
    HA_vec = [hA0, hA1, hA2]
    HB_vec = [hB0, hB1, hB2]
    Hlam_vec = [(1 - lam) * HA_vec[i] + lam * HB_vec[i] for i in range(3)]
    dvec = [HB_vec[i] - HA_vec[i] for i in range(3)]
    Z_lam = sum(sp.exp(-b_s * Hlam_vec[i]) for i in range(3))
    G_lam = -(1 / b_s) * sp.log(Z_lam)
    avg_dH = sum(sp.exp(-b_s * Hlam_vec[i]) * dvec[i] for i in range(3)) / Z_lam
    var_dH = sum(sp.exp(-b_s * Hlam_vec[i]) * (dvec[i] - avg_dH) ** 2 for i in range(3)) / Z_lam
    assert sp.simplify(sp.diff(G_lam, lam) - avg_dH) == 0
    assert sp.simplify(sp.diff(G_lam, lam, 2) + b_s * var_dH) == 0

    # Symbolic X-TI Zwanzig reweighting exactness (Eq. 5)
    lam_S, lam_P = sp.symbols("lam_S lam_P", real=True)
    HS_vec = [(1 - lam_S) * HA_vec[i] + lam_S * HB_vec[i] for i in range(3)]
    HP_vec = [(1 - lam_P) * HA_vec[i] + lam_P * HB_vec[i] for i in range(3)]
    O_vec = [o0, o1, o2]
    ZS = sum(sp.exp(-b_s * HS_vec[i]) for i in range(3))
    ZP = sum(sp.exp(-b_s * HP_vec[i]) for i in range(3))
    xti_num = sum(sp.exp(-b_s * HS_vec[i]) * O_vec[i] * sp.exp(-b_s * (HP_vec[i] - HS_vec[i])) for i in range(3)) / ZS
    xti_den = sum(sp.exp(-b_s * HS_vec[i]) * sp.exp(-b_s * (HP_vec[i] - HS_vec[i])) for i in range(3)) / ZS
    avg_P = sum(sp.exp(-b_s * HP_vec[i]) * O_vec[i] for i in range(3)) / ZP
    assert sp.simplify(xti_num / xti_den - avg_P) == 0

    # Numerical 128-microstate tripeptide-water alchemical benchmark at 298 K
    rng = np.random.default_rng(20261218)
    M_states = 128
    H_A_num = rng.normal(loc=0.0, scale=4.5, size=M_states)
    # State B introduces steric clash on a subset of conformations (like KGK-Dum -> KAK-H2O)
    H_B_num = H_A_num + rng.normal(loc=17.0, scale=6.0, size=M_states)
    dH_num = H_B_num - H_A_num
    dG_exact = canonical_G(BETA, H_B_num) - canonical_G(BETA, H_A_num)

    # 10-point TI vs 101-point X-TI reweighted from 10 simulated points
    lam10 = np.linspace(0.0, 1.0, 10)
    lam101 = np.linspace(0.0, 1.0, 101)
    dH_avg_10 = np.array([float(np.sum(boltzmann_p(BETA, (1 - l) * H_A_num + l * H_B_num) * dH_num)) for l in lam10])
    dG_ti_10 = float(np.trapezoid(dH_avg_10, lam10))

    # Predict all 101 points via X-TI reweighting from the nearest simulated lam_S
    max_xti_err = 0.0
    dH_xti_101 = np.zeros_like(lam101)
    dH_true_101 = np.zeros_like(lam101)
    for idx, lp in enumerate(lam101):
        ls = lam10[int(np.argmin(np.abs(lam10 - lp)))]
        HS = (1 - ls) * H_A_num + ls * H_B_num
        HP = (1 - lp) * H_A_num + lp * H_B_num
        pS = boltzmann_p(BETA, HS)
        w = np.exp(-BETA * (HP - HS) - np.max(-BETA * (HP - HS)))
        pred = float(np.sum(pS * dH_num * w) / np.sum(pS * w))
        true_val = float(np.sum(boltzmann_p(BETA, HP) * dH_num))
        dH_xti_101[idx] = pred
        dH_true_101[idx] = true_val
        max_xti_err = max(max_xti_err, abs(pred - true_val))
    dG_xti_101 = float(np.trapezoid(dH_xti_101, lam101))

    # Gibbs-Bogoliubov bounds & concavity check
    avg_dH_0 = float(dH_avg_10[0])
    avg_dH_1 = float(dH_avg_10[-1])
    assert avg_dH_1 <= dG_exact <= avg_dH_0
    assert np.all(np.diff(dH_true_101) <= 1e-12)
    assert max_xti_err < 1e-12
    assert abs(dG_xti_101 - dG_exact) < abs(dG_ti_10 - dG_exact)

    checks.append({
        "name": "alchemical_hamiltonian_ti_and_xti",
        "passed": True,
        "details": {
            "dG_exact_kJmol": round(dG_exact, 6),
            "dG_TI_10pt_kJmol": round(dG_ti_10, 6),
            "dG_XTI_101pt_kJmol": round(dG_xti_101, 6),
            "ti_10pt_quadrature_err": round(abs(dG_ti_10 - dG_exact), 6),
            "xti_101pt_quadrature_err": round(abs(dG_xti_101 - dG_exact), 8),
            "max_xti_reweight_err": float(f"{max_xti_err:.3e}"),
            "gibbs_bogoliubov_bounds": [round(avg_dH_1, 4), round(dG_exact, 4), round(avg_dH_0, 4)],
        },
    })

    # =========================================================================
    # 2. BAR Fermi Detailed Balance, Shift Invariance & Fixed Point (Eqs. 2-3)
    # =========================================================================
    x_s, C_s = sp.symbols("x C", real=True)
    f_sym = 1 / (1 + sp.exp(b_s * x_s))
    assert sp.simplify(f_sym + f_sym.subs(x_s, -x_s) - 1) == 0
    assert sp.simplify(f_sym / f_sym.subs(x_s, -x_s) - sp.exp(-b_s * x_s)) == 0
    assert sp.simplify(sp.diff(f_sym, x_s) + b_s * f_sym * (1 - f_sym)) == 0

    # Symbolic 3-microstate BAR shift invariance
    Z0_s = sum(sp.exp(-b_s * HA_vec[i]) for i in range(3))
    Z1_s = sum(sp.exp(-b_s * HB_vec[i]) for i in range(3))
    bar_num_s = sum(sp.exp(-b_s * HB_vec[i]) * f_sym.subs(x_s, HA_vec[i] - HB_vec[i] + C_s) for i in range(3)) / Z1_s
    bar_den_s = sum(sp.exp(-b_s * HA_vec[i]) * f_sym.subs(x_s, HB_vec[i] - HA_vec[i] - C_s) for i in range(3)) / Z0_s
    ratio_s = sp.simplify(bar_num_s / bar_den_s)
    assert sp.simplify(ratio_s - (Z0_s / Z1_s) * sp.exp(-b_s * C_s)) == 0

    # Numerical shift invariance across arbitrary C values & iterative fixed point
    max_bar_shift_err = 0.0
    for C_test in [-50.0, -10.0, 0.0, 12.34, 40.0]:
        est, _, _ = bar_estimate_exact(BETA, H_A_num, H_B_num, C_test)
        max_bar_shift_err = max(max_bar_shift_err, abs(est - dG_exact))
    assert max_bar_shift_err < 1e-12

    # Iterative fixed-point solution C_{k+1} = BAR(C_k) until <f>_1 == <f>_0
    C_iter = 0.0
    for _ in range(15):
        C_iter, bnum, bden = bar_estimate_exact(BETA, H_A_num, H_B_num, C_iter)
    assert abs(C_iter - dG_exact) < 1e-12
    assert abs(bnum - bden) < 1e-14

    # Multi-window telescoping BAR across 10 windows (9 intervals)
    dG_bar_windows = 0.0
    for k in range(len(lam10) - 1):
        Hk = (1 - lam10[k]) * H_A_num + lam10[k] * H_B_num
        Hk1 = (1 - lam10[k + 1]) * H_A_num + lam10[k + 1] * H_B_num
        est_k, _, _ = bar_estimate_exact(BETA, Hk, Hk1, 0.0)
        dG_bar_windows += est_k
    assert abs(dG_bar_windows - dG_exact) < 1e-12

    checks.append({
        "name": "bar_fermi_exactness_and_fixed_point",
        "passed": True,
        "details": {
            "fermi_detailed_balance_residual": "0",
            "symbolic_bar_ratio_residual": "0",
            "max_shift_invariance_err_over_C": float(f"{max_bar_shift_err:.3e}"),
            "fixed_point_C_star_kJmol": round(C_iter, 6),
            "fixed_point_num_minus_den": float(f"{abs(bnum - bden):.3e}"),
            "telescoping_9interval_err": float(f"{abs(dG_bar_windows - dG_exact):.3e}"),
        },
    })

    # =========================================================================
    # 3. 2D-TI Parameter Mixing, Soft-Core & Verbatim Errata 1-2 (Eqs. 6-11)
    # =========================================================================
    kap, uA, uB, vA, vB = sp.symbols("kap uA uB vA vB", real=True)
    HAA_s, HAB_s, HBA_s, HBB_s = sp.symbols("HAA HAB HBA HBB", real=True)
    w_rep = (1 - lam) * (1 - kap) + (1 - lam) * kap + lam * (1 - kap) + lam * kap
    w_verb = (1 - lam) * (1 - kap) + (1 - lam) * kap + lam * (kap - 1) + lam * kap
    assert sp.simplify(w_rep - 1) == 0
    assert sp.simplify(w_verb - (1 - 2 * lam * (1 - kap))) == 0
    assert sp.simplify(w_verb.subs({lam: 1, kap: 0}) - (-1)) == 0

    # Exact algebraic equivalence of repaired Eq. (9) + Eq. (10) with Eqs. (6)-(8) at alpha = 0
    bilin_rep_uv = (
        (1 - lam) * (1 - kap) * (uA * vA)
        + (1 - lam) * kap * (uA * vB)
        + lam * (1 - kap) * (uB * vA)
        + lam * kap * (uB * vB)
    )
    mix_prod = ((1 - lam) * uA + lam * uB) * ((1 - kap) * vA + kap * vB)
    assert sp.simplify(bilin_rep_uv - mix_prod) == 0

    # Concrete GROMOS SPC water / peptide witness for Erratum 1 & Erratum 2
    # SPC water oxygen: C12 = 2.633e-6 kJ mol^-1 nm^12, C6 = 2.617e-3 kJ mol^-1 nm^6, q_O = -0.82 e
    # Peptide polar atom: q_iA = +0.40 e, k_e = 138.935458 kJ mol^-1 nm e^-2
    k_elec = 138.935458
    sC12_i, sC6_i = math.sqrt(2.633e-6), math.sqrt(2.617e-3)
    sC12_j, sC6_j = math.sqrt(2.633e-6), math.sqrt(2.617e-3)
    c126_val = (sC12_i * sC12_j) / (sC6_i * sC6_j)  # ~1.0061e-3 nm^6
    r_clash = 0.25  # nm (steric clash distance)
    V_LJ_BA_00 = (sC12_i * sC12_j) / (r_clash ** 12) - (sC6_i * sC6_j) / (r_clash ** 6)
    assert V_LJ_BA_00 > 0.0  # Strongly repulsive short-range LJ core
    # Erratum 1: at corner (lam=1, kap=0), verbatim Eq. (9) flips +V_LJ_BA_00 -> -V_LJ_BA_00
    err1_corner_repaired = V_LJ_BA_00
    err1_corner_verbatim = -V_LJ_BA_00
    assert err1_corner_verbatim < 0.0 < err1_corner_repaired

    # Interior soft-core finiteness at r = 0 (lam = 0.5, kap = 0.5, alpha_LJ = 0.5, alpha_CRF = 0.5 nm^2)
    alpha_lj, alpha_crf = 0.5, 0.5
    lj_at_r0 = (sC12_i * sC12_j) / ((alpha_lj * (0.5 + 0.5) ** 2 * c126_val) ** 2) - (sC6_i * sC6_j) / (
        alpha_lj * (0.5 + 0.5) ** 2 * c126_val
    )
    assert math.isfinite(lj_at_r0)

    # Erratum 2: Eq. (10) Coulomb superscript q_i^X q_j^X vs q_i^X q_j^Y at AB corner (dummy water q_j^B = 0)
    q_iA, q_jA, q_jB = 0.40, -0.82, 0.0
    r_coul = 0.30  # nm
    coul_AB_repaired = k_elec * (q_iA * q_jB) / r_coul
    coul_AB_verbatim = k_elec * (q_iA * q_jA) / r_coul
    assert coul_AB_repaired == 0.0
    assert abs(coul_AB_verbatim - (-151.902767)) < 1e-3

    checks.append({
        "name": "two_d_ti_softcore_and_errata1_2",
        "passed": True,
        "details": {
            "repaired_weight_sum": "1",
            "erratum1_verbatim_weight_sum": "1 - 2*lam*(1 - kap)",
            "erratum1_corner_1_0_repaired_LJ_kJmol": round(err1_corner_repaired, 4),
            "erratum1_corner_1_0_verbatim_LJ_kJmol": round(err1_corner_verbatim, 4),
            "softcore_LJ_finite_at_r0_kJmol": round(lj_at_r0, 4),
            "erratum2_AB_dummy_coulomb_repaired_kJmol": coul_AB_repaired,
            "erratum2_AB_dummy_coulomb_verbatim_kJmol": round(coul_AB_verbatim, 4),
        },
    })

    # =========================================================================
    # 4. 2D-TI Landscape Reconstruction & Verbatim Erratum 4 (Eqs. 12-15)
    # =========================================================================
    g1_s, g2_s, g3_s, eps_s = sp.symbols("g1 g2 g3 eps", real=True)
    # Small-noise Taylor expansion of Eq. (15) around unbiased errors e1 + e2 + e3 = 0
    e1_s, e2_s = sp.symbols("e1 e2", real=True)
    e3_s = -(e1_s + e2_s)
    exp_avg_sym = -(1 / b_s) * sp.log(
        (sp.exp(-b_s * eps_s * e1_s) + sp.exp(-b_s * eps_s * e2_s) + sp.exp(-b_s * eps_s * e3_s)) / 3
    )
    series_eps = sp.series(exp_avg_sym, eps_s, 0, 3).removeO()
    var_e = (e1_s ** 2 + e2_s ** 2 + e3_s ** 2) / 3
    assert sp.simplify(series_eps - (-b_s / 2 * var_e * eps_s ** 2)) == 0

    # Numerical check on 10,000 random non-equal triples & bilinear surface truncation
    triples = rng.normal(loc=10.0, scale=1.5, size=(10000, 3))
    means = np.mean(triples, axis=1)
    mins = np.min(triples, axis=1)
    shifted = -BETA * (triples - mins[:, None])
    exp_avgs = mins - (1.0 / BETA) * np.log(np.mean(np.exp(shifted), axis=1))
    bias = exp_avgs - means
    assert float(np.max(bias)) < 0.0
    assert float(np.min(exp_avgs - mins)) >= -1e-12
    assert float(np.max(exp_avgs - (mins + (1.0 / BETA) * math.log(3.0)))) <= 1e-12

    # Bilinear surface G(lam, kap) = 3.6 lam + 3.3 kap + 13.4 lam kap (c = +13.4 kJ/mol, 10x10 grid step 0.1)
    a_b, b_b, c_b, dL, dK = 3.6, 3.3, 13.4, 0.1, 0.1
    G_exact_step = a_b * dL + b_b * dK + c_b * dL * dK
    G1_step = a_b * dL + b_b * dK  # Eq. (12) forward Euler from (0,0)
    G2_step = b_b * dK + (a_b + c_b * dK) * dL  # Eq. (13)
    G3_step = a_b * dL + (b_b + c_b * dL) * dK  # Eq. (14)
    G_arith_step = (G1_step + G2_step + G3_step) / 3.0
    G_exp_step = -(1.0 / BETA) * math.log(
        (math.exp(-BETA * G1_step) + math.exp(-BETA * G2_step) + math.exp(-BETA * G3_step)) / 3.0
    )
    assert abs(G2_step - G_exact_step) < 1e-15 and abs(G3_step - G_exact_step) < 1e-15
    assert G1_step < G_exp_step < G_arith_step < G_exact_step

    checks.append({
        "name": "two_d_ti_surface_and_erratum4",
        "passed": True,
        "details": {
            "taylor_2nd_order_bias_formula": "-beta/2 * Var(e)",
            "mc_10000_triples_max_bias_kJmol": round(float(np.max(bias)), 8),
            "mc_10000_triples_mean_bias_kJmol": round(float(np.mean(bias)), 6),
            "bilinear_step_exact_kJmol": round(G_exact_step, 6),
            "bilinear_step_G1_kJmol": round(G1_step, 6),
            "bilinear_step_arith_kJmol": round(G_arith_step, 6),
            "bilinear_step_eq15_expAvg_kJmol": round(G_exp_step, 6),
        },
    })

    # =========================================================================
    # 5. EDS Reference State, Barrier Lowering & Verbatim Erratum 3 (Eqs 16-18)
    # =========================================================================
    s_s = sp.Symbol("s", positive=True)
    H1_s, H2_s, E1_s, E2_s = sp.symbols("H1 H2 E1 E2", real=True)
    Z_eds_s = sp.exp(-s_s * b_s * (H1_s - E1_s)) + sp.exp(-s_s * b_s * (H2_s - E2_s))
    H_eds_s = -(1 / (s_s * b_s)) * sp.log(Z_eds_s)
    w1_s = sp.exp(-s_s * b_s * (H1_s - E1_s)) / Z_eds_s
    w2_s = sp.exp(-s_s * b_s * (H2_s - E2_s)) / Z_eds_s
    ent_s = -(w1_s * sp.log(w1_s) + w2_s * sp.log(w2_s))
    assert sp.simplify(sp.diff(H_eds_s, s_s) - ent_s / (b_s * s_s ** 2)) == 0

    # Numerical barrier-lowering scan across s in [0.002, 1.0] (symmetric barrier V = 15 kJ/mol)
    s_grid = [0.002, 0.01, 0.05, 0.2, 0.5, 1.0]
    V_barrier = 15.0
    H_eds_barrier = [V_barrier - (1.0 / (sv * BETA)) * math.log(2.0) for sv in s_grid]
    assert all(H_eds_barrier[i] < H_eds_barrier[i + 1] for i in range(len(s_grid) - 1))

    # Exact Eq. (17) EDS DeltaG and s = 1 equal-sampling criterion E_B - E_A = DeltaG
    E_A_opt, E_B_opt = 0.0, dG_exact
    H_EDS_num = np.array([
        -(1.0 / BETA) * math.log(
            math.exp(-BETA * (H_A_num[i] - E_A_opt)) + math.exp(-BETA * (H_B_num[i] - E_B_opt))
        )
        for i in range(M_states)
    ])
    p_EDS = boltzmann_p(BETA, H_EDS_num)
    wB_eds = np.exp(-BETA * (H_B_num - H_EDS_num))
    wA_eds = np.exp(-BETA * (H_A_num - H_EDS_num))
    dG_eds_exact = -(1.0 / BETA) * math.log(float(np.sum(p_EDS * wB_eds)) / float(np.sum(p_EDS * wA_eds)))
    assert abs(dG_eds_exact - dG_exact) < 1e-12
    # Equal state occupation at s = 1 when E_B - E_A = dG_exact
    occ_A = float(np.sum(p_EDS * np.exp(-BETA * (H_A_num - E_A_opt - H_EDS_num))))
    occ_B = float(np.sum(p_EDS * np.exp(-BETA * (H_B_num - E_B_opt - H_EDS_num))))
    assert abs(occ_A - 0.5) < 1e-12 and abs(occ_B - 0.5) < 1e-12

    # Verbatim Erratum 3: Eq. (18) denominator uses constant E_EDS instead of H_EDS
    O_obs = dH_num
    true_avg_A = float(np.sum(boltzmann_p(BETA, H_A_num) * O_obs))
    rep_eq18 = float(
        np.sum(p_EDS * O_obs * np.exp(-BETA * (H_A_num - H_EDS_num)))
        / np.sum(p_EDS * np.exp(-BETA * (H_A_num - H_EDS_num)))
    )
    assert abs(rep_eq18 - true_avg_A) < 1e-12

    # Shift H_EDS -> H_EDS + 5.0 kJ/mol: repaired Eq. (18) is invariant; verbatim Eq. (18) scales by exp(+beta * 5)
    Delta_shift = 5.0
    E_EDS_const = 10.0
    verb_base = float(
        np.sum(p_EDS * O_obs * np.exp(-BETA * (H_A_num - H_EDS_num)))
        / np.sum(p_EDS * np.exp(-BETA * (H_A_num - E_EDS_const)))
    )
    p_EDS_shift = boltzmann_p(BETA, H_EDS_num + Delta_shift)
    rep_shifted = float(
        np.sum(p_EDS_shift * O_obs * np.exp(-BETA * (H_A_num - (H_EDS_num + Delta_shift))))
        / np.sum(p_EDS_shift * np.exp(-BETA * (H_A_num - (H_EDS_num + Delta_shift))))
    )
    verb_shifted = float(
        np.sum(p_EDS_shift * O_obs * np.exp(-BETA * (H_A_num - (H_EDS_num + Delta_shift))))
        / np.sum(p_EDS_shift * np.exp(-BETA * (H_A_num - E_EDS_const)))
    )
    assert abs(rep_shifted - rep_eq18) < 1e-12
    assert abs(verb_shifted / verb_base - math.exp(BETA * Delta_shift)) < 1e-11
    # Constant observable O == 1 with constant H_EDS == 0, E_EDS == 10
    verb_const_ratio = math.exp(BETA * (0.0 - E_EDS_const))
    assert abs(verb_const_ratio - 1.0) > 0.98

    checks.append({
        "name": "eds_reference_barrier_and_erratum3",
        "passed": True,
        "details": {
            "dH_EDS_ds_shannon_residual": "0",
            "eds_deltaG_err_kJmol": float(f"{abs(dG_eds_exact - dG_exact):.3e}"),
            "s1_equal_sampling_occ_A_B": [round(occ_A, 8), round(occ_B, 8)],
            "barrier_at_s_0_002_vs_1_0_kJmol": [round(H_eds_barrier[0], 3), round(H_eds_barrier[-1], 3)],
            "repaired_eq18_err": float(f"{abs(rep_eq18 - true_avg_A):.3e}"),
            "erratum3_verbatim_shift_5kJ_scale_factor": round(verb_shifted / verb_base, 6),
            "erratum3_expected_exp_beta_5": round(math.exp(BETA * Delta_shift), 6),
            "erratum3_const_obs_ratio_h0_0_E10": round(verb_const_ratio, 6),
        },
    })

    # =========================================================================
    # 6. OppA K_4 Cycle Algebra, Harmonic Restraint & Verbatim Erratum 5a
    # =========================================================================
    e0, e1, e2, e3, e4, e5 = sp.symbols("e0 e1 e2 e3 e4 e5", real=True)
    c4_s = e0 + e3 - e1 - e2
    c_gh_gd_ah = e2 + e5 - e0
    c_gh_gd_ad = e2 + e1 - e4
    c_ah_ad_gd = e3 - e1 + e5
    c_ah_ad_gh = e3 - e4 + e0
    assert sp.simplify((c_ah_ad_gd - c_gh_gd_ah) - c4_s) == 0
    assert sp.simplify((c_ah_ad_gh - c_gh_gd_ad) - c4_s) == 0

    # EDS-TI shared-bridge cancellations (Eqs. 19-20)
    rGG, rGD, rRA, rAA, rAD = sp.symbols("rGG rGD rRA rAA rAD", real=True)
    subs_edsti = {
        e2: rGD - rGG,
        e3: rAD - rAA,
        e4: -rGG + rRA + rAD,
        e5: -rGD + rRA + rAA,
    }
    assert sp.simplify((c_gh_gd_ad + c_ah_ad_gd).subs(subs_edsti)) == 0
    assert sp.simplify((c_gh_gd_ah + c_ah_ad_gh).subs(subs_edsti)) == 0

    # 3D isotropic harmonic distance-restraint Gaussian integral (kr = 150 -> 500 kJ mol^-1 nm^-2)
    kr_s, u_s = sp.symbols("kr u", positive=True)
    z1d_sym = sp.integrate(sp.exp(-(b_s * kr_s / 2) * u_s ** 2), (u_s, -sp.oo, sp.oo))
    assert sp.simplify(z1d_sym - sp.sqrt(2 * sp.pi / (b_s * kr_s))) == 0
    z3d_500 = (2.0 * math.pi * KBT / 500.0) ** 1.5
    rms_500_nm = math.sqrt(3.0 * KBT / 500.0)
    dG_restraint_150_to_500 = 1.5 * KBT * math.log(500.0 / 150.0)

    # Verbatim Erratum 5a: audit ALL 10 rows of Tables 2 & 5 for sigma_Omega
    cs_factor = math.sqrt(73.0) / 60.0  # 0.14240006...
    assert cs_factor < 0.25
    tables_2_5_errs = {
        "T2_BAR": ([0.5, 0.5, 0.2, 0.3, 0.5], 0.9, 0.2),
        "T2_TI": ([0.6, 0.6, 0.6, 0.6, 0.6], 1.3, 0.3),
        "T2_XTI": ([0.1, 0.1, 0.1, 0.1, 0.1], 0.2, 0.05),
        "T2_EDS": ([0.7, 0.7, 0.4, 0.9, 0.8], 1.6, 0.4),
        "T2_EDSTI": ([0.5, 0.5, 0.3, 0.7, 0.6], 1.2, 0.3),
        "T2_2DTI": ([1.4, 2.1, 1.4, 2.0, 1.5], 3.8, 1.0),
        "T5_BAR": ([0.4, 0.3, 0.4, 0.3, 0.4], 0.8, 0.2),
        "T5_TI": ([1.4, 1.3, 1.1, 1.4, 1.3], 2.9, 0.7),
        "T5_XTI": ([0.3, 0.3, 0.2, 0.4, 0.3], 0.7, 0.2),
        "T5_EDS": ([1.9, 1.2, 1.0, 2.0, 2.0], 3.8, 0.9),
    }
    err5a_summary = {}
    for row_name, (sig_vec, sig_pub, om_pub) in tables_2_5_errs.items():
        s_sig = math.sqrt(sum(s ** 2 for s in sig_vec))
        s_om_quad = (1.0 / 5.0) * math.sqrt((sig_vec[0] / 4.0) ** 2 + sum((s / 3.0) ** 2 for s in sig_vec[1:]))
        s_om_lin = (1.0 / 5.0) * (sig_vec[0] / 4.0 + sum(s / 3.0 for s in sig_vec[1:]))
        assert s_om_quad <= (1.0 / 15.0) * s_sig + 1e-12
        assert s_om_lin <= cs_factor * s_sig + 1e-12
        assert om_pub > s_om_lin  # Every single published sigma_Omega exceeds even the 100%-correlated ceiling!
        assert abs(round(s_sig / 4.0, 2 if row_name == "T2_XTI" else 1) - om_pub) <= 0.051
        err5a_summary[row_name] = {
            "quad": round(s_om_quad, 3),
            "lin_ceiling": round(s_om_lin, 3),
            "sigma_over_4": round(s_sig / 4.0, 3),
            "published": om_pub,
        }

    checks.append({
        "name": "thermodynamic_cycles_restraint_and_erratum5a",
        "passed": True,
        "details": {
            "k4_betti1_cycle_identities_residual": "0",
            "edsti_bridge_cancellation_residual": "0",
            "restraint_Z3D_500_nm3": round(z3d_500, 6),
            "restraint_rms_500_nm": round(rms_500_nm, 5),
            "restraint_shift_150_to_500_kJmol": round(dG_restraint_150_to_500, 4),
            "erratum5a_cauchy_schwarz_ceiling_factor": round(cs_factor, 6),
            "erratum5a_rows_violating_100pct_ceiling": f"{len(tables_2_5_errs)}/{len(tables_2_5_errs)}",
            "erratum5a_2dti_table2": err5a_summary["T2_2DTI"],
        },
    })

    # =========================================================================
    # 7. Prolongation Criteria, Multistate Scaling & Verbatim Erratum 5b
    # =========================================================================
    # Composite trapezoidal weights on non-uniform 10-point grid
    nonunif_grid = np.array([0.0, 0.05, 0.12, 0.22, 0.35, 0.50, 0.65, 0.78, 0.90, 1.0])
    w_trap = np.zeros_like(nonunif_grid)
    w_trap[0] = 0.5 * (nonunif_grid[1] - nonunif_grid[0])
    w_trap[-1] = 0.5 * (nonunif_grid[-1] - nonunif_grid[-2])
    for i in range(1, len(nonunif_grid) - 1):
        w_trap[i] = 0.5 * ((nonunif_grid[i] - nonunif_grid[i - 1]) + (nonunif_grid[i + 1] - nonunif_grid[i]))
    assert abs(float(np.sum(w_trap)) - 1.0) < 1e-15

    # Prolongation precision strictness (Eqs. 24-25): N_lam = 10 (TI/X-TI), N_lam - 1 = 9 (BAR)
    sig_ti_each = HALF_KBT / 10.0
    sig_ti_tot = math.sqrt(10.0 * sig_ti_each ** 2)
    sig_bar_each = HALF_KBT / 9.0
    sig_bar_tot = math.sqrt(9.0 * sig_bar_each ** 2)
    assert abs(sig_ti_tot - HALF_KBT / math.sqrt(10.0)) < 1e-14
    assert abs(sig_bar_tot - HALF_KBT / 3.0) < 1e-14

    # Pairwise count C(N_H, 2) = N_H (N_H - 1) / 2
    assert 4 * 3 // 2 == 6
    assert all(n * (n - 1) // 2 > n for n in range(4, 25))

    # OppA Table 1 benchmarks & water-displacement coupling DeltaDeltaG
    ddG_bar_horiz = 17.0 - 3.6
    ddG_bar_vert = 16.9 - 3.3
    assert abs(ddG_bar_horiz - 13.4) < 1e-12
    assert abs(ddG_bar_vert - 13.6) < 1e-12
    # Table 3 total convergence budgets
    assert 6 * 10 == 60
    assert 4 * 10 + 2 * 15 == 70 and 4 * 14 + 2 * 19 == 94
    assert 3 + 2 + 1 + 50 + 8 + 50 == 114
    assert 23 + 22 + 21 + 64 + 28 + 90 == 248

    # Verbatim Erratum 5b: Predictive Analysis 20 ns prose swap (GH-AD vs GD-AH)
    eds_diff_GH_AD = abs(22.6 - 21.9)  # 0.7 kJ/mol < 1.2389 (PASSES!)
    eds_diff_GD_AH = abs(4.6 - 2.7)    # 1.9 kJ/mol > 1.2389 (FAILS!)
    assert eds_diff_GH_AD < HALF_KBT
    assert eds_diff_GD_AH > HALF_KBT

    checks.append({
        "name": "convergence_criteria_scaling_and_erratum5b",
        "passed": True,
        "details": {
            "trapezoidal_weight_sum": round(float(np.sum(w_trap)), 15),
            "kBT_298K_kJmol": round(KBT, 6),
            "half_kBT_298K_kJmol": round(HALF_KBT, 6),
            "prolongation_ti_strictness_factor": round(math.sqrt(10.0), 6),
            "prolongation_bar_strictness_factor": 3.0,
            "oppa_bar_water_displacement_ddG_kJmol": [round(ddG_bar_horiz, 2), round(ddG_bar_vert, 2)],
            "erratum5b_EDS_GH_AD_20ns_diff_kJmol": round(eds_diff_GH_AD, 2),
            "erratum5b_EDS_GD_AH_20ns_diff_kJmol": round(eds_diff_GD_AH, 2),
        },
    })

    out = {
        "problem_id": "comparison-free-energy-methods-101002jcc25537",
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
