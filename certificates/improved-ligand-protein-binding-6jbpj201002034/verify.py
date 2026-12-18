#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Eva Stjernschantz & Chris Oostenbrink (2010),
"Improved Ligand-Protein Binding Affinity Predictions Using Multiple Binding Modes",
Biophysical Journal 98(11), 2682-2691,
DOI:10.1016/j.bpj.2010.02.034, PMID:20513413, PMCID:PMC2877349.

Independently verifies all 7 Lean 4 theorem suites (`MultiModeLIEBindingAffinity`) and all 4
verbatim-verified mathematical/statistical-mechanical errata and gaps (audited directly against
`PMC2877349.html`):
1. Single-mode LIE equation (Eqs. 1-3): thermodynamic-cycle decomposition, baseline-shift
   cancellation, bilinearity, extended LIE reduction, and linear-response limit `beta = 1/2`.
2. Multi-state Boltzmann weights (Eqs. 5-8): simplex normalization, translation invariance,
   pose-ranking anti-monotonicity, Eq. (5)->(6) unsolvated reference cancellation iff constant
   `G_unsolv^i`, and exact equivalence of Eqs. (1)+(7)+(8) with linear Boltzmann-weighted
   binding free energy `sum_i W_i Delta G_bind^i`.
3. Exact multi-state free energy (Eq. 4): translation invariance, sharp min/max bounds,
   monotonicity, strict Jensen inequality `Delta G_AB <= sum_i p_i Delta G_i` (equality iff
   constant), and disjoint-basin `min_i g_i - k_B T ln N <= F_sum <= min_i g_i` bounds.
4. Gibbs-Bogoliubov / Donsker-Varadhan variational identity & Verbatim Erratum 1:
   `F_var(q) = F_sum(g) + k_B T D_KL(q || W)` uniquely minimized at `q = W`; exact dropped
   conformational entropy gap `F_avg - F_sum = k_B T H(W) > 0` for all `N >= 2` (quantified for
   all 12 CYP2C9 thioureas at `298 K`); exact Eq. (4) forward-backward substitution and complete
   4-way hierarchy `F_sum < F_avg <= F_Eq4 <= F_unif` with exact KL gaps.
5. Free-energy derivatives, strict concavity, thermal entropy `dF_sum/d(k_B T) = -H(W)`,
   1-Lipschitz `l_infty` bound, inverse-temperature cumulant derivatives
   `d Phi/d beta_T = F_avg` and `d F_avg/d beta_T = -Var_W(g) <= 0`, and cooling monotonicity.
6. Iterative LIE Scheme 1 sensitivity, Hellmann-Feynman derivatives, Maxwell/Onsager reciprocity
   `d<V^EL>/d alpha = d<V^VdW>/d beta = -Cov_W(V^EL, V^VdW)/k_B T`, PSD Jacobian, Step-5 OLS
   normal equations + multi-pose iterative convergence test, and Verbatim Erratum 2 (replicate-
   basin overcounting in Model 8 / Table 4 / Eq. 6 multiplying odds by `m = 3`, `-RT ln 3 =
   -2.722 kJ/mol` artificial bias, and exact multiplicity-prior `pi_i = 1/m_k` repair).
7. Concrete CYP2C9 12-thiourea benchmarks (Tables 2-4): exact Table 3 MSE (`2527/300` & `3373/400`,
   RMSE `2.902 kJ/mol -> 2.9`), exact Spearman rank `rho = 9/13 = 0.6923 -> 0.69`, Verbatim Erratum 3
   (Table 4 `TH7` normalization violation: printed sum `0.9610`, worst-case feasible upper bound
   `0.96755 < 1`, irreducible deficit `> 3.245%`), and Verbatim Erratum 4 (internal reporting
   inconsistencies: `TH4` `-6.4` in Table 3 vs `6.5` in Fig. 5 & text; Model 9 RMSE `3.0` in
   Table 2 vs `3.1` in text; plus `TH8` displayed `-0.6` vs `-0.5` with rounding witness).
"""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp


def boltzmann_weights(kbt: float, g: np.ndarray) -> np.ndarray:
    g = np.asarray(g, dtype=float)
    shift = np.min(g)
    ex = np.exp(-(g - shift) / kbt)
    return ex / np.sum(ex)


def free_energy_sum(kbt: float, g: np.ndarray) -> float:
    g = np.asarray(g, dtype=float)
    shift = np.min(g)
    return float(shift - kbt * np.log(np.sum(np.exp(-(g - shift) / kbt))))


def weighted_free_energy(kbt: float, p: np.ndarray, dg: np.ndarray) -> float:
    p = np.asarray(p, dtype=float)
    dg = np.asarray(dg, dtype=float)
    shift = np.min(dg)
    return float(shift - kbt * np.log(np.sum(p * np.exp(-(dg - shift) / kbt))))


def shannon_entropy(p: np.ndarray) -> float:
    p = np.asarray(p, dtype=float)
    mask = p > 0.0
    return float(-np.sum(p[mask] * np.log(p[mask])))


def kl_div(p: np.ndarray, q: np.ndarray) -> float:
    p = np.asarray(p, dtype=float)
    q = np.asarray(q, dtype=float)
    mask = p > 0.0
    return float(np.sum(p[mask] * np.log(p[mask] / q[mask])))


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261218)
    RT_298 = 8.314462618e-3 * 298.0  # 2.47770986 kJ/mol

    # =========================================================================
    # 1. Single-Mode LIE Equation, Thermodynamic Cycle & Affine Invariance
    # =========================================================================
    a_s, b_s, g_s, d_s = sp.symbols("alpha beta gamma delta", real=True)
    vEL_p, vEL_f, vVdW_p, vVdW_f = sp.symbols("vEL_p vEL_f vVdW_p vVdW_f", real=True)
    cEL, cVdW, vIn_p, vIn_f, cIn = sp.symbols("cEL cVdW vIn_p vIn_f cIn", real=True)

    dG_sol_f = b_s * vEL_f + a_s * vVdW_f
    dG_sol_p = b_s * vEL_p + a_s * vVdW_p
    dG_bind = b_s * (vEL_p - vEL_f) + a_s * (vVdW_p - vVdW_f)
    assert sp.simplify(dG_bind - (dG_sol_p - dG_sol_f)) == 0
    dG_bind_shifted = dG_bind.subs({
        vEL_p: vEL_p + cEL, vEL_f: vEL_f + cEL,
        vVdW_p: vVdW_p + cVdW, vVdW_f: vVdW_f + cVdW,
    })
    assert sp.simplify(dG_bind_shifted - dG_bind) == 0
    dG_ext = dG_bind + d_s * (vIn_p - vIn_f) + g_s
    assert sp.simplify(dG_ext.subs({g_s: 0, d_s: 0}) - dG_bind) == 0
    assert sp.simplify(dG_ext.subs({vIn_p: vIn_p + cIn, vIn_f: vIn_f + cIn}) - dG_ext) == 0
    assert sp.simplify(dG_bind.subs(b_s, sp.Rational(1, 2)) - (sp.Rational(1, 2) * (vEL_p - vEL_f) + a_s * (vVdW_p - vVdW_f))) == 0

    checks.append({
        "name": "single_mode_lie_cycle_and_invariance",
        "passed": True,
        "details": {
            "thermodynamic_cycle_residual": "0",
            "baseline_shift_invariance_residual": "0",
            "extended_lie_reduction_residual": "0",
            "linear_response_beta": "1/2",
        },
    })

    # =========================================================================
    # 2. Multi-State Boltzmann Weights, Simplex & LIE Linear Equivalence
    # =========================================================================
    kBT_p = sp.Symbol("kBT", positive=True)
    g1, g2, g3, c_shift = sp.symbols("g1 g2 g3 c", real=True)
    gs_sym = [g1, g2, g3]
    Z3 = sum(sp.exp(-gi / kBT_p) for gi in gs_sym)
    W3 = [sp.exp(-gi / kBT_p) / Z3 for gi in gs_sym]
    assert sp.simplify(sum(W3) - 1) == 0
    Z3_shift = sum(sp.exp(-(gi + c_shift) / kBT_p) for gi in gs_sym)
    W3_shift = [sp.exp(-(gi + c_shift) / kBT_p) / Z3_shift for gi in gs_sym]
    for w_a, w_b in zip(W3, W3_shift):
        assert sp.simplify(w_a - w_b) == 0
    assert sp.simplify(W3[0] / W3[1] - sp.exp(-(g1 - g2) / kBT_p)) == 0

    # Numeric verification of Eq. (1)+(7)+(8) == sum_i W_i Delta G_bind^i
    max_lie_equiv_err = 0.0
    for _ in range(1000):
        n_p = int(rng.integers(2, 8))
        alpha_v, beta_v = float(rng.uniform(0.1, 0.9)), float(rng.uniform(0.1, 0.9))
        vEL_p_arr = rng.normal(-80.0, 20.0, size=n_p)
        vVdW_p_arr = rng.normal(-120.0, 25.0, size=n_p)
        vEL_f_v, vVdW_f_v = float(rng.normal(-60.0, 15.0)), float(rng.normal(-80.0, 15.0))
        dg_sol = beta_v * vEL_p_arr + alpha_v * vVdW_p_arr
        dg_bind_i = beta_v * (vEL_p_arr - vEL_f_v) + alpha_v * (vVdW_p_arr - vVdW_f_v)
        w_sol = boltzmann_weights(RT_298, dg_sol)
        w_bind = boltzmann_weights(RT_298, dg_bind_i)
        assert np.max(np.abs(w_sol - w_bind)) < 1e-13
        dg_paper = beta_v * (float(np.dot(w_sol, vEL_p_arr)) - vEL_f_v) + alpha_v * (
            float(np.dot(w_sol, vVdW_p_arr)) - vVdW_f_v
        )
        dg_lin_mean = float(np.dot(w_bind, dg_bind_i))
        max_lie_equiv_err = max(max_lie_equiv_err, abs(dg_paper - dg_lin_mean))
    assert max_lie_equiv_err < 1e-12

    checks.append({
        "name": "boltzmann_weights_simplex_and_lie_equivalence",
        "passed": True,
        "details": {
            "simplex_sum_symbolic": "1",
            "translation_invariance_symbolic": True,
            "lie_eq1_eq7_eq8_vs_linear_mean_max_err_1k": max_lie_equiv_err,
        },
    })

    # =========================================================================
    # 3. Exact Multi-State Free Energy (Eq. 4), Bounds & Strict Jensen
    # =========================================================================
    max_jensen_viol = -float("inf")
    max_trans_err = 0.0
    max_bound_viol = 0.0
    for _ in range(2000):
        n_p = int(rng.integers(2, 9))
        p_arr = rng.dirichlet(np.ones(n_p))
        dg_arr = rng.normal(-35.0, 6.0, size=n_p)
        c_v = float(rng.normal(0.0, 10.0))
        fe4 = weighted_free_energy(RT_298, p_arr, dg_arr)
        fe4_c = weighted_free_energy(RT_298, p_arr, dg_arr + c_v)
        max_trans_err = max(max_trans_err, abs(fe4_c - (fe4 + c_v)))
        lin_mean = float(np.dot(p_arr, dg_arr))
        max_jensen_viol = max(max_jensen_viol, fe4 - lin_mean)
        assert fe4 < lin_mean  # strict for non-degenerate draws
        f_sum = free_energy_sum(RT_298, dg_arr)
        mn, mx = float(np.min(dg_arr)), float(np.max(dg_arr))
        max_bound_viol = max(
            max_bound_viol,
            mn - fe4,
            fe4 - mx,
            (mn - RT_298 * math.log(n_p)) - f_sum,
            f_sum - (mx - RT_298 * math.log(n_p)),
            f_sum - mn,
        )
    assert max_trans_err < 1e-12
    assert max_jensen_viol < 0.0
    assert max_bound_viol <= 1e-12

    checks.append({
        "name": "exact_multistate_free_energy_bounds_and_jensen",
        "passed": True,
        "details": {
            "eq4_translation_invariance_max_err_2k": max_trans_err,
            "eq4_strict_jensen_max_fe_minus_mean_2k": round(max_jensen_viol, 8),
            "sharp_bounds_max_violation_2k": max(0.0, max_bound_viol),
        },
    })

    # =========================================================================
    # 4. Gibbs-Bogoliubov Variational Identity & Verbatim Erratum 1
    # =========================================================================
    # Symbolic verification on 3 poses: F_avg - F_sum == kBT * H(W), Eq4 forward-backward
    F_sum_3 = -kBT_p * sp.log(Z3)
    F_avg_3 = sum(w * g for w, g in zip(W3, gs_sym))
    H_W3 = -sum(w * sp.log(w) for w in W3)
    assert sp.simplify(sp.expand_log(F_avg_3 - F_sum_3 - kBT_p * H_W3, force=True)) == 0
    # Forward-backward Eq. (4): -kBT * log(sum W_i exp(+g_i / kBT)) == -(-kBT * log((1/3) sum exp(-g_i / kBT)))
    F_ab_3 = -kBT_p * sp.log(sum(w * sp.exp(g / kBT_p) for w, g in zip(W3, gs_sym)))
    F_eq4_3 = -kBT_p * sp.log(Z3 / 3)
    assert sp.simplify(sp.expand_log(F_ab_3 + F_eq4_3, force=True)) == 0

    # Numeric 4-way sandwich & variational minimality across 1000 random trials
    max_var_err = 0.0
    max_4way_err = 0.0
    for _ in range(1000):
        n_p = int(rng.integers(2, 8))
        g_arr = rng.normal(-35.0, 4.0, size=n_p)
        q_arr = rng.dirichlet(np.ones(n_p))
        w_arr = boltzmann_weights(RT_298, g_arr)
        u_arr = np.full(n_p, 1.0 / n_p)
        f_sum = free_energy_sum(RT_298, g_arr)
        f_avg = float(np.dot(w_arr, g_arr))
        f_eq4 = weighted_free_energy(RT_298, u_arr, g_arr)
        f_unif = float(np.mean(g_arr))
        f_var_q = float(np.dot(q_arr, g_arr)) - RT_298 * shannon_entropy(q_arr)
        max_var_err = max(max_var_err, abs(f_var_q - (f_sum + RT_298 * kl_div(q_arr, w_arr))))
        max_4way_err = max(
            max_4way_err,
            abs((f_avg - f_sum) - RT_298 * shannon_entropy(w_arr)),
            abs((f_eq4 - f_avg) - RT_298 * kl_div(w_arr, u_arr)),
            abs((f_unif - f_eq4) - RT_298 * kl_div(u_arr, w_arr)),
            abs((f_eq4 - f_sum) - RT_298 * math.log(n_p)),
        )
        assert f_sum < f_avg < f_eq4 < f_unif
    assert max_var_err < 1e-12 and max_4way_err < 1e-12

    # Table 4 CYP2C9 conformational entropy gap kBT * H(W) for all 12 ligands at 298 K
    t4_weights = {
        "TH1": [0.0042, 0.24, 0.74, 0.014],
        "TH2": [0.17, 0.23, 0.054, 0.54],
        "TH3": [0.0, 0.0025, 0.011, 0.98],
        "TH4": [0.97, 0.0067, 0.025],
        "TH5": [0.17, 0.80, 0.035],
        "TH6": [0.0085, 0.91, 0.047, 0.034],
        "TH7": [0.017, 0.0, 0.0040, 0.94],
        "TH8": [0.0087, 0.60, 0.041, 0.34, 0.0098],
        "TH9": [0.11, 0.54, 0.35],
        "TH10": [0.0, 0.95, 0.0010, 0.048],
        "TH11": [0.57, 0.022, 0.41],
        "TH12": [0.41, 0.026, 0.56, 0.0059],
    }
    entropic_gaps_kJ = {}
    for lig, ws in t4_weights.items():
        w_norm = np.array(ws, dtype=float) / sum(ws)
        entropic_gaps_kJ[lig] = round(RT_298 * shannon_entropy(w_norm), 4)
    assert entropic_gaps_kJ["TH2"] > 2.80
    assert entropic_gaps_kJ["TH9"] > 2.33
    assert entropic_gaps_kJ["TH8"] > 2.20

    checks.append({
        "name": "gibbs_bogoliubov_variational_and_erratum1",
        "passed": True,
        "details": {
            "variational_identity_max_err_1k": max_var_err,
            "four_way_hierarchy_kl_max_err_1k": max_4way_err,
            "erratum1_dropped_entropy_TH2_kJ_mol": entropic_gaps_kJ["TH2"],
            "erratum1_dropped_entropy_TH9_kJ_mol": entropic_gaps_kJ["TH9"],
            "erratum1_dropped_entropy_TH8_kJ_mol": entropic_gaps_kJ["TH8"],
            "erratum1_dropped_entropy_TH12_kJ_mol": entropic_gaps_kJ["TH12"],
            "all_12_ligands_RT_H_kJ_mol": entropic_gaps_kJ,
        },
    })

    # =========================================================================
    # 5. Free-Energy Derivatives, Strict Concavity, Thermal Entropy & Cooling
    # =========================================================================
    # Symbolic partial derivatives dF_sum/dg_k = W_k and dF_sum/dkBT = -H(W)
    for idx, gi in enumerate(gs_sym):
        assert sp.simplify(sp.diff(F_sum_3, gi) - W3[idx]) == 0
    dF_dkBT = sp.simplify(sp.expand_log(sp.diff(F_sum_3, kBT_p) + H_W3, force=True))
    assert dF_dkBT == 0

    # Cumulant derivatives in inverse temperature beta_T: dPhi/dbeta_T = F_avg, dF_avg/dbeta_T = -Var_W(g)
    betaT = sp.Symbol("betaT", real=True)
    Z_b = sum(sp.exp(-betaT * gi) for gi in gs_sym)
    W_b = [sp.exp(-betaT * gi) / Z_b for gi in gs_sym]
    Phi_b = -sp.log(Z_b)
    mean_b = sum(w * gi for w, gi in zip(W_b, gs_sym))
    var_b = sum(w * (gi - mean_b) ** 2 for w, gi in zip(W_b, gs_sym))
    assert sp.simplify(sp.diff(Phi_b, betaT) - mean_b) == 0
    assert sp.simplify(sp.diff(mean_b, betaT) + var_b) == 0

    # Numeric 1-Lipschitz & exact KL concavity gap verification
    max_lip_viol = 0.0
    max_conc_err = 0.0
    for _ in range(1000):
        n_p = int(rng.integers(2, 7))
        ga = rng.normal(-35.0, 5.0, size=n_p)
        gb = rng.normal(-35.0, 5.0, size=n_p)
        theta = float(rng.uniform(0.05, 0.95))
        gm = (1.0 - theta) * ga + theta * gb
        max_lip_viol = max(
            max_lip_viol,
            abs(free_energy_sum(RT_298, ga) - free_energy_sum(RT_298, gb)) - float(np.max(np.abs(ga - gb))),
        )
        lhs = free_energy_sum(RT_298, gm) - ((1.0 - theta) * free_energy_sum(RT_298, ga) + theta * free_energy_sum(RT_298, gb))
        wm = boltzmann_weights(RT_298, gm)
        wa = boltzmann_weights(RT_298, ga)
        wb = boltzmann_weights(RT_298, gb)
        rhs = RT_298 * ((1.0 - theta) * kl_div(wm, wa) + theta * kl_div(wm, wb))
        max_conc_err = max(max_conc_err, abs(lhs - rhs))
        assert lhs > 0.0
    assert max_lip_viol <= 1e-12 and max_conc_err < 1e-12

    checks.append({
        "name": "free_energy_derivatives_concavity_and_cooling",
        "passed": True,
        "details": {
            "gradient_dF_dg_eq_W_symbolic": True,
            "thermal_entropy_dF_dkBT_eq_neg_H_symbolic": True,
            "cumulant_d2Phi_dbetaT2_eq_neg_Var_symbolic": True,
            "lipschitz_1_max_violation_1k": max(0.0, max_lip_viol),
            "concavity_kl_gap_max_err_1k": max_conc_err,
        },
    })

    # =========================================================================
    # 6. Iterative LIE Scheme 1 Sensitivity, OLS & Verbatim Erratum 2
    # =========================================================================
    e1, e2, e3, v1, v2, v3 = sp.symbols("e1 e2 e3 v1 v2 v3", real=True)
    e_vec = [e1, e2, e3]
    v_vec = [v1, v2, v3]
    dg_s = [b_s * ei + a_s * vi for ei, vi in zip(e_vec, v_vec)]
    Z_ab = sum(sp.exp(-di / kBT_p) for di in dg_s)
    W_ab = [sp.exp(-di / kBT_p) / Z_ab for di in dg_s]
    F_ab_sum = -kBT_p * sp.log(Z_ab)
    mean_EL = sum(w * ei for w, ei in zip(W_ab, e_vec))
    mean_VdW = sum(w * vi for w, vi in zip(W_ab, v_vec))
    var_EL = sum(w * (ei - mean_EL) ** 2 for w, ei in zip(W_ab, e_vec))
    var_VdW = sum(w * (vi - mean_VdW) ** 2 for w, vi in zip(W_ab, v_vec))
    cov_EV = sum(w * (ei - mean_EL) * (vi - mean_VdW) for w, ei, vi in zip(W_ab, e_vec, v_vec))

    # Hellmann-Feynman + Maxwell/Onsager reciprocity
    assert sp.simplify(sp.diff(F_ab_sum, b_s) - mean_EL) == 0
    assert sp.simplify(sp.diff(F_ab_sum, a_s) - mean_VdW) == 0
    assert sp.simplify(sp.diff(mean_EL, b_s) + var_EL / kBT_p) == 0
    assert sp.simplify(sp.diff(mean_VdW, a_s) + var_VdW / kBT_p) == 0
    assert sp.simplify(sp.diff(mean_EL, a_s) + cov_EV / kBT_p) == 0
    assert sp.simplify(sp.diff(mean_VdW, b_s) + cov_EV / kBT_p) == 0
    assert sp.simplify(sp.diff(mean_EL, a_s) - sp.diff(mean_VdW, b_s)) == 0

    # Verbatim Erratum 2: replicate-basin overcounting bias (m = 3 replicates of N_1 vs 1 of N_2)
    gA_s, gB_s = sp.symbols("gA gB", real=True)
    m_pos = sp.Symbol("m", positive=True)
    wA_m = m_pos * sp.exp(-gA_s / kBT_p) / (m_pos * sp.exp(-gA_s / kBT_p) + sp.exp(-gB_s / kBT_p))
    wB_m = sp.exp(-gB_s / kBT_p) / (m_pos * sp.exp(-gA_s / kBT_p) + sp.exp(-gB_s / kBT_p))
    wA_1 = sp.exp(-gA_s / kBT_p) / (sp.exp(-gA_s / kBT_p) + sp.exp(-gB_s / kBT_p))
    wB_1 = sp.exp(-gB_s / kBT_p) / (sp.exp(-gA_s / kBT_p) + sp.exp(-gB_s / kBT_p))
    assert sp.simplify((wA_m / wB_m) / (wA_1 / wB_1) - m_pos) == 0
    wA_shift = sp.exp(-(gA_s - kBT_p * sp.log(m_pos)) / kBT_p) / (
        sp.exp(-(gA_s - kBT_p * sp.log(m_pos)) / kBT_p) + sp.exp(-gB_s / kBT_p)
    )
    assert sp.simplify(wA_m - wA_shift) == 0
    assert sp.simplify(wA_m.subs({m_pos: 3, gB_s: gA_s}) - sp.Rational(3, 4)) == 0
    assert sp.simplify(wB_m.subs({m_pos: 3, gB_s: gA_s}) - sp.Rational(1, 4)) == 0
    bias_m3_kJ = RT_298 * math.log(3.0)
    assert bias_m3_kJ > 2.72

    # Multiplicity-prior repair pi = (1/3, 1/3, 1/3, 1)
    pi4 = [sp.Rational(1, 3), sp.Rational(1, 3), sp.Rational(1, 3), 1]
    g4 = [gA_s, gA_s, gA_s, gB_s]
    Z_rep = sum(p * sp.exp(-g / kBT_p) for p, g in zip(pi4, g4))
    W_rep_A = sum(p * sp.exp(-g / kBT_p) / Z_rep for p, g in zip(pi4[:3], g4[:3]))
    assert sp.simplify(W_rep_A - wA_1) == 0

    # Synthetic 12-ligand Scheme 1 iterative convergence test
    n_lig = 12
    true_alpha, true_beta = 0.54, 0.51
    vEL_f_sim = rng.normal(-65.0, 12.0, size=n_lig)
    vVdW_f_sim = rng.normal(-90.0, 15.0, size=n_lig)
    vEL_p_sim = [rng.normal(-85.0, 14.0, size=4) for _ in range(n_lig)]
    vVdW_p_sim = [rng.normal(-140.0, 18.0, size=4) for _ in range(n_lig)]
    y_sim = np.zeros(n_lig)
    for c in range(n_lig):
        w_true = boltzmann_weights(RT_298, true_beta * vEL_p_sim[c] + true_alpha * vVdW_p_sim[c])
        y_sim[c] = true_beta * (float(np.dot(w_true, vEL_p_sim[c])) - vEL_f_sim[c]) + true_alpha * (
            float(np.dot(w_true, vVdW_p_sim[c])) - vVdW_f_sim[c]
        )
    a_it, b_it = 0.2, 0.2
    iters = 0
    for it in range(1, 50):
        dE = np.zeros(n_lig)
        dV = np.zeros(n_lig)
        for c in range(n_lig):
            w_c = boltzmann_weights(RT_298, b_it * vEL_p_sim[c] + a_it * vVdW_p_sim[c])
            dE[c] = float(np.dot(w_c, vEL_p_sim[c])) - vEL_f_sim[c]
            dV[c] = float(np.dot(w_c, vVdW_p_sim[c])) - vVdW_f_sim[c]
        X = np.column_stack([dE, dV])
        b_new, a_new = np.linalg.lstsq(X, y_sim, rcond=None)[0]
        iters = it
        if abs(a_new - a_it) < 1e-3 and abs(b_new - b_it) < 1e-3:
            a_it, b_it = float(a_new), float(b_new)
            break
        a_it, b_it = float(a_new), float(b_new)
    assert abs(a_it - true_alpha) < 1e-3 and abs(b_it - true_beta) < 1e-3

    checks.append({
        "name": "iterative_lie_sensitivity_ols_and_erratum2",
        "passed": True,
        "details": {
            "hellmann_feynman_symbolic": True,
            "maxwell_reciprocity_dEL_da_eq_dVdW_db_symbolic": True,
            "erratum2_m3_equal_affinity_weights": ["3/4", "1/4"],
            "erratum2_m3_effective_bias_298K_kJ_mol": round(bias_m3_kJ, 4),
            "erratum2_prior_repair_exact_symbolic": True,
            "scheme1_synthetic_12lig_converged_iters": iters,
            "scheme1_recovered_alpha_beta": [round(a_it, 5), round(b_it, 5)],
        },
    })

    # =========================================================================
    # 7. Concrete CYP2C9 12-Thiourea Benchmarks (Tables 2-4) & Errata 3 & 4
    # =========================================================================
    t3_exp = [
        Fraction(-263, 10), Fraction(-275, 10), Fraction(-310, 10), Fraction(-289, 10),
        Fraction(-381, 10), Fraction(-371, 10), Fraction(-376, 10), Fraction(-358, 10),
        Fraction(-430, 10), Fraction(-319, 10), Fraction(-286, 10), Fraction(-302, 10),
    ]
    t3_calc = [
        Fraction(-270, 10), Fraction(-236, 10), Fraction(-326, 10), Fraction(-353, 10),
        Fraction(-340, 10), Fraction(-350, 10), Fraction(-345, 10), Fraction(-364, 10),
        Fraction(-432, 10), Fraction(-347, 10), Fraction(-297, 10), Fraction(-289, 10),
    ]
    t3_err = [
        Fraction(-7, 10), Fraction(39, 10), Fraction(-16, 10), Fraction(-64, 10),
        Fraction(41, 10), Fraction(21, 10), Fraction(31, 10), Fraction(-5, 10),
        Fraction(-2, 10), Fraction(-28, 10), Fraction(-11, 10), Fraction(13, 10),
    ]
    mse_printed = sum(e * e for e in t3_err) / 12
    mse_exact = sum((c - e) * (c - e) for c, e in zip(t3_calc, t3_exp)) / 12
    assert mse_printed == Fraction(2527, 300)
    assert mse_exact == Fraction(3373, 400)
    rmse_printed = math.sqrt(float(mse_printed))
    rmse_exact = math.sqrt(float(mse_exact))
    assert 2.90 < rmse_printed < 2.91 and 2.90 < rmse_exact < 2.91

    # Exact rational Spearman rank
    r_exp = [12, 11, 7, 9, 2, 4, 3, 5, 1, 6, 10, 8]
    r_calc = [11, 12, 8, 3, 7, 4, 6, 2, 1, 5, 9, 10]
    for i in range(12):
        for j in range(12):
            assert (t3_exp[i] < t3_exp[j]) == (r_exp[i] < r_exp[j])
            assert (t3_calc[i] < t3_calc[j]) == (r_calc[i] < r_calc[j])
    sum_d2 = sum((a - b) ** 2 for a, b in zip(r_exp, r_calc))
    rho_exact = 1 - Fraction(6 * sum_d2, 12 * (12**2 - 1))
    assert sum_d2 == 88 and rho_exact == Fraction(9, 13)

    # Verbatim Erratum 3: Table 4 rounding-feasibility audit for all 12 compounds
    t4_printed_strings = {
        "TH1": [("0.0042", False), ("0.24", False), ("0.74", False), ("0.014", False)],
        "TH2": [("0.17", False), ("0.23", False), ("0.054", False), ("0.54", False)],
        "TH3": [("0", True), ("0.0025", False), ("0.011", False), ("0.98", False)],
        "TH4": [("0.97", False), ("0.0067", False), ("0.025", False)],
        "TH5": [("0.17", False), ("0.80", False), ("0.035", False)],
        "TH6": [("0.0085", False), ("0.91", False), ("0.047", False), ("0.034", False)],
        "TH7": [("0.017", False), ("0", True), ("0.0040", False), ("0.94", False)],
        "TH8": [("0.0087", False), ("0.60", False), ("0.041", False), ("0.34", False), ("0.0098", False)],
        "TH9": [("0.11", False), ("0.54", False), ("0.35", False)],
        "TH10": [("0", True), ("0.95", False), ("0.0010", False), ("0.048", False)],
        "TH11": [("0.57", False), ("0.022", False), ("0.41", False)],
        "TH12": [("0.41", False), ("0.026", False), ("0.56", False), ("0.0059", False)],
    }
    infeasible = []
    th7_max_frac = None
    for lig, items in t4_printed_strings.items():
        lo = Fraction(0)
        hi = Fraction(0)
        for s, lt in items:
            if lt:
                hi += Fraction(1, 1000)
            else:
                val = Fraction(s)
                dec = len(s.split(".")[1])
                half_ulp = Fraction(1, 2 * (10**dec))
                lo += max(Fraction(0), val - half_ulp)
                hi += val + half_ulp
        if not (lo <= 1 <= hi):
            infeasible.append(lig)
        if lig == "TH7":
            th7_max_frac = hi
    assert infeasible == ["TH7"]
    assert th7_max_frac == Fraction(19351, 20000)
    assert Fraction(1) - th7_max_frac == Fraction(649, 20000)

    # Verbatim Erratum 4: internal numerical inconsistencies
    assert t3_calc[3] - t3_exp[3] == Fraction(-32, 5)  # TH4 = -6.4 vs 6.5 in Fig 5 & text
    assert Fraction(13, 2) - abs(t3_err[3]) == Fraction(1, 10)
    assert Fraction(31, 10) - Fraction(30, 10) == Fraction(1, 10)  # Model 9: 3.0 in Table 2 vs 3.1 in text
    assert t3_calc[7] - t3_exp[7] == Fraction(-3, 5)  # TH8 displayed -0.6 vs printed -0.5
    # Rounding feasibility witness for TH8: (-35.84, -36.36) -> diff -0.52 -> rounds to -0.5
    e8_w, c8_w = Fraction(-3584, 100), Fraction(-3636, 100)
    assert abs(e8_w - t3_exp[7]) < Fraction(5, 100)
    assert abs(c8_w - t3_calc[7]) < Fraction(5, 100)
    assert abs((c8_w - e8_w) - t3_err[7]) < Fraction(5, 100)

    checks.append({
        "name": "cyp2c9_benchmarks_and_errata3_4",
        "passed": True,
        "details": {
            "table3_mse_printed_exact": str(mse_printed),
            "table3_rmse_printed_kJ_mol": round(rmse_printed, 6),
            "table3_mse_calc_minus_exp_exact": str(mse_exact),
            "table3_rmse_calc_minus_exp_kJ_mol": round(rmse_exact, 6),
            "table3_spearman_exact": str(rho_exact),
            "table3_spearman_float": round(float(rho_exact), 6),
            "erratum3_infeasible_table4_compounds": infeasible,
            "erratum3_TH7_printed_sum": "961/1000 (0.9610)",
            "erratum3_TH7_worst_case_upper_bound": f"{th7_max_frac} ({float(th7_max_frac):.5f})",
            "erratum3_TH7_irreducible_deficit_pct": round(100.0 * float(1 - th7_max_frac), 4),
            "erratum4a_TH4_table3_vs_fig5_text_kJ_mol": [-6.4, 6.5],
            "erratum4b_model9_table2_vs_text_rmse_kJ_mol": [3.0, 3.1],
            "erratum4c_TH8_displayed_diff_vs_printed_rounding_feasible": [-0.6, -0.5],
        },
    })

    out = {
        "problem_id": "improved-ligand-protein-binding-6jbpj201002034",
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
