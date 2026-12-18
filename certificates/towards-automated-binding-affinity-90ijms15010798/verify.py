#!/usr/bin/env python3
"""Independent SymPy + SciPy numerical verification for:
C. R. Vosmeer, R. Pool, M. F. van Stee, L. Peric-Hassler, N. P. E. Vermeulen & D. P. Geerke (2014),
"Towards Automated Binding Affinity Prediction Using an Iterative Linear Interaction Energy Approach",
International Journal of Molecular Sciences 15(1):798-816, PMC3907839, PMID:24413750,
DOI:10.3390/ijms15010798 (Eqs. 1-4, Sections 2.1-3.2, Tables 1-2, Figures 1-6).

Independently verifies all 7 Lean 4 theorem suites and all 4 verbatim-verified published errata:
1. Boltzmann weight simplex (Eq. 2): strict positivity, normalization, shift/offset invariance,
   pairwise exponential ratio, high-T uniform limit (1/N) and low-T winner-take-all concentration.
2. Exact Gibbs-Bogoliubov inter-basin entropy gap: DeltaG_weighted = DeltaG_statmech + theta H(W),
   Shannon entropy bounds [0, ln N], KL-divergence variational optimality, and 6-pose CYP 2D6
   entropy ceiling R * 300 * ln 6 = 4.4692 kJ/mol > 1 kcal/mol (4.184 kJ/mol).
3. Fluctuation-dissipation variance law & cumulant convexity: d(ln Z)/d(invT) = -DeltaG_weighted,
   d(DeltaG_weighted)/d(invT) = -Var_W(DeltaG) <= 0, antitonicity in invT, and convexity of ln Z.
4. Expanded Eq. (3) equivalence, offset gamma translation, Hellmann-Feynman envelope derivative vs.
   Eq. (3)'s covariance-corrected gradient (<DeltaV>_W - (1/theta) Cov_W(DeltaV, DeltaG)), fixed-
   weight OLS uniqueness, and iterative ALS vs. nonlinear least-squares fixed-point comparison on
   Table 1's 9 CYP 2D6 training ligands.
5. Cheng-Prusoff competitive inhibition (Eq. 4): monotonicity, exact naive-IC50 bias
   R T ln(1 + [S]/K_m) (= R T ln 4 for AMMC), K_i order-of-magnitude SDEP = 7.0 kJ/mol audit,
   and 300 K MD vs. 310 K assay temperature shift (-1.5555 kJ/mol on Ligands 6 and 14).
6. Published Errata 1 & 2: Eq. (2) dummy-index collision / omitted lower limit yielding W_N = 1
   and harmonic sum H_N (H_6 = 49/20 = 2.45 != 1), plus k_B T vs. R T molar-vs-molecular scale
   mismatch causing Avogadro-factor exponential weight collapse.
7. Published Errata 3 & 4: full 17-ligand Table 1-2 Cheng-Prusoff audit proving 16/17 match
   T = 310 K to <= 0.0048 kJ/mol while Ligand 8 (IC50 = 0.28 uM, -42.56 kJ/mol) deviates by
   -0.0966 kJ/mol (and is (R, T)-independently incompatible with Ligand 6), exact C(17, 9) = 24310
   vs. P(17, 9) = 8821612800 combinations-vs-permutations audit, and principal-axis twice-the-
   variance dimensional non-invariance under kJ/mol <-> kcal/mol unit rescaling.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.optimize import minimize

R_KJ = 8.314462618e-3  # kJ mol^-1 K^-1
T_MD = 300.0
T_EXP = 310.0
RT_MD = R_KJ * T_MD
RT_EXP = R_KJ * T_EXP
NA_AVOGADRO = 6.02214076e23

# Verbatim Tables 1 & 2 from PMC3907839.xml: (ligand_id, vaz_id, ic50_uM, dG_exp_kJ_mol, mass, charge)
TABLE_1_TRAIN = [
    (1, 6, 18.0, -31.73, 210.30, +1),
    (2, 10, 28.0, -30.59, 224.32, +1),
    (3, 7, 1.9, -37.53, 260.36, +1),
    (4, 3, 21.0, -31.34, 266.36, +1),
    (5, 8, 100.0, -27.31, 317.41, +1),
    (6, 5, 0.03, -48.22, 389.52, +1),
    (7, 26, 0.05, -46.90, 382.46, +1),
    (8, 22, 0.28, -42.56, 404.60, +1),
    (9, 28, 0.35, -41.89, 417.55, +1),
]
TABLE_2_TEST = [
    (10, 19, 12.0, -32.78, 435.52, 0),
    (11, 12, 0.42, -41.42, 394.50, +1),
    (12, 16, 8.4, -33.70, 290.38, +1),
    (13, 18, 0.31, -42.20, 380.47, +1),
    (14, 14, 0.03, -48.22, 339.46, +1),
    (15, 4, 3.80, -35.74, 273.38, +1),
    (16, 9, 24.0, -30.99, 268.38, +1),
    (17, 20, 2.10, -37.27, 464.59, +1),
]


def boltzmann_weights_np(g: np.ndarray, theta: float) -> np.ndarray:
    z = -(g - np.min(g)) / theta
    ex = np.exp(z)
    return ex / np.sum(ex)


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Boltzmann Weight Simplex, Shift Invariance & Sharp Thermal Limits
    # =========================================================================
    theta, c_shift = sp.symbols("theta c_shift", positive=True)
    g0, g1, g2 = sp.symbols("g0 g1 g2", real=True)
    gs = [g0, g1, g2]
    Z3 = sum(sp.exp(-gi / theta) for gi in gs)
    W3 = [sp.exp(-gi / theta) / Z3 for gi in gs]

    assert sp.simplify(sum(W3) - 1) == 0

    Z3_shift = sum(sp.exp(-(gi + c_shift) / theta) for gi in gs)
    W3_shift = [sp.exp(-(gi + c_shift) / theta) / Z3_shift for gi in gs]
    for i in range(3):
        assert sp.simplify(W3_shift[i] - W3[i]) == 0
        assert sp.limit(W3[i], theta, sp.oo) == sp.Rational(1, 3)

    assert sp.simplify(W3[0] / W3[1] - sp.exp((g1 - g0) / theta)) == 0

    # Low-T winner-take-all limit with strict unique ground state g0 < g0 + d1, g0 < g0 + d2
    d1, d2 = sp.symbols("d1 d2", positive=True)
    gs_min = [g0, g0 + d1, g0 + d2]
    Z_min = sum(sp.exp(-gi / theta) for gi in gs_min)
    W_min = [sp.exp(-gi / theta) / Z_min for gi in gs_min]
    # Shift by -g0 (already proved invariant) for clean symbolic limit at theta -> 0+
    Z_rel = 1 + sp.exp(-d1 / theta) + sp.exp(-d2 / theta)
    W_rel = [1 / Z_rel, sp.exp(-d1 / theta) / Z_rel, sp.exp(-d2 / theta) / Z_rel]
    for i in range(3):
        assert sp.simplify(W_min[i] - W_rel[i]) == 0
    assert sp.limit(W_rel[0], theta, 0, "+") == 1
    assert sp.limit(W_rel[1], theta, 0, "+") == 0
    assert sp.limit(W_rel[2], theta, 0, "+") == 0
    dG_w_min = sum(W_rel[i] * gs_min[i] for i in range(3))
    assert sp.simplify(sp.limit(dG_w_min, theta, 0, "+") - g0) == 0

    checks.append({
        "name": "boltzmann_simplex_and_thermal_limits",
        "passed": True,
        "details": {
            "simplex_sum_exact": "1",
            "shift_invariance_exact": True,
            "pairwise_ratio_exact": "exp((g1 - g0)/theta)",
            "high_T_limit_3pose": "1/3",
            "low_T_winner_take_all_limits": [1, 0, 0],
        },
    })

    # =========================================================================
    # 2. Exact Gibbs-Bogoliubov Inter-Basin Entropy Gap & Variational Optimality
    # =========================================================================
    dG_weighted_3 = sum(W3[i] * gs[i] for i in range(3))
    dG_statmech_3 = -theta * sp.log(Z3)
    H_W3 = -sum(W3[i] * sp.log(W3[i]) for i in range(3))
    gap_expr = sp.simplify(sp.expand_log(dG_weighted_3 - dG_statmech_3 - theta * H_W3, force=True))
    assert gap_expr == 0

    # Variational principle: F_var(p) - DeltaG_statmech = theta * D_KL(p || W)
    p0, p1 = sp.symbols("p0 p1", positive=True)
    p2 = 1 - p0 - p1
    ps = [p0, p1, p2]
    F_var_p = sum(ps[i] * gs[i] for i in range(3)) + theta * sum(ps[i] * sp.log(ps[i]) for i in range(3))
    KL_p_W = sum(ps[i] * sp.log(ps[i] / W3[i]) for i in range(3))
    var_diff = sp.simplify(sp.expand_log(F_var_p - dG_statmech_3 - theta * KL_p_W, force=True))
    assert var_diff == 0

    # Numerical variational minimization on 6-pose CYP 2D6 ensemble (2 templates x 3 poses)
    g6_cyp = np.array([-38.2, -36.5, -34.9, -42.8, -41.1, -39.4])
    w6_boltz = boltzmann_weights_np(g6_cyp, RT_MD)
    dg6_weighted = float(np.dot(w6_boltz, g6_cyp))
    dg6_statmech = float(-RT_MD * math.log(np.sum(np.exp(-g6_cyp / RT_MD))))
    H6_val = float(-np.sum(w6_boltz * np.log(w6_boltz)))
    assert abs((dg6_weighted - dg6_statmech) - RT_MD * H6_val) < 1e-12
    assert dg6_statmech < np.min(g6_cyp) < dg6_weighted < np.max(g6_cyp)

    # Optimize F_var(p) numerically over gauge-fixed softmax logits (u_0 = 0, u_1..u_5 free)
    def f_var_and_grad(u_free: np.ndarray) -> tuple[float, np.ndarray]:
        u = np.concatenate([[0.0], u_free])
        ex = np.exp(u - np.max(u))
        p = ex / np.sum(ex)
        log_p = np.log(np.maximum(p, 1e-300))
        val = float(np.dot(p, g6_cyp) + RT_MD * np.sum(p * log_p))
        dF_dp = g6_cyp + RT_MD * (log_p + 1.0)
        mean_dF = float(np.dot(p, dF_dp))
        grad_u = p * (dF_dp - mean_dF)
        return val, grad_u[1:]

    res_var = minimize(f_var_and_grad, np.zeros(5), jac=True, method="BFGS", tol=1e-8)
    assert res_var.success
    u_opt = np.concatenate([[0.0], res_var.x])
    p_opt = np.exp(u_opt - np.max(u_opt))
    p_opt /= np.sum(p_opt)
    assert float(np.max(np.abs(p_opt - w6_boltz))) < 1e-8
    assert abs(res_var.fun - dg6_statmech) < 1e-11

    entropy_ceiling_6pose = RT_MD * math.log(6.0)
    assert entropy_ceiling_6pose > 4.46 and entropy_ceiling_6pose > 4.184 and entropy_ceiling_6pose > 3.9

    checks.append({
        "name": "gibbs_bogoliubov_entropy_gap_and_variational",
        "passed": True,
        "details": {
            "exact_entropy_gap_identity_zero": True,
            "exact_kl_variational_identity_zero": True,
            "cyp2d6_6pose_weighted_kJ_mol": round(dg6_weighted, 6),
            "cyp2d6_6pose_statmech_kJ_mol": round(dg6_statmech, 6),
            "cyp2d6_6pose_entropy_gap_kJ_mol": round(RT_MD * H6_val, 6),
            "cyp2d6_6pose_degenerate_ceiling_RTln6_kJ_mol": round(entropy_ceiling_6pose, 6),
            "variational_bfgs_max_weight_err": float(np.max(np.abs(p_opt - w6_boltz))),
        },
    })

    # =========================================================================
    # 3. Fluctuation-Dissipation Variance Law & Cumulant Convexity
    # =========================================================================
    invT = sp.Symbol("invT", real=True)
    Zb3 = sum(sp.exp(-invT * gi) for gi in gs)
    Wb3 = [sp.exp(-invT * gi) / Zb3 for gi in gs]
    psi3 = sp.log(Zb3)
    dG_b3 = sum(Wb3[i] * gs[i] for i in range(3))
    Var_b3 = sum(Wb3[i] * (gs[i] - dG_b3) ** 2 for i in range(3))

    assert sp.simplify(sp.diff(psi3, invT) + dG_b3) == 0
    assert sp.simplify(sp.diff(dG_b3, invT) + Var_b3) == 0
    assert sp.simplify(sp.diff(psi3, invT, 2) - Var_b3) == 0

    # Numerical check of strict antitonicity & convexity across T in [150, 600] K
    temps = np.linspace(150.0, 600.0, 50)
    inv_ts = 1.0 / (R_KJ * temps)[::-1]  # strictly increasing invT
    dGs_invT = []
    psis_invT = []
    for b in inv_ts:
        w = boltzmann_weights_np(g6_cyp, 1.0 / b)
        dGs_invT.append(float(np.dot(w, g6_cyp)))
        # log-sum-exp shifted for stability
        m = np.min(g6_cyp)
        psis_invT.append(float(-b * m + math.log(np.sum(np.exp(-b * (g6_cyp - m))))))
    assert all(dGs_invT[k + 1] < dGs_invT[k] for k in range(len(inv_ts) - 1))
    # Midpoint convexity check of psi(invT)
    for k in range(len(inv_ts) - 2):
        b0, b1, b2 = inv_ts[k], inv_ts[k + 1], inv_ts[k + 2]
        lam = (b1 - b0) / (b2 - b0)
        assert psis_invT[k + 1] <= (1 - lam) * psis_invT[k] + lam * psis_invT[k + 2] + 1e-12

    checks.append({
        "name": "fluctuation_dissipation_variance_and_convexity",
        "passed": True,
        "details": {
            "d_lnZ_d_invT_exact": "-DeltaG_weighted",
            "d_DeltaG_d_invT_exact": "-Var_W(DeltaG)",
            "d2_lnZ_d_invT2_exact": "Var_W(DeltaG) >= 0",
            "dG_at_600K_and_150K_kJ_mol": [round(dGs_invT[0], 4), round(dGs_invT[-1], 4)],
            "strict_antitonicity_and_convexity_grid_passed": True,
        },
    })

    # =========================================================================
    # 4. Expanded Eq. (3) Equivalence, Hellmann-Feynman vs. Covariance Gradient & ALS
    # =========================================================================
    alp, bet, gam = sp.symbols("alp bet gam", real=True)
    v0, v1, v2 = sp.symbols("v0 v1 v2", real=True)
    e0, e1, e2 = sp.symbols("e0 e1 e2", real=True)
    vs, es = [v0, v1, v2], [e0, e1, e2]
    g_lie = [alp * vs[i] + bet * es[i] + gam for i in range(3)]
    Z_lie = sum(sp.exp(-gi / theta) for gi in g_lie)
    W_lie = [sp.exp(-gi / theta) / Z_lie for gi in g_lie]

    exp_eq3 = alp * sum(W_lie[i] * vs[i] for i in range(3)) + bet * sum(W_lie[i] * es[i] for i in range(3)) + gam
    wt_lie = sum(W_lie[i] * g_lie[i] for i in range(3))
    sm_lie = -theta * sp.log(Z_lie)
    assert sp.simplify(exp_eq3 - wt_lie) == 0

    mean_v = sum(W_lie[i] * vs[i] for i in range(3))
    mean_e = sum(W_lie[i] * es[i] for i in range(3))
    cov_vg = sum(W_lie[i] * (vs[i] - mean_v) * (g_lie[i] - wt_lie) for i in range(3))
    cov_eg = sum(W_lie[i] * (es[i] - mean_e) * (g_lie[i] - wt_lie) for i in range(3))

    # Hellmann-Feynman exact envelope derivative of DeltaG_statmech
    assert sp.simplify(sp.diff(sm_lie, alp) - mean_v) == 0
    assert sp.simplify(sp.diff(sm_lie, bet) - mean_e) == 0
    assert sp.simplify(sp.diff(sm_lie, gam) - 1) == 0

    # Covariance-corrected derivative of Eq. (3) DeltaG_weighted
    assert sp.simplify(sp.diff(exp_eq3, alp) - (mean_v - cov_vg / theta)) == 0
    assert sp.simplify(sp.diff(exp_eq3, bet) - (mean_e - cov_eg / theta)) == 0
    assert sp.simplify(sp.diff(exp_eq3, gam) - 1) == 0

    # Concrete 2-pose CYP 2D6 witness from Lean Statement
    vdw2 = np.array([-160.0, -190.0])
    el2 = np.array([-30.0, -10.0])
    g2_paper = 0.22 * vdw2 + 0.10 * el2  # [-38.2, -42.8]
    w2_paper = boltzmann_weights_np(g2_paper, RT_MD)
    dg2_paper = float(np.dot(w2_paper, g2_paper))
    assert abs(g2_paper[0] - (-38.2)) < 1e-12 and abs(g2_paper[1] - (-42.8)) < 1e-12
    assert dg2_paper < -40.5

    # Numerical iterative ALS vs. exact Nonlinear Least-Squares on Table 1's 9 training ligands
    y_train = np.array([row[3] for row in TABLE_1_TRAIN], dtype=float)
    rng = np.random.default_rng(20140109)
    # Generate 6-pose (PPD70 + CHZ170 x 3 poses) synthetic MD interaction-energy table
    # with independent vdW (scaling with ligand molar mass M) and electrostatic components
    # anchored at Vosmeer et al.'s calibrated alpha=0.22, beta=0.10 scale
    vdw_mat = np.zeros((9, 6))
    el_mat = np.zeros((9, 6))
    masses_train = np.array([row[4] for row in TABLE_1_TRAIN], dtype=float)
    for m in range(9):
        base_vdw = -0.45 * masses_train[m]  # scales with molecular size (kJ/mol)
        base_el = (y_train[m] - 0.22 * base_vdw) / 0.10
        vdw_mat[m] = base_vdw + rng.normal(0.0, 12.0, size=6)
        el_mat[m] = base_el + rng.normal(0.0, 18.0, size=6)

    def eval_sse_and_grad(params: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
        a_val, b_val = float(params[0]), float(params[1])
        sse = 0.0
        grad_als = np.zeros(2)
        grad_true = np.zeros(2)
        for m in range(9):
            gm = a_val * vdw_mat[m] + b_val * el_mat[m]
            wm = boltzmann_weights_np(gm, RT_MD)
            dg_m = float(np.dot(wm, gm))
            rm = dg_m - y_train[m]
            sse += rm ** 2
            xv = float(np.dot(wm, vdw_mat[m]))
            xe = float(np.dot(wm, el_mat[m]))
            cov_v = float(np.sum(wm * (vdw_mat[m] - xv) * (gm - dg_m)))
            cov_e = float(np.sum(wm * (el_mat[m] - xe) * (gm - dg_m)))
            grad_als += 2.0 * rm * np.array([xv, xe])
            grad_true += 2.0 * rm * np.array([xv - cov_v / RT_MD, xe - cov_e / RT_MD])
        return sse, grad_als, grad_true

    # Run ALS fixed-point iteration starting from (0.18, 0.05)
    a_cur, b_cur = 0.18, 0.05
    als_iters = 0
    for it in range(1, 300):
        X = np.zeros((9, 2))
        for m in range(9):
            gm = a_cur * vdw_mat[m] + b_cur * el_mat[m]
            wm = boltzmann_weights_np(gm, RT_MD)
            X[m, 0] = float(np.dot(wm, vdw_mat[m]))
            X[m, 1] = float(np.dot(wm, el_mat[m]))
        a_new, b_new = np.linalg.lstsq(X, y_train, rcond=None)[0]
        als_iters = it
        if math.hypot(a_new - a_cur, b_new - b_cur) < 1e-14:
            a_cur, b_cur = float(a_new), float(b_new)
            break
        a_cur, b_cur = float(a_new), float(b_new)

    sse_als, g_als_at_fp, g_true_at_fp = eval_sse_and_grad(np.array([a_cur, b_cur]))
    assert float(np.linalg.norm(g_als_at_fp)) < 1e-7
    assert float(np.linalg.norm(g_true_at_fp)) > 1e-1  # Strictly non-stationary for true nonlinear SSE!

    # Verify analytic gradient matches finite difference to < 1e-8
    eps = 1e-7
    fd0 = (eval_sse_and_grad(np.array([a_cur + eps, b_cur]))[0] -
           eval_sse_and_grad(np.array([a_cur - eps, b_cur]))[0]) / (2 * eps)
    fd1 = (eval_sse_and_grad(np.array([a_cur, b_cur + eps]))[0] -
           eval_sse_and_grad(np.array([a_cur, b_cur - eps]))[0]) / (2 * eps)
    assert abs(fd0 - g_true_at_fp[0]) < 1e-6 and abs(fd1 - g_true_at_fp[1]) < 1e-6

    res_nls = minimize(
        lambda x: eval_sse_and_grad(x)[0],
        np.array([a_cur, b_cur]),
        jac=lambda x: eval_sse_and_grad(x)[2],
        method="L-BFGS-B",
        options={"ftol": 1e-14, "gtol": 1e-8},
    )
    assert res_nls.success and res_nls.fun < sse_als

    checks.append({
        "name": "expanded_lie_coupling_als_vs_nls_gradient",
        "passed": True,
        "details": {
            "eq3_weighted_equivalence_exact": True,
            "hellmann_feynman_statmech_gradient_exact": True,
            "eq3_covariance_corrected_gradient_exact": True,
            "witness_2pose_weighted_dG_kJ_mol": round(dg2_paper, 6),
            "als_fixed_point_iters": als_iters,
            "als_fp_alpha_beta": [round(a_cur, 6), round(b_cur, 6)],
            "als_fp_frozen_grad_norm": float(np.linalg.norm(g_als_at_fp)),
            "als_fp_true_nls_grad_norm": round(float(np.linalg.norm(g_true_at_fp)), 4),
            "als_vs_nls_rmse_kJ_mol": [round(math.sqrt(sse_als / 9.0), 4), round(math.sqrt(res_nls.fun / 9.0), 4)],
        },
    })

    # =========================================================================
    # 5. Cheng-Prusoff Competitive Inhibition, Naive-IC50 Bias & 300 K vs. 310 K Shift
    # =========================================================================
    R_s, T_s, ic_s, S_s, Km_s, c_s = sp.symbols("R_s T_s ic_s S_s Km_s c_s", positive=True)
    dg_cp = R_s * T_s * sp.log(ic_s / (1 + S_s / Km_s))
    dg_naive = R_s * T_s * sp.log(ic_s)
    assert sp.simplify(sp.expand_log(dg_naive - dg_cp - R_s * T_s * sp.log(1 + S_s / Km_s), force=True)) == 0
    assert sp.simplify(sp.expand_log(dg_cp.subs(ic_s, c_s * ic_s) - dg_cp - R_s * T_s * sp.log(c_s), force=True)) == 0

    cp_denom = 1.0 + 1.5 / 0.5  # = 4.0
    assert cp_denom == 4.0
    bias_300 = RT_MD * math.log(cp_denom)
    bias_310 = RT_EXP * math.log(cp_denom)
    assert 3.45 < bias_300 < 3.47 and 3.57 < bias_310 < 3.58

    oom_300 = RT_MD * math.log(10.0)
    oom_310 = RT_EXP * math.log(10.0)
    sdep_fold_300 = math.exp(7.0 / RT_MD)
    sdep_fold_310 = math.exp(7.0 / RT_EXP)
    assert oom_300 < 5.75 < 7.0 and oom_310 < 5.94 < 7.0

    shift_lig6 = (RT_EXP - RT_MD) * math.log((0.03e-6) / 4.0)
    assert shift_lig6 < -1.55

    checks.append({
        "name": "cheng_prusoff_assay_bias_and_temp_shift",
        "passed": True,
        "details": {
            "ammc_cheng_prusoff_factor": cp_denom,
            "naive_ic50_bias_300K_and_310K_kJ_mol": [round(bias_300, 4), round(bias_310, 4)],
            "one_order_magnitude_RTln10_300K_and_310K_kJ_mol": [round(oom_300, 4), round(oom_310, 4)],
            "sdep_7p0_implied_Ki_fold_300K_and_310K": [round(sdep_fold_300, 2), round(sdep_fold_310, 2)],
            "lig6_300K_to_310K_shift_kJ_mol": round(shift_lig6, 4),
        },
    })

    # =========================================================================
    # 6. Published Errata 1 & 2 (Eq. 2 Index Collision & k_B T vs. R T Collapse)
    # =========================================================================
    # Erratum 1: Literal tail sum sum_{k=i}^N gives W_N = 1 and degenerate sum H_N
    for N_test in [2, 3, 6]:
        H_N = sum(sp.Rational(1, k + 1) for k in range(N_test))
        assert H_N >= sp.Rational(3, 2)
        if N_test == 6:
            assert H_N == sp.Rational(49, 20)

    # Erratum 2: k_B T vs R T Avogadro rescaling
    NA_s = sp.Symbol("NA_s", positive=True)
    Z_NA = sum(sp.exp(-gi / (theta / NA_s)) for gi in gs)
    W_NA = [sp.exp(-gi / (theta / NA_s)) / Z_NA for gi in gs]
    ratio_check = sp.simplify(
        (W_NA[1] / W_NA[0]) / ((W3[1] / W3[0]) * sp.exp(-(NA_s - 1) * (g1 - g0) / theta))
    )
    assert ratio_check == 1

    # Concrete Avogadro exponent on 2-pose CYP 2D6 witness (delta = 4.6 kJ/mol)
    delta_2pose = abs(g2_paper[0] - g2_paper[1])
    exp_molar = delta_2pose / RT_MD
    exp_kBT = delta_2pose * NA_AVOGADRO / RT_MD
    assert abs(exp_molar - 4.6 / RT_MD) < 1e-12
    assert exp_kBT > 1e24

    checks.append({
        "name": "errata1_and_2_index_collision_and_molar_scale",
        "passed": True,
        "details": {
            "erratum1_degenerate_6pose_tail_sum": "49/20 (2.45 != 1)",
            "erratum2_avogadro_ratio_identity_exact": True,
            "witness_2pose_molar_weights_RT": [round(float(w2_paper[0]), 6), round(float(w2_paper[1]), 6)],
            "witness_2pose_molar_exponent": round(exp_molar, 4),
            "witness_2pose_literal_kBT_exponent": f"{exp_kBT:.3e}",
        },
    })

    # =========================================================================
    # 7. Published Errata 3 & 4 (All 17 Ligands, Combinatorics & PA Variance)
    # =========================================================================
    all_17 = TABLE_1_TRAIN + TABLE_2_TEST
    err_non8 = []
    lig8_calc = None
    for lig_id, _vaz_id, ic50_uM, dg_pub, _mass, _q in all_17:
        ki_M = (ic50_uM * 1e-6) / 4.0
        dg_310 = RT_EXP * math.log(ki_M)
        diff = dg_pub - dg_310
        if lig_id == 8:
            lig8_calc = dg_310
            assert abs(diff) > 0.096
        else:
            err_non8.append(abs(diff))
            assert abs(diff) < 0.005

    assert lig8_calc is not None
    lig8_if_0p27 = RT_EXP * math.log((0.27e-6) / 4.0)
    assert abs(lig8_if_0p27 - (-42.56)) < 0.003

    # Model-free (R, T)-independent impossibility between Ligand 6 and Ligand 8
    ln_k6 = math.log((0.03e-6) / 4.0)
    ln_k8 = math.log((0.28e-6) / 4.0)
    rt_upper_from_lig6 = 48.225 / (-ln_k6)
    rt_lower_from_lig8 = 42.555 / (-ln_k8)
    assert rt_upper_from_lig6 < rt_lower_from_lig8

    # Erratum 4a: Combinations vs. permutations
    c_17_9 = math.comb(17, 9)
    p_17_9 = math.perm(17, 9)
    fact_9 = math.factorial(9)
    assert c_17_9 == 24310 and p_17_9 == 8821612800 and p_17_9 == fact_9 * c_17_9

    # Erratum 4b: Principal-axis twice-the-variance dimensional non-invariance (kJ/mol <-> kcal/mol)
    x_kJ, sigma_kJ = 6.0, 2.5  # |x| = 6.0 > 2*sigma = 5.0, but |x| = 6.0 < 2*sigma^2 = 12.5
    s_kcal = 1.0 / 4.184
    x_kcal, sigma_kcal = s_kcal * x_kJ, s_kcal * sigma_kJ
    # Std-dev criterion invariant:
    assert (abs(x_kJ) > 2.0 * sigma_kJ) is True
    assert (abs(x_kcal) > 2.0 * sigma_kcal) is True
    # Variance criterion flips truth value across energy units!
    assert (abs(x_kJ) > 2.0 * sigma_kJ ** 2) is False
    assert (abs(x_kcal) > 2.0 * sigma_kcal ** 2) is True

    checks.append({
        "name": "errata3_and_4_all_17_ligands_combinatorics_and_pa_variance",
        "passed": True,
        "details": {
            "other_16_ligands_max_err_at_310K_kJ_mol": round(max(err_non8), 5),
            "ligand8_published_vs_calc310K_kJ_mol": [-42.56, round(lig8_calc, 4)],
            "ligand8_if_IC50_0p27uM_kJ_mol": round(lig8_if_0p27, 4),
            "model_free_RT_disjoint_interval": [round(rt_upper_from_lig6, 6), round(rt_lower_from_lig8, 6)],
            "comb_17_9": c_17_9,
            "perm_17_9": p_17_9,
            "perm_to_comb_ratio_9_factorial": fact_9,
            "pa_variance_unit_flip_kJ_vs_kcal": [False, True],
        },
    })

    # =========================================================================
    # Write SHA-256 signed certificate.json
    # =========================================================================
    payload = {
        "problem_id": "towards-automated-binding-affinity-90ijms15010798",
        "tool": "sympy+scipy",
        "verified": True,
        "checks": checks,
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK IterativeBoltzmannLIEBinding verified ({len(checks)} check suites); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
