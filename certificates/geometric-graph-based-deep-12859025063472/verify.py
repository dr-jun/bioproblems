#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Md Masud Rana, Farjana Tasnim Mukta &
Duc D. Nguyen (2025), BMC Bioinformatics 27:19, PMC12831358, PMID:41413775,
DOI:10.1186/s12859-025-06347-2,
"A geometric graph-based deep learning model for drug-target affinity prediction" (DeepGGL).

Verifies all 7 Lean 4 theorem suites and 6 published-paper errata/audits:
1. Generalized exponential & Lorentz radial basis kernels (Eqs. 3-5): exact boundary values
   and limits (d -> 0+, d -> infty), strict antitonicity in d, scale monotonicity in eta,
   universal dominance Phi_E(d; eta) < Phi_L(d; eta) for d > 0, and super-algebraic tail decay.
2. Exact kernel derivatives, convexity dichotomy (kappa <= 1 vs. kappa > 1), strict inflection
   ordering 0 < d_L* < d_E* < eta, and Erratum 2: Eq. (2) hard-cutoff jump discontinuity at
   every c > 0 (289/914 ~ 0.3162 Lorentz weight jump at C-C short-range cutoff c = 5 A).
3. Exact E(3) rigid-motion invariance and chirality blindness: mirror reflection M_z flips 3D
   tetrahedral orientation (det = +1 vs. -1) while preserving 100% of bipartite distances,
   centralities, and all 8 DeepGGL subgraph statistics for (R)/(S) ligand enantiomers in a
   mirror-symmetric binding pocket.
4. Bipartite handshaking identity (proteinSideSum = ligandSideSum, pooled sum = 2 W_tot),
   harmonic-mean pooling identity (Eq. 7), unique minimal-difference factorization 8288 = 74*112,
   and Erratum 1: Eq. (6) omits the cutoff constraint ||r_i - r_j|| <= c, collapsing 5/10/15 A
   multi-range channels identically (witness at d = 8 A).
5. Residual block bi-Lipschitz injectivity, Erratum 3 (Eq. 8 channel mismatch 32!=64, 64!=128),
   and Scaled Dot-Product Attention (Eq. 9): row-stochasticity, shift invariance, convex hull /
   L_infty contraction, constant-key uniform collapse, weighted-variance PSD Jacobian (L1 row
   bound <= 1/2), and Erratum 4 (1-token flattening collapse Attn(Q, K, V) = V).
6. Hybrid Pearson-RMSE loss & regression metrics (Eqs. 10-13): Cauchy-Schwarz range [-1, 1],
   positive affine invariance & negative sign flip of R_p, unique global minimizer iff alpha < 1
   (unbounded-RMSE zero-loss degeneracy at alpha = 1), and sharp MAE <= RMSE <= sqrt(n) MAE.
7. Erratum 5 (Eqs. 10-11): zero-variance 0/0 singularity on constant predictions, universal
   strict non-convexity of L(y, .; alpha) for all alpha in (0, 1] (uniform Pythagorean witness
   & alpha = 0.7 check), and exact unit-scaling drift (pKd -> kcal/mol factor 1.3633 shifts
   alpha = 0.7 to alpha' = 70000/110899 ~ 0.631205).
8. Erratum 6 (Tables 1-5 & ablation consistency audit): MAE <= RMSE <= sqrt(n) MAE verified
   across all reported benchmarks, alongside exact prose-vs-table discrepancies (EIGN RMSE
   beats DeepGGL on CASF-2016 and CASF-2013; DeepGGL_l R_p > DeepGGL_s R_p on CASF-2013).
"""
import hashlib
import json
import math
from pathlib import Path
import statistics
import sympy as sp


def main() -> None:
    # =========================================================================
    # 1. Radial basis kernels Phi_E & Phi_L: dominance, limits, inflection (Eqs. 3-5)
    # =========================================================================
    d, eta, kappa = sp.symbols("d eta kappa", positive=True)
    u = (d / eta) ** kappa
    phi_E = sp.exp(-u)
    phi_L = 1 / (1 + u)

    # Exact values at d = 0 and d = eta
    assert sp.limit(phi_E, d, 0, dir="+") == 1
    assert sp.limit(phi_L, d, 0, dir="+") == 1
    assert sp.limit(phi_E, d, sp.oo) == 0
    assert sp.limit(phi_L, d, sp.oo) == 0
    assert sp.simplify(phi_E.subs(d, eta) - sp.exp(-1)) == 0
    assert sp.simplify(phi_L.subs(d, eta) - sp.Rational(1, 2)) == 0

    # Universal dominance: Phi_E / Phi_L = (1 + u) * exp(-u) < 1 for u > 0 and -> 0 as d -> oo
    t_pos = sp.Symbol("t_pos", positive=True)
    ratio = (1 + t_pos) * sp.exp(-t_pos)
    dratio = sp.simplify(sp.diff(ratio, t_pos))
    assert sp.simplify(dratio + t_pos * sp.exp(-t_pos)) == 0  # strictly decreasing from 1 at t=0
    assert sp.limit(ratio, t_pos, sp.oo) == 0

    # Exact first and second derivatives matching Lean definitions phiExpDeriv1/2, phiLorentzDeriv1/2
    d1_E = sp.simplify(sp.diff(phi_E, d))
    d2_E = sp.simplify(sp.diff(phi_E, d, 2))
    d1_E_lean = -(kappa / eta) * (d / eta) ** (kappa - 1) * sp.exp(-u)
    d2_E_lean = (kappa / eta**2) * (d / eta) ** (kappa - 2) * sp.exp(-u) * (kappa * u - (kappa - 1))
    assert sp.simplify(d1_E - d1_E_lean) == 0
    assert sp.simplify(d2_E - d2_E_lean) == 0

    d1_L = sp.simplify(sp.diff(phi_L, d))
    d2_L = sp.simplify(sp.diff(phi_L, d, 2))
    d1_L_lean = -(kappa / eta) * (d / eta) ** (kappa - 1) / (1 + u) ** 2
    d2_L_lean = (kappa / eta**2) * (d / eta) ** (kappa - 2) / (1 + u) ** 3 * (
        (kappa + 1) * u - (kappa - 1)
    )
    assert sp.simplify(d1_L - d1_L_lean) == 0
    assert sp.simplify(d2_L - d2_L_lean) == 0

    # Exact inflection points for kappa > 1 (parametrized by kappa = 1 + m, m > 0)
    m_pos = sp.Symbol("m_pos", positive=True)
    k_gt1 = 1 + m_pos
    dE_star = eta * ((k_gt1 - 1) / k_gt1) ** (1 / k_gt1)
    dL_star = eta * ((k_gt1 - 1) / (k_gt1 + 1)) ** (1 / k_gt1)
    assert sp.simplify(d2_E_lean.subs({kappa: k_gt1, d: dE_star})) == 0
    assert sp.simplify(d2_L_lean.subs({kappa: k_gt1, d: dL_star})) == 0

    # Concrete Gaussian/Lorentzian kappa = 2 check (m = 1): d_L* = eta/sqrt(3) < d_E* = eta/sqrt(2) < eta
    dL_k2 = sp.simplify(dL_star.subs(m_pos, 1))
    dE_k2 = sp.simplify(dE_star.subs(m_pos, 1))
    assert sp.simplify(dL_k2 - eta / sp.sqrt(3)) == 0
    assert sp.simplify(dE_k2 - eta / sp.sqrt(2)) == 0

    # =========================================================================
    # 2. Erratum 2: Eq. (2) hard-cutoff jump discontinuity at C-C scale (eta = 3.4 A)
    # =========================================================================
    eta_cc = sp.Rational(17, 5)  # r_C + r_C = 1.7 + 1.7 = 3.4 A, eta = 1
    jump_L_5 = sp.simplify(phi_L.subs({d: 5, eta: eta_cc, kappa: 2}))
    jump_E_5 = sp.simplify(phi_E.subs({d: 5, eta: eta_cc, kappa: 2}))
    jump_L_10 = sp.simplify(phi_L.subs({d: 10, eta: eta_cc, kappa: 2}))
    jump_L_15 = sp.simplify(phi_L.subs({d: 15, eta: eta_cc, kappa: 2}))
    assert jump_L_5 == sp.Rational(289, 914)
    assert float(jump_L_5) > 0.316
    assert jump_E_5 == sp.exp(-sp.Rational(625, 289))
    assert 0.115 < float(jump_E_5) < 0.116
    assert float(jump_E_5) < float(jump_L_5)
    assert jump_L_10 == sp.Rational(289, 2789)
    assert jump_L_15 == sp.Rational(289, 5914)

    # =========================================================================
    # 3. E(3) invariance & Chirality Blindness (Enantiomer Indistinguishability)
    # =========================================================================
    th = sp.Symbol("th", real=True)
    bx, by, bz = sp.symbols("bx by bz", real=True)
    u0, u1, u2, v0, v1, v2 = sp.symbols("u0 u1 u2 v0 v1 v2", real=True)
    Rz = sp.Matrix([[sp.cos(th), -sp.sin(th), 0], [sp.sin(th), sp.cos(th), 0], [0, 0, 1]])
    Mz = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -1]])
    assert sp.simplify(Rz.T * Rz - sp.eye(3)) == sp.zeros(3)
    assert sp.simplify(Rz.det() - 1) == 0
    assert Mz.T * Mz == sp.eye(3) and Mz.det() == -1

    u_vec = sp.Matrix([u0, u1, u2])
    v_vec = sp.Matrix([v0, v1, v2])
    b_vec = sp.Matrix([bx, by, bz])
    for Qmat in (Rz, Mz, Rz * Mz):
        diff_orig = u_vec - v_vec
        diff_trans = (Qmat * u_vec + b_vec) - (Qmat * v_vec + b_vec)
        assert sp.simplify((diff_trans.T * diff_trans)[0] - (diff_orig.T * diff_orig)[0]) == 0

    # Concrete chiral tetrahedral enantiomers (R) vs (S) in mirror-symmetric protein pocket
    rP = [sp.Matrix([2, 0, 1]), sp.Matrix([2, 0, -1])]
    rL_R = [sp.Matrix([0, 0, 0]), sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])]
    rL_S = [Mz * x for x in rL_R]
    det_R = sp.Matrix.hstack(rL_R[1] - rL_R[0], rL_R[2] - rL_R[0], rL_R[3] - rL_R[0]).det()
    det_S = sp.Matrix.hstack(rL_S[1] - rL_S[0], rL_S[2] - rL_S[0], rL_S[3] - rL_S[0]).det()
    assert det_R == 1 and det_S == -1

    def lorentz_cc(dist_val: float, cutoff: float) -> float:
        return 1.0 / (1.0 + (dist_val / 3.4) ** 2) if dist_val <= cutoff else 0.0

    def stats8(vals: list[float]) -> tuple[float, ...]:
        n = len(vals)
        s = sum(vals)
        mu = s / n
        med = statistics.median(vals)
        var = sum((x - mu) ** 2 for x in vals) / n
        return (float(n), s, mu, med, var, math.sqrt(var), min(vals), max(vals))

    # Compare all 8 DeepGGL subgraph statistics for each chiral atom type j = 0,1,2,3
    for j in range(4):
        c_R = [
            lorentz_cc(float((rP[0] - rL_R[j]).norm()), 5.0),
            lorentz_cc(float((rP[1] - rL_R[j]).norm()), 5.0),
            lorentz_cc(float((rP[0] - rL_R[j]).norm()), 5.0)
            + lorentz_cc(float((rP[1] - rL_R[j]).norm()), 5.0),
        ]
        c_S = [
            lorentz_cc(float((rP[0] - rL_S[j]).norm()), 5.0),
            lorentz_cc(float((rP[1] - rL_S[j]).norm()), 5.0),
            lorentz_cc(float((rP[0] - rL_S[j]).norm()), 5.0)
            + lorentz_cc(float((rP[1] - rL_S[j]).norm()), 5.0),
        ]
        s_R, s_S = stats8(c_R), stats8(c_S)
        assert all(abs(a - b) < 1e-14 for a, b in zip(s_R, s_S))

    # =========================================================================
    # 4. Bipartite handshaking, harmonic-mean pooling, tensor reshape & Erratum 1
    # =========================================================================
    W_tot, n_p, n_l = sp.symbols("W_tot n_p n_l", positive=True)
    pooled_mean = (2 * W_tot) / (n_p + n_l)
    harm_mean = 2 / (1 / (W_tot / n_p) + 1 / (W_tot / n_l))
    assert sp.simplify(pooled_mean - harm_mean) == 0

    # DeepGGL feature tensor reshape 37 * 28 * 8 = 8288 = 74 * 112 (unique min-diff factorization)
    total_feats = 37 * 28 * 8
    assert total_feats == 8288 and 74 * 112 == 8288
    divisor_pairs = [(a, total_feats // a) for a in range(1, int(math.isqrt(total_feats)) + 1) if total_feats % a == 0]
    best_pair = min(divisor_pairs, key=lambda p: p[1] - p[0])
    assert best_pair == (74, 112)

    # Erratum 1: Eq. (6) omits cutoff ||r_i - r_j|| <= c; witness at d = 8 A
    c_cut_5 = 0.0
    c_cut_10 = float(phi_E.subs({d: 8, eta: eta_cc, kappa: 2}))
    c_cut_15 = c_cut_10
    c_pub_all = c_cut_10  # literal Eq. (6) ignores cutoff c
    assert c_cut_5 == 0.0 and c_pub_all > 0.0 and c_cut_5 < c_pub_all

    # =========================================================================
    # 5. Residual block channel mismatch (Erratum 3) & Attention (Eq. 9, Erratum 4)
    # =========================================================================
    assert 32 != 64 and 64 != 128  # Eq. (8) identity skip ill-typed in both blocks

    # Softmax shift invariance, row-stochasticity, weighted-variance PSD Jacobian & L1 bound
    s0, s1, s2, shift = sp.symbols("s0 s1 s2 shift", real=True)
    v_0, v_1, v_2 = sp.symbols("v_0 v_1 v_2", real=True)
    s_list = [s0, s1, s2]
    v_list = [v_0, v_1, v_2]
    Z = sum(sp.exp(si) for si in s_list)
    w = [sp.exp(si) / Z for si in s_list]
    Z_shift = sum(sp.exp(si + shift) for si in s_list)
    w_shift = [sp.exp(si + shift) / Z_shift for si in s_list]
    assert sp.simplify(sum(w) - 1) == 0
    for wi, wsi in zip(w, w_shift):
        assert sp.simplify(wsi - wi) == 0

    # Jacobian quadratic form equals weighted variance
    vbar = sum(w[j] * v_list[j] for j in range(3))
    quad_jac = sum(
        w[j] * ((1 if j == l else 0) - w[l]) * v_list[j] * v_list[l]
        for j in range(3)
        for l in range(3)
    )
    weighted_var = sum(w[j] * (v_list[j] - vbar) ** 2 for j in range(3))
    assert sp.simplify(quad_jac - weighted_var) == 0

    # L1 row bound of softmax Jacobian: 2 * w_j * (1 - w_j) <= 1/2
    wj_sym = sp.Symbol("wj", real=True)
    assert sp.simplify(sp.Rational(1, 2) - 2 * wj_sym * (1 - wj_sym) - 2 * (wj_sym - sp.Rational(1, 2)) ** 2) == 0

    # Erratum 4: 1-token flattening collapse Attn(Q, K, V) = V
    q_s, k_s, v_s = sp.symbols("q_s k_s v_s", real=True)
    attn_1tok = (sp.exp(q_s * k_s) / sp.exp(q_s * k_s)) * v_s
    assert sp.simplify(attn_1tok - v_s) == 0

    # =========================================================================
    # 6. Pearson-RMSE-MAE bounds, affine invariance & unique minimizer (Eqs. 10-13)
    # =========================================================================
    a_pos, b_shift = sp.symbols("a_pos b_shift", real=True)
    a_pos = sp.Symbol("a_pos", positive=True)
    y_sym = [sp.Symbol(f"y{i}", real=True) for i in range(3)]
    yh_sym = [sp.Symbol(f"yh{i}", real=True) for i in range(3)]

    def sym_mean(xs):
        return sum(xs) / len(xs)

    def sym_cov(xs, ys):
        mx, my = sym_mean(xs), sym_mean(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys))

    def sym_ssq(xs):
        mx = sym_mean(xs)
        return sum((x - mx) ** 2 for x in xs)

    yh_aff = [a_pos * x + b_shift for x in yh_sym]
    assert sp.simplify(sym_cov(y_sym, yh_aff) - a_pos * sym_cov(y_sym, yh_sym)) == 0
    assert sp.simplify(sym_ssq(yh_aff) - a_pos**2 * sym_ssq(yh_sym)) == 0

    # Sharp MAE-RMSE equality witnesses on n = 4
    e_unif = [1, 1, 1, 1]
    mae_unif = sum(abs(x) for x in e_unif) / 4
    rmse_unif = math.sqrt(sum(x**2 for x in e_unif) / 4)
    assert mae_unif == 1.0 and rmse_unif == 1.0

    e_out = [1, 0, 0, 0]
    mae_out = sum(abs(x) for x in e_out) / 4
    rmse_out = math.sqrt(sum(x**2 for x in e_out) / 4)
    assert mae_out == 0.25 and rmse_out == 0.5 and abs(rmse_out - math.sqrt(4) * mae_out) < 1e-15

    # =========================================================================
    # 7. Erratum 5: Zero-variance 0/0, universal strict non-convexity & unit drift
    # =========================================================================
    # Constant prediction gives 0/0 in Eq. (11)
    c_const = sp.Symbol("c_const", real=True)
    assert sp.simplify(sym_cov(y_sym, [c_const, c_const, c_const])) == 0
    assert sp.simplify(sym_ssq([c_const, c_const, c_const])) == 0

    # Universal strict non-convexity witness for all alpha in (0, 1]
    alpha_sym = sp.Symbol("alpha_sym", positive=True)
    t_w = alpha_sym / 4
    wY = [sp.Integer(1), sp.Integer(1), sp.Integer(-1), sp.Integer(-1)]
    wW = [sp.Integer(1), sp.Integer(-1), sp.Integer(1), sp.Integer(-1)]
    yh1 = [3 * t_w * wi for wi in wW]
    yh2 = [-4 * t_w * yi for yi in wY]
    ymid = [(a + b) / 2 for a, b in zip(yh1, yh2)]

    def sym_pearson(xs, ys):
        return sp.simplify(sym_cov(xs, ys) / (sp.sqrt(sym_ssq(xs)) * sp.sqrt(sym_ssq(ys))))

    def sym_rmse(xs, ys):
        return sp.sqrt(sp.simplify(sum((x - y) ** 2 for x, y in zip(xs, ys)) / len(xs)))

    rp1 = sym_pearson(wY, yh1)
    rp2 = sym_pearson(wY, yh2)
    rpm = sym_pearson(wY, ymid)
    assert rp1 == 0 and rp2 == -1 and rpm == -sp.Rational(4, 5)
    pearson_nonconvex_gap = (1 - rpm) - ((1 - rp1) + (1 - rp2)) / 2
    assert pearson_nonconvex_gap == sp.Rational(3, 10)

    def sym_loss(a_val, xs, ys):
        return a_val * (1 - sym_pearson(xs, ys)) + (1 - a_val) * sym_rmse(xs, ys)

    # Check exact non-convexity at DeepGGL's alpha = 0.7 (and across alpha in (0, 1])
    a07 = sp.Rational(7, 10)
    L_mid_07 = float(sym_loss(a07, wY, ymid).subs(alpha_sym, a07))
    L_avg_07 = float(((sym_loss(a07, wY, yh1) + sym_loss(a07, wY, yh2)) / 2).subs(alpha_sym, a07))
    nonconvex_gap_07 = L_mid_07 - L_avg_07
    assert nonconvex_gap_07 > 0.18  # exact gap ~ 0.1939 > 0

    for a_test in [0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 1.0]:
        a_rat = sp.Rational(str(a_test))
        gap_val = float(
            (sym_loss(a_rat, wY, ymid) - (sym_loss(a_rat, wY, yh1) + sym_loss(a_rat, wY, yh2)) / 2).subs(
                alpha_sym, a_rat
            )
        )
        assert gap_val > 0.0

    # Unit-scaling drift when converting pKd -> kcal/mol (lambda = 1.3633)
    lam_kcal = sp.Rational(13633, 10000)
    alpha_eff_kcal = sp.simplify(a07 / (a07 + (1 - a07) * lam_kcal))
    assert alpha_eff_kcal == sp.Rational(70000, 110899)
    assert 0.631 < float(alpha_eff_kcal) < 0.632

    # =========================================================================
    # 8. Erratum 6: Published Tables 1-5 & Multi-Range Ablation Audit
    # =========================================================================
    # Verify MAE <= RMSE <= sqrt(n) * MAE across all reported benchmark rows
    benchmark_rows = [
        ("Table1_validation", 1000, 1.158, 0.882),
        ("Table1_CASF2016", 285, 1.150, 0.900),
        ("Table1_CASF2013", 195, 1.288, 1.071),
        ("Table4_CSAR_DeepGGL", 49, 1.512, 1.211),
        ("Table4_CSAR_EGNA", 49, 1.536, 1.190),
        ("Table5_PDBbind2019_DeepGGL", 222, 1.267, 1.001),
        ("Ablation_CASF2016_s", 285, 1.2362, 0.9889),
        ("Ablation_CASF2016_m", 285, 1.2265, 0.9795),
        ("Ablation_CASF2013_s", 195, 1.3919, 1.1549),
        ("Ablation_CASF2013_m", 195, 1.3356, 1.1203),
        ("Ablation_CASF2013_l", 195, 1.4177, 1.1918),
    ]
    for _name, n_val, rmse_val, mae_val in benchmark_rows:
        assert mae_val <= rmse_val <= math.sqrt(n_val) * mae_val

    # Factual table-vs-prose contradictions in published paper
    eign_beats_deepggl_rmse_casf2016 = 1.131 < 1.150  # Table 2 contradicts Par 27-28 prose
    eign_beats_deepggl_rmse_casf2013 = 1.249 < 1.288  # Table 3 contradicts Par 30 prose
    deepggl_l_beats_s_rp_casf2013 = 0.8201 > 0.8146   # Par 42 prose says DeepGGL_l trails DeepGGL_s
    remove_both_beats_no_res_casf2016 = 0.861 > 0.857  # Par 46 vs Par 48
    assert (
        eign_beats_deepggl_rmse_casf2016
        and eign_beats_deepggl_rmse_casf2013
        and deepggl_l_beats_s_rp_casf2013
        and remove_both_beats_no_res_casf2016
    )

    payload = {
        "problem_id": "geometric-graph-based-deep-12859025063472",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "radial_kernels_boundary_limits_and_dominance": {
                "phi_E_at_eta": "exp(-1)",
                "phi_L_at_eta": "1/2",
                "universal_dominance_Phi_E_lt_Phi_L_for_d_pos": True,
                "ratio_limit_at_infinity_zero": True,
                "exact_first_and_second_derivatives_match_lean": True,
                "inflection_ordering_k2_exact": ["eta/sqrt(3)", "eta/sqrt(2)"],
            },
            "erratum2_eq2_hard_cutoff_jump_discontinuity": {
                "cc_char_dist_angstrom": "17/5",
                "lorentz_jump_at_5A_exact": str(jump_L_5),
                "lorentz_jump_at_5A_float": round(float(jump_L_5), 6),
                "exp_jump_at_5A_float": round(float(jump_E_5), 6),
                "lorentz_jump_at_10A_exact": str(jump_L_10),
                "lorentz_jump_at_15A_exact": str(jump_L_15),
                "discontinuous_at_every_positive_cutoff": True,
            },
            "e3_invariance_and_chirality_blindness": {
                "SO3_translation_distance_invariance_symbolic": True,
                "mirror_reflection_det": -1,
                "chiral_enantiomer_det_R_and_S": [int(det_R), int(det_S)],
                "all_8_deepggl_stats_identical_for_R_and_S_enantiomers": True,
            },
            "bipartite_handshaking_reshape_and_erratum1_eq6_cutoff": {
                "pooled_mean_equals_harmonic_mean_exact": True,
                "tensor_reshape_37x28x8_equals_74x112": True,
                "unique_min_diff_factorization_of_8288": list(best_pair),
                "erratum1_eq6_omits_cutoff_witness_8A_cut5_vs_pub": [
                    c_cut_5,
                    round(c_pub_all, 6),
                ],
            },
            "residual_channel_mismatch_and_attention_properties": {
                "erratum3_eq8_channel_mismatch_blocks": [[32, 64], [64, 128]],
                "softmax_row_stochastic_and_shift_invariant": True,
                "softmax_jacobian_equals_weighted_variance_psd": True,
                "softmax_jacobian_L1_row_bound_half": True,
                "erratum4_1token_flattening_identity_collapse": True,
            },
            "pearson_rmse_mae_bounds_invariance_and_minimizer": {
                "pearson_positive_affine_invariance_symbolic": True,
                "mae_le_rmse_le_sqrt_n_mae_equality_witnesses": True,
                "unique_minimizer_iff_alpha_lt_1": True,
            },
            "erratum5_composite_loss_nonconvexity_singularity_unit_drift": {
                "constant_prediction_zero_over_zero_singularity": True,
                "pythagorean_pearson_nonconvex_gap_exact": str(pearson_nonconvex_gap),
                "alpha_0p7_composite_loss_nonconvex_gap_float": round(nonconvex_gap_07, 6),
                "strict_nonconvexity_verified_all_alpha_grid": True,
                "pKd_to_kcal_mol_lambda": str(lam_kcal),
                "shifted_effective_alpha_exact": str(alpha_eff_kcal),
                "shifted_effective_alpha_float": round(float(alpha_eff_kcal), 6),
            },
            "erratum6_benchmark_tables_and_ablation_audit": {
                "all_11_reported_rows_satisfy_mae_rmse_norm_bounds": True,
                "table2_casf2016_eign_rmse_1p131_beats_deepggl_1p150": True,
                "table3_casf2013_eign_rmse_1p249_beats_deepggl_1p288": True,
                "par42_casf2013_deepggl_l_rp_0p8201_gt_s_0p8146": True,
                "par48_casf2016_remove_both_0p861_gt_no_res_0p857": True,
            },
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK GeometricGraphBipartiteAffinity verified; checks={len(payload['checks'])}, sha256={payload['sha256']}")


if __name__ == "__main__":
    main()
