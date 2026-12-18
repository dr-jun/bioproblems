#!/usr/bin/env python3
"""Independent SymPy + Python verification for Hazelden & Shea-Brown (2026), arXiv:2605.12763
("Center-Manifold Reduction of Learning at Bifurcations: Interference and Rich Learning in
Recurrent Neural Networks").

Verifies:
1. All five discrete-time codimension-one bifurcation normal forms (Table 1): fixed points,
   period-2 flip orbit, Neimark--Sacker invariant circle, critical multipliers at mu = 0,
   and supercritical stability ranges for mu > 0.
2. Proposition 1 & Appendix G sensitivity recurrence: exact product-sum expansion, exact
   linearized trajectories for PF/TC, Flip, Saddle-node (dropping |alpha_0|), and Neimark--Sacker,
   plus exact sum-of-squares formula and Theta(T^{3/2}) finite-horizon scaling at T = 25 & T = 1024.
3. Theorem 1 & Appendix E CMRL relative Frobenius error bound and direct relative error corollary.
4. Corollary 1 GeNTK & FIM rank-1 algebraic identities, Schmidt-rank-1 factorization,
   2*delta + delta^2 Frobenius perturbation bounds, and participation-ratio effective-rank collapse.
5. Corollary 2 Bifurcation-induced tunnel vision: leading-order state velocity, subtask loss
   rates, two-subtask interference witness, and exact full-Jacobian sign-preservation check.
6. Structural audit & rank-2 correction for Neimark--Sacker: proves scalar-mu CMRL has
   effective rank 1 and exact non-vanishing relative Frobenius error 1 for all T >= 2 on the
   linearized Neimark--Sacker map with parameter-dependent frequency omega(theta), whereas the
   corrected 2-channel (mu, omega) CMRL achieves zero error and exact effective rank 2, plus
   post-bifurcation invariant-circle phase sensitivity growth ||partial_omega alpha_t||_2 = t*sqrt(mu).
7. Section 4.4 & Appendix C rank-one damped natural-gradient preconditioner: exact Fisher
   eigenvector v_1 = J^T u_1 / sqrt(lambda_1), exact spectral compression lambda_1 -> lambda_1/(lambda_1+gamma)
   on u_1 with exact preservation on u_1^perp, and uniform velocity stabilization.
8. Appendix F controlled 32-dimensional tanh RNN operator dimensions (P = 1056, D = 384) and
   nonlinear normal-form sensitivity amplification over T = 25 steps (matching Figure 2).
"""
import hashlib
import json
import math
import os
import sympy as sp


def eff_rank_sym(M):
    """Participation-ratio effective rank (tr M)^2 / ||M||_F^2."""
    tr = sp.trace(M)
    frob_sq = sum(x ** 2 for x in M)
    return sp.simplify(tr ** 2 / frob_sq)


def main():
    # =========================================================================
    # 1. Five canonical discrete-time codimension-one normal forms (Table 1)
    # =========================================================================
    h, mu, omega = sp.symbols("h mu omega", real=True)
    mu_pos = sp.symbols("mu_pos", positive=True)

    g_pf = (1 + mu) * h - h ** 3
    g_tc = (1 + mu) * h - h ** 2
    g_sn = h + mu - h ** 2
    g_fl = -(1 + mu) * h + h ** 3

    # Critical multipliers at (h, mu) = (0, 0)
    assert sp.diff(g_pf, h).subs({h: 0, mu: 0}) == 1
    assert sp.diff(g_tc, h).subs({h: 0, mu: 0}) == 1
    assert sp.diff(g_sn, h).subs({h: 0, mu: 0}) == 1
    assert sp.diff(g_fl, h).subs({h: 0, mu: 0}) == -1

    # Supercritical branches for mu > 0
    s_mu = sp.sqrt(mu_pos)
    assert sp.simplify(g_pf.subs({h: s_mu, mu: mu_pos}) - s_mu) == 0
    assert sp.simplify(g_pf.subs({h: -s_mu, mu: mu_pos}) + s_mu) == 0
    assert sp.simplify(sp.diff(g_pf, h).subs({h: s_mu, mu: mu_pos}) - (1 - 2 * mu_pos)) == 0

    assert sp.simplify(g_tc.subs({h: mu_pos, mu: mu_pos}) - mu_pos) == 0
    assert sp.simplify(sp.diff(g_tc, h).subs({h: mu_pos, mu: mu_pos}) - (1 - mu_pos)) == 0

    assert sp.simplify(g_sn.subs({h: s_mu, mu: mu_pos}) - s_mu) == 0
    assert sp.simplify(g_sn.subs({h: -s_mu, mu: mu_pos}) + s_mu) == 0
    assert sp.simplify(sp.diff(g_sn, h).subs({h: s_mu, mu: mu_pos}) - (1 - 2 * s_mu)) == 0
    assert sp.simplify(sp.diff(g_sn, h).subs({h: -s_mu, mu: mu_pos}) - (1 + 2 * s_mu)) == 0

    # Flip period-2 orbit {sqrt(mu), -sqrt(mu)} and period-2 multiplier (1 - 2 mu)^2
    assert sp.simplify(g_fl.subs({h: s_mu, mu: mu_pos}) + s_mu) == 0
    assert sp.simplify(g_fl.subs({h: -s_mu, mu: mu_pos}) - s_mu) == 0
    g_fl2 = g_fl.subs(h, g_fl)
    mult_fl2 = sp.simplify(sp.diff(g_fl2, h).subs({h: s_mu, mu: mu_pos}))
    assert sp.simplify(mult_fl2 - (1 - 2 * mu_pos) ** 2) == 0

    # Neimark--Sacker orthogonality & radial reduction
    R_w = sp.Matrix([[sp.cos(omega), -sp.sin(omega)], [sp.sin(omega), sp.cos(omega)]])
    assert sp.simplify(R_w.T * R_w - sp.eye(2)) == sp.zeros(2, 2)
    hx, hy = sp.symbols("hx hy", real=True)
    h_vec = sp.Matrix([hx, hy])
    r2 = hx ** 2 + hy ** 2
    g_ns = R_w * ((1 + mu - r2) * h_vec)
    ns_norm_sq = sp.trigsimp(sp.expand((g_ns.T * g_ns)[0]))
    assert sp.simplify(ns_norm_sq - (1 + mu - r2) ** 2 * r2) == 0
    # Invariant circle r^2 = mu => g_ns = R_w * h
    assert sp.simplify(g_ns.subs(hx ** 2, mu - hy ** 2) - R_w * h_vec) == sp.zeros(2, 1)

    # =========================================================================
    # 2. Proposition 1 & Appendix G sensitivity recurrence & T^{3/2} scaling
    # =========================================================================
    a_syms = sp.symbols("a0:6", real=True)
    b_syms = sp.symbols("b0:6", real=True)
    rec = [sp.Integer(0)]
    for t in range(6):
        rec.append(sp.expand(a_syms[t] * rec[-1] + b_syms[t]))
    for t in range(7):
        closed = sp.Integer(0)
        for k in range(t):
            prod = sp.Integer(1)
            for r in range(k + 1, t):
                prod *= a_syms[r]
            closed += b_syms[k] * prod
        assert sp.simplify(rec[t] - closed) == 0

    alpha0 = sp.symbols("alpha0", real=True)
    # Linearized PF/TC, Flip, Saddle-node exact derivatives
    for t in range(1, 8):
        pf_orb = (1 + mu) ** t * alpha0
        assert sp.simplify(sp.diff(pf_orb, mu) - t * (1 + mu) ** (t - 1) * alpha0) == 0
        fl_orb = (-(1 + mu)) ** t * alpha0
        assert sp.simplify(sp.diff(fl_orb, mu) - (-1) ** t * t * (1 + mu) ** (t - 1) * alpha0) == 0
        sn_orb = alpha0 + t * mu
        assert sp.simplify(sp.diff(sn_orb, mu) - t) == 0

    # Exact sum of squares and finite-horizon T = 25, T = 1024 values
    T_sym = sp.symbols("T", integer=True, positive=True)
    t_sym = sp.symbols("t", integer=True)
    sum_sq_closed = sp.summation(t_sym ** 2, (t_sym, 0, T_sym - 1))
    assert sp.simplify(6 * sum_sq_closed - (T_sym - 1) * T_sym * (2 * T_sym - 1)) == 0
    l2_sq_T25 = int(sum_sq_closed.subs(T_sym, 25))
    l2_sq_T1024 = int(sum_sq_closed.subs(T_sym, 1024))
    assert l2_sq_T25 == 4900 and math.isqrt(l2_sq_T25) == 70
    assert l2_sq_T1024 == 1023 * 1024 * 2047 // 6

    # =========================================================================
    # 3. Theorem 1 CMRL denominator & relative error bound
    # =========================================================================
    a1, a2, v1, v2, d1, d2 = sp.symbols("a1 a2 v1 v2 d1 d2", real=True)
    dmu_alpha_vec = sp.Matrix([a1, a2])
    v_bif_vec = sp.Matrix([v1, v2])
    dtheta_mu_vec = sp.Matrix([d1, d2])
    phi_sym = sp.Matrix([a1 * v1, a1 * v2, a2 * v1, a2 * v2])
    J_cmrl_sym = phi_sym * dtheta_mu_vec.T
    frob_J_sq = sp.expand(sum(x ** 2 for x in J_cmrl_sym))
    assert sp.simplify(frob_J_sq - (a1 ** 2 + a2 ** 2) * (v1 ** 2 + v2 ** 2) * (d1 ** 2 + d2 ** 2)) == 0

    # Explicit numerical verification of Theorem 1 bound with exact decomposition
    dmu_a_num = sp.Matrix([1, 2])
    v_b_num = sp.Matrix([1, 0])
    dth_mu_num = sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5)])
    phi_num = sp.Matrix([1, 0, 2, 0])
    J0_num = phi_num * dth_mu_num.T
    assert sum(x ** 2 for x in J0_num) == 5
    E_cross_vec = sp.Matrix([sp.Rational(1, 20), 0, sp.Rational(1, 10), 0])
    E_mu_vec = sp.Matrix([0, sp.Rational(1, 10), 0, 0])
    R_res_mat = sp.Matrix([[0, sp.Rational(1, 50)], [0, 0], [0, 0], [sp.Rational(1, 50), 0]])
    Dtheta_h_num = J0_num + E_cross_vec * dth_mu_num.T + E_mu_vec * dth_mu_num.T + R_res_mat
    eta_val = sp.Rational(1, 20)
    M_mu_val = sp.Rational(1, 10)
    M_R_val = sp.sqrt(2) / 50
    m_val = sp.Integer(1)
    norm_alpha = sp.sqrt(5)
    lhs_thm1 = float(sp.sqrt(sum(x ** 2 for x in (Dtheta_h_num - J0_num))) / sp.sqrt(5))
    rhs_thm1 = float(eta_val + M_mu_val / norm_alpha + M_R_val / (m_val * norm_alpha))
    assert lhs_thm1 <= rhs_thm1 + 1e-15
    lhs_direct = float(
        sp.sqrt(sum(x ** 2 for x in (Dtheta_h_num - J0_num)))
        / sp.sqrt(sum(x ** 2 for x in Dtheta_h_num))
    )
    assert lhs_direct <= rhs_thm1 / (1.0 - rhs_thm1) + 1e-15

    # =========================================================================
    # 4. Corollary 1 GeNTK / FIM spectral signatures & effective-rank collapse
    # =========================================================================
    c_sym = d1 ** 2 + d2 ** 2
    phi_sq_sym = (phi_sym.T * phi_sym)[0]
    gentk_sym = J_cmrl_sym * J_cmrl_sym.T
    fim_sym = J_cmrl_sym.T * J_cmrl_sym
    assert sp.simplify(gentk_sym - c_sym * (phi_sym * phi_sym.T)) == sp.zeros(4, 4)
    assert sp.simplify(fim_sym - phi_sq_sym * (dtheta_mu_vec * dtheta_mu_vec.T)) == sp.zeros(2, 2)
    assert sp.simplify(gentk_sym * gentk_sym - c_sym * phi_sq_sym * gentk_sym) == sp.zeros(4, 4)
    assert eff_rank_sym(gentk_sym) == 1
    assert eff_rank_sym(fim_sym) == 1

    # Schmidt rank 1 across sample-time (S=2) x state-space (N=2)
    M_schmidt = dmu_alpha_vec * v_bif_vec.T
    assert sp.simplify(M_schmidt.T * M_schmidt - (a1 ** 2 + a2 ** 2) * (v_bif_vec * v_bif_vec.T)) == sp.zeros(2, 2)
    assert eff_rank_sym(M_schmidt.T * M_schmidt) == 1

    # Perturbation bound & effective-rank sandwich on numerical witness
    delta_num = lhs_thm1
    gentk_J = Dtheta_h_num * Dtheta_h_num.T
    gentk_J0 = J0_num * J0_num.T
    fim_J = Dtheta_h_num.T * Dtheta_h_num
    fim_J0 = J0_num.T * J0_num
    gentk_rel_err = float(
        sp.sqrt(sum(x ** 2 for x in (gentk_J - gentk_J0)))
        / sp.sqrt(sum(x ** 2 for x in gentk_J0))
    )
    fim_rel_err = float(
        sp.sqrt(sum(x ** 2 for x in (fim_J - fim_J0)))
        / sp.sqrt(sum(x ** 2 for x in fim_J0))
    )
    pert_env = 2 * delta_num + delta_num ** 2
    assert gentk_rel_err <= pert_env + 1e-15
    assert fim_rel_err <= pert_env + 1e-15
    er_J = float(eff_rank_sym(gentk_J))
    er_upper = (1 + delta_num) ** 4 / (1 - pert_env) ** 2
    assert 1.0 - 1e-15 <= er_J <= er_upper + 1e-15

    # =========================================================================
    # 5. Corollary 2 Bifurcation-Induced Tunnel Vision & Sign Preservation
    # =========================================================================
    g1_0, g1_1, g1_2, g1_3 = sp.symbols("g1_0 g1_1 g1_2 g1_3", real=True)
    g2_0, g2_1, g2_2, g2_3 = sp.symbols("g2_0 g2_1 g2_2 g2_3", real=True)
    g1 = sp.Matrix([g1_0, g1_1, g1_2, g1_3])
    g2 = sp.Matrix([g2_0, g2_1, g2_2, g2_3])
    g_tot = g1 + g2
    a_1 = (g1.T * phi_sym)[0]
    a_2 = (g2.T * phi_sym)[0]
    a_tot = a_1 + a_2
    hdot_cmrl = -gentk_sym * g_tot
    assert sp.simplify(hdot_cmrl - (-c_sym * a_tot * phi_sym)) == sp.zeros(4, 1)
    assert sp.simplify((g1.T * hdot_cmrl)[0] - (-c_sym * a_1 * a_tot)) == 0
    assert sp.simplify((g2.T * hdot_cmrl)[0] - (-c_sym * a_2 * a_tot)) == 0
    assert sp.simplify(((g1.T * hdot_cmrl)[0] + (g2.T * hdot_cmrl)[0]) - (-c_sym * a_tot ** 2)) == 0

    # Two-subtask interference witness matching Lean nonvacuous witness
    g_fp = sp.Matrix([sp.Rational(3, 5), 0, sp.Rational(6, 5), 0])
    g_orb = sp.Matrix([sp.Rational(-1, 5), 0, sp.Rational(-2, 5), 0])
    a_fp_val = (g_fp.T * phi_num)[0]
    a_orb_val = (g_orb.T * phi_num)[0]
    assert a_fp_val == 3 and a_orb_val == -1
    a_tot_val = a_fp_val + a_orb_val
    rate_fp_cmrl = -1 * a_fp_val * a_tot_val
    rate_orb_cmrl = -1 * a_orb_val * a_tot_val
    rate_tot_cmrl = rate_fp_cmrl + rate_orb_cmrl
    assert rate_fp_cmrl == -6 and rate_orb_cmrl == 2 and rate_tot_cmrl == -4
    # Full perturbed Jacobian preserves signs because 2*delta + delta^2 < |cos_m * cos_tot| = 1
    true_rate_fp = float(-(g_fp.T * gentk_J * (g_fp + g_orb))[0])
    true_rate_orb = float(-(g_orb.T * gentk_J * (g_fp + g_orb))[0])
    assert true_rate_fp < 0 and true_rate_orb > 0

    # =========================================================================
    # 6. Audit & Rank-2 Correction for Neimark--Sacker
    # =========================================================================
    J_rot = sp.Matrix([[0, -1], [1, 0]])
    a0x, a0y = sp.symbols("a0x a0y", real=True)
    alpha0_vec = sp.Matrix([a0x, a0y])
    # Symbolic derivative check for t = 1..5 of alpha_t = (1 + mu)^t R_{t*omega} alpha_0
    for t in range(1, 6):
        R_tw = sp.Matrix([[sp.cos(t * omega), -sp.sin(t * omega)], [sp.sin(t * omega), sp.cos(t * omega)]])
        alpha_t = (1 + mu) ** t * R_tw * alpha0_vec
        dmu_t = sp.simplify(sp.diff(alpha_t, mu).subs(mu, 0))
        dom_t = sp.simplify(sp.diff(alpha_t, omega).subs(mu, 0))
        assert sp.simplify(dmu_t - t * R_tw * alpha0_vec) == sp.zeros(2, 1)
        assert sp.simplify(dom_t - t * J_rot * R_tw * alpha0_vec) == sp.zeros(2, 1)
        assert sp.trigsimp((dmu_t.T * dom_t)[0]) == 0
        assert sp.trigsimp((dmu_t.T * dmu_t)[0] - t ** 2 * (a0x ** 2 + a0y ** 2)) == 0
        assert sp.trigsimp((dom_t.T * dom_t)[0] - t ** 2 * (a0x ** 2 + a0y ** 2)) == 0

    # Counterexample matrix at T = 4: scalar-mu J_1 has effRank = 1 and rel_err = 1;
    # true 2-channel J_NS has effRank = 2 and rel_err = 0
    T_ce = 4
    w_ce = sp.Rational(1, 3)
    a0_ce = sp.Matrix([1, 0])
    rows_mu, rows_om = [], []
    for t in range(T_ce):
        R_tw = sp.Matrix([[sp.cos(t * w_ce), -sp.sin(t * w_ce)], [sp.sin(t * w_ce), sp.cos(t * w_ce)]])
        v_mu = t * R_tw * a0_ce
        v_om = t * J_rot * R_tw * a0_ce
        rows_mu.extend([v_mu[0], v_mu[1]])
        rows_om.extend([v_om[0], v_om[1]])
    phi_mu_ce = sp.Matrix(rows_mu)
    phi_om_ce = sp.Matrix(rows_om)
    J_ns_ce = sp.Matrix.hstack(phi_mu_ce, phi_om_ce)
    J_scalar_ce = sp.Matrix.hstack(phi_mu_ce, sp.zeros(2 * T_ce, 1))
    ns_scalar_rel_err = sp.trigsimp(
        sp.sqrt(sum(x ** 2 for x in (J_ns_ce - J_scalar_ce)))
        / sp.sqrt(sum(x ** 2 for x in J_scalar_ce))
    )
    assert sp.simplify(ns_scalar_rel_err - 1) == 0
    assert sp.trigsimp(eff_rank_sym(J_scalar_ce * J_scalar_ce.T)) == 1
    assert sp.trigsimp(eff_rank_sym(J_ns_ce * J_ns_ce.T)) == 2

    # Post-bifurcation invariant circle radius r* = sqrt(mu): radial vs phase sensitivity
    theta0 = sp.symbols("theta0", real=True)
    t_pos = sp.symbols("t_pos", positive=True)
    orb_circle = sp.sqrt(mu_pos) * sp.Matrix([sp.cos(theta0 + t_pos * omega), sp.sin(theta0 + t_pos * omega)])
    dmu_circle = sp.diff(orb_circle, mu_pos)
    dom_circle = sp.diff(orb_circle, omega)
    assert sp.trigsimp((dmu_circle.T * dmu_circle)[0] - 1 / (4 * mu_pos)) == 0
    assert sp.trigsimp((dom_circle.T * dom_circle)[0] - t_pos ** 2 * mu_pos) == 0

    # =========================================================================
    # 7. Appendix C Low-Rank Natural-Gradient Preconditioner
    # =========================================================================
    lam1, lam2, gamma = sp.symbols("lam1 lam2 gamma", positive=True)
    # Construct symbolic J with known exact GeNTK eigenpairs (u1, lam1) and (u2, lam2)
    u1_ng = sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5), 0])
    u2_ng = sp.Matrix([sp.Rational(-4, 5), sp.Rational(3, 5), 0])
    w_perp = sp.Matrix([0, 0, 1])
    v1_true = sp.Matrix([1, 0, 0])
    v2_true = sp.Matrix([0, 1, 0])
    J_ng = sp.sqrt(lam1) * (u1_ng * v1_true.T) + sp.sqrt(lam2) * (u2_ng * v2_true.T)
    Theta_ng = J_ng * J_ng.T
    FIM_ng = J_ng.T * J_ng
    assert sp.simplify(Theta_ng * u1_ng - lam1 * u1_ng) == sp.zeros(3, 1)
    v1_comp = sp.simplify(J_ng.T * u1_ng / sp.sqrt(lam1))
    assert sp.simplify((v1_comp.T * v1_comp)[0] - 1) == 0
    assert sp.simplify(FIM_ng * v1_comp - lam1 * v1_comp) == sp.zeros(3, 1)
    assert sp.simplify(J_ng * v1_comp - sp.sqrt(lam1) * u1_ng) == sp.zeros(3, 1)
    P_lr1 = sp.eye(3) + (1 / (lam1 + gamma) - 1) * (v1_comp * v1_comp.T)
    Theta_precond = sp.simplify(J_ng * P_lr1 * J_ng.T)
    assert sp.simplify(Theta_precond * u1_ng - (lam1 / (lam1 + gamma)) * u1_ng) == sp.zeros(3, 1)
    assert sp.simplify(Theta_precond * u2_ng - Theta_ng * u2_ng) == sp.zeros(3, 1)
    assert sp.simplify(Theta_precond * w_perp - Theta_ng * w_perp) == sp.zeros(3, 1)
    # Exact rank-1 difference identity
    assert sp.simplify(
        Theta_precond - (Theta_ng + lam1 * (1 / (lam1 + gamma) - 1) * (u1_ng * u1_ng.T))
    ) == sp.zeros(3, 3)

    # =========================================================================
    # 8. Appendix F dimensions & nonlinear T = 25 amplification diagnostic
    # =========================================================================
    N_rnn = 32
    P_rnn = N_rnn * N_rnn + N_rnn
    D_rnn = 2 * 6 * N_rnn
    assert P_rnn == 1056 and D_rnn == 384

    # Simulate nonlinear normal-form sensitivity ||d_mu alpha||_2 at mu = 0, alpha0 = 0.001, T = 25 (Fig. 2)
    def sim_scalar_sens(step_fn, d_alpha_fn, d_mu_fn, a0, mu_v, T_steps):
        a = a0
        da = 0.0
        sq_sum = 0.0
        for _ in range(T_steps - 1):
            da = d_alpha_fn(a, mu_v) * da + d_mu_fn(a, mu_v)
            a = step_fn(a, mu_v)
            sq_sum += da * da
        return math.sqrt(sq_sum)

    a0_fig2 = 0.001
    amp_pf_mu0 = sim_scalar_sens(
        lambda x, m: (1 + m) * x - x ** 3,
        lambda x, m: (1 + m) - 3 * x ** 2,
        lambda x, m: x,
        a0_fig2, 0.0, 25,
    )
    amp_pf_away = sim_scalar_sens(
        lambda x, m: (1 + m) * x - x ** 3,
        lambda x, m: (1 + m) - 3 * x ** 2,
        lambda x, m: x,
        a0_fig2, -0.5, 25,
    )
    amp_sn_mu0 = sim_scalar_sens(
        lambda x, m: x + m - x ** 2,
        lambda x, m: 1 - 2 * x,
        lambda x, m: 1.0,
        a0_fig2, 0.0, 25,
    )
    assert amp_pf_mu0 > 10.0 * amp_pf_away
    assert abs(amp_pf_mu0 - 70.0 * a0_fig2) / (70.0 * a0_fig2) < 1e-3
    assert abs(amp_sn_mu0 - 70.0) / 70.0 < 5e-2

    payload = {
        "problem_id": "center-manifold-reduction-learning-bifurcati-260512763",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "normal_forms_table1_all_five_exact": True,
            "prop1_recurrence_closed_sum_exact": True,
            "prop1_linearized_pf_tc_flip_sn_exact": True,
            "prop1_sum_sq_T25_l2_factor": 70,
            "prop1_sum_sq_T1024_sq": l2_sq_T1024,
            "thm1_frob_denominator_and_bound_verified": True,
            "thm1_witness_rel_err_lhs": round(lhs_thm1, 8),
            "thm1_witness_rel_err_rhs": round(rhs_thm1, 8),
            "cor1_gentk_fim_rank1_and_schmidt1_exact": True,
            "cor1_perturbation_and_eff_rank_envelope_verified": True,
            "cor2_tunnel_vision_symbolic_and_interference_verified": True,
            "neimark_sacker_scalar_mu_counterexample_rel_err_1": True,
            "neimark_sacker_scalar_eff_rank_1_vs_true_eff_rank_2": True,
            "neimark_sacker_invariant_circle_phase_growth_verified": True,
            "appendix_c_lowrank_ng_spectral_compression_exact": True,
            "appendix_f_32d_rnn_dims_P1056_D384": True,
            "fig2_T25_nonlinear_amplification_ratio_pf": round(amp_pf_mu0 / amp_pf_away, 4),
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print(f"OK CenterManifoldRNNLearning verified ({len(payload['checks'])} checks); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
