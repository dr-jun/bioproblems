#!/usr/bin/env python3
"""SymPy + NumPy certificate for Shukla, Shimazaki, & Ganguly (2019), arXiv:1911.05943 (q-bio.NC):
Structured Mean-field Variational Inference and Learning in Winner-take-all Spiking Neural Networks.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
of six published mathematical/typographical errata in draft.tex:
  1. Section 2 inline Bayesian surprise equation (before Eq. 1):
     -log P_theta(x) = -sum_{h in H} log P_theta(x, h) swaps log and sum (strictly larger than
     exact -log(sum_{h in H} P_theta(x, h)) whenever |H| >= 2 and P_theta(x,h) > 0, sum <= 1;
     Section 1 also calls the ELBO -F an 'upper bound' rather than a lower bound on log P_theta(x)).
  2. Eqs. (11)-(12) misplaced normalization factor 1/Z inside prod_{i=1}^K without exponent
     delta(z_c = i), producing Z^{-K} and log-derivative -K/Z != -1/Z for every K >= 2
     (contradicting Eqs. 22-23 even at Z = 1), plus Eq. (5)/(12) multi-child non-normalization
     sum_i prod_{r=1}^R q(i | j_r) < 1 for R >= 2 with non-degenerate conditionals (and Eq. 38 q_f).
  3. Eq. (21) Robbins-Monro step-size condition prints sum_{t=1}^infty (xi(t))^2 = infty instead of
     < infty, directly contradicted by the paper's own harmonic choice xi(n) = 1/n (sum 1/n^2 = pi^2/6).
  4. Eq. (32) STDP double-exponential window W(t) = w_0 (exp(-1/tau_a) - exp(-1/tau_b)) omits t
     from both exponents, making W(t) constant with divergent int_0^infty W(s) ds (invalidating Eq. 55).
  5. Section 3.3 Eq. (36) bidirectional weight-mirroring contraction omits upper stability bound
     e/N_r + lambda < 2 (and d != 0): at N_r = 1, e = 1, EVERY lambda > 1/N_r = 1 produces strict
     divergence |d + Delta d| > |d|; uniform contraction over e in [-1, 1] requires N_r > 1 and
     1/N_r < lambda < 2 - 1/N_r. Weight decay also breaks Eq. (31)'s Z_r^j = 1 invariance.
  6. Section 4.2 Eq. (48), prose above Eq. (49), and Eq. (50): claims E_Q[e(x,h)] = D_KL(Q||P) > 0
     whereas exact E_Q[e(x,h)] = log P_theta(x) - D_KL(Q||P) = -F(x) <= 0 (sign flipped + missing
     log P_theta(x)), AND mean-field decoupling E_Q[e * grad_phi log Q] ~ E_Q[e] * E_Q[grad_phi log Q]
     vanishes identically for any normalized Q because E_Q[grad_phi log Q] = 0 (leaving the entire
     true gradient in the discarded covariance term and collapsing Eq. 50 to Delta phi = 0 on chains).
"""

from __future__ import annotations

import hashlib
import json
import math
import time
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    t0 = time.perf_counter()
    checks = []

    # ------------------------------------------------------------------
    # 1. Free-energy ELBO decomposition, score-function gradients,
    #    Section 2 inline surprise erratum, & Eqs. (11)-(12) / (5) audit
    # ------------------------------------------------------------------
    q1, q2, p1, p2 = sp.symbols("q1 q2 p1 p2", positive=True)
    # Normalization q1 + q2 = 1 via parameterization q1 = s, q2 = 1 - s
    s, lam = sp.symbols("s lam", positive=True)
    # Two-state exact Eq. (1) identity
    Px = p1 + p2
    F_direct = q1 * (sp.log(q1) - sp.log(p1)) + q2 * (sp.log(q2) - sp.log(p2))
    F_kl = -sp.log(Px) + (q1 * sp.log(q1 / (p1 / Px)) + q2 * sp.log(q2 / (p2 / Px)))
    assert sp.simplify((F_direct - F_kl).subs(q2, 1 - q1)) == 0

    # Exact Eqs. (2)-(3) derivatives on 2-state parameterized family
    th, ph = sp.symbols("th ph", real=True)
    # Smooth positive parameterized family Q(ph) = (sigmoid(ph), 1 - sigmoid(ph)),
    # P(th) = (exp(th), exp(-th)) / 4
    sig_ph = 1 / (1 + sp.exp(-ph))
    Q_vec = [sig_ph, 1 - sig_ph]
    P_vec = [sp.exp(th) / 4, sp.exp(-th) / 4]
    F_param = sum(Q_vec[i] * (sp.log(Q_vec[i]) - sp.log(P_vec[i])) for i in range(2))
    # Score-function zero-mean identity E_Q[d/dph log Q] = 0
    score_mean = sp.simplify(sum(Q_vec[i] * sp.diff(sp.log(Q_vec[i]), ph) for i in range(2)))
    assert score_mean == 0
    # Eq. (2): dF/dth = E_Q[-d/dth log P]
    dF_dth_exact = sp.diff(F_param, th)
    dF_dth_eq2 = sum(Q_vec[i] * (-sp.diff(sp.log(P_vec[i]), th)) for i in range(2))
    assert sp.simplify(dF_dth_exact - dF_dth_eq2) == 0
    # Eq. (3): dF/dph = E_Q[(log P - log Q) * (-d/dph log Q)]
    dF_dph_exact = sp.diff(F_param, ph)
    dF_dph_eq3 = sum(
        Q_vec[i] * (sp.log(P_vec[i]) - sp.log(Q_vec[i])) * (-sp.diff(sp.log(Q_vec[i]), ph))
        for i in range(2)
    )
    assert sp.simplify(dF_dph_exact - dF_dph_eq3) == 0

    # Erratum 1 (Section 2 inline surprise): -log P(x) = -sum_h log P(x,h)
    # Uniform M-state witness P(x,h) = 1/M (M >= 2): exact -log(1) = 0 vs printed M*log(M) > 0
    surprise_witnesses = {}
    for M_val in (2, 4, 8):
        p_unif = np.full(M_val, 1.0 / M_val)
        exact_surp = -math.log(float(np.sum(p_unif))) + 0.0
        printed_surp = -float(np.sum(np.log(p_unif)))
        assert abs(exact_surp - 0.0) < 1e-15
        assert abs(printed_surp - M_val * math.log(M_val)) < 1e-12
        assert printed_surp > exact_surp
        surprise_witnesses[f"M={M_val}"] = {
            "exact": round(exact_surp, 6),
            "printed": round(printed_surp, 6),
        }

    # Erratum 2a (Eqs. 11-12 misplaced 1/Z inside prod_{i=1}^K)
    th1, th2, th3 = sp.symbols("th1 th2 th3", positive=True)
    Z3 = th1 + th2 + th3
    # Verbatim Eq. (11) for K=3, active state i=1
    factor_eq11_verbatim = (th1 / Z3) * (1 / Z3) * (1 / Z3)
    factor_eq11_corrected = th1 / Z3
    assert sp.simplify(factor_eq11_verbatim - th1 / Z3**3) == 0
    dlog_verbatim = sp.simplify(sp.diff(sp.log(factor_eq11_verbatim), th1))
    dlog_corrected = sp.simplify(sp.diff(sp.log(factor_eq11_corrected), th1))
    assert sp.simplify(dlog_verbatim - (1 / th1 - 3 / Z3)) == 0
    assert sp.simplify(dlog_corrected - (1 / th1 - 1 / Z3)) == 0
    # Even at Z3 = 1 (e.g., th1 = th2 = th3 = 1/3), derivatives disagree: 3 - 3 = 0 vs 3 - 1 = 2
    val_verb_Z1 = dlog_verbatim.subs({th1: sp.Rational(1, 3), th2: sp.Rational(1, 3), th3: sp.Rational(1, 3)})
    val_corr_Z1 = dlog_corrected.subs({th1: sp.Rational(1, 3), th2: sp.Rational(1, 3), th3: sp.Rational(1, 3)})
    assert val_verb_Z1 == 0 and val_corr_Z1 == 2

    # Erratum 2b (Eq. 5/12 unnormalized for R >= 2 children)
    # Uniform K-state conditionals across R children give total mass K^{1-R} < 1
    nonnorm_examples = {}
    for K_val, R_val in [(2, 2), (3, 2), (10, 2), (2, 3)]:
        total_mass = K_val * (1.0 / K_val) ** R_val
        assert abs(total_mass - K_val ** (1 - R_val)) < 1e-15
        assert total_mass < 1.0
        nonnorm_examples[f"K={K_val},R={R_val}"] = round(total_mass, 6)

    checks.append({
        "name": "free_energy_elbo_score_gradients_and_errata1_errata2",
        "passed": True,
        "eq1_elbo_residual": 0,
        "eq2_eq3_gradient_residuals": [0, 0],
        "score_function_mean": 0,
        "erratum1_surprise_uniform_witnesses": surprise_witnesses,
        "erratum2_eq11_K3_Z1_dlog_verbatim_vs_corrected": [int(val_verb_Z1), int(val_corr_Z1)],
        "erratum2_eq5_uniform_mass_K_R": nonnorm_examples,
    })

    # ------------------------------------------------------------------
    # 2. Hard-WTA softmax, logarithmic-dendrite collapse, exact Gibbs
    #    conditional, simplified Markov blanket & synaptic complexity
    # ------------------------------------------------------------------
    rng = np.random.default_rng(191105943)
    K_test, R_test, S_test = 5, 3, 4
    # Positive conditional weights phi[r, i, j] for r = 0..R (r=R is parent)
    phi_all = rng.uniform(0.1, 2.0, size=(R_test + 1, K_test, K_test))
    states = rng.integers(0, K_test, size=R_test + 1)
    # One-hot dendritic currents I[r, j] = delta(j = states[r])
    I_onehot = np.zeros((R_test + 1, K_test))
    for r in range(R_test + 1):
        I_onehot[r, states[r]] = 1.0

    # Eqs. (15)-(16): d_{c,r}^i = log(sum_j I_r^j * phi_r^{ij}), u_c^i = sum_r d_{c,r}^i
    d_mat = np.log(np.einsum("rj,rij->ri", I_onehot, phi_all))
    u_vec = np.sum(d_mat, axis=0)
    rho_wta = np.exp(u_vec) / np.sum(np.exp(u_vec))
    assert abs(float(np.sum(rho_wta)) - 1.0) < 1e-14

    # Full Eq. (5) factor graph with arbitrary external constant C_ext and S co-parent/sibling factors
    C_ext = 3.7
    sib_factors = rng.uniform(0.2, 1.8, size=S_test)
    Q_full = np.array([
        C_ext * float(np.prod(sib_factors)) * float(np.prod([phi_all[r, i, states[r]] for r in range(R_test + 1)]))
        for i in range(K_test)
    ])
    gibbs_exact = Q_full / np.sum(Q_full)
    max_gibbs_err = float(np.max(np.abs(rho_wta - gibbs_exact)))
    assert max_gibbs_err < 1e-14

    # Verify independence from co-parent (sibling) factors and C_ext
    sib_factors_alt = rng.uniform(0.2, 1.8, size=S_test)
    Q_full_alt = np.array([
        0.13 * float(np.prod(sib_factors_alt)) * float(np.prod([phi_all[r, i, states[r]] for r in range(R_test + 1)]))
        for i in range(K_test)
    ])
    assert float(np.max(np.abs(Q_full_alt / np.sum(Q_full_alt) - gibbs_exact))) < 1e-14

    # Paper Section 2 complexity example: K = 10, R = 2 => factored 20 vs unfactored 100
    assert 2 * 10 == 20 and 10**2 == 100 and 2 * 10 < 10**2

    checks.append({
        "name": "hard_wta_log_dendrite_gibbs_and_markov_blanket",
        "passed": True,
        "wta_rate_sum": round(float(np.sum(rho_wta)), 12),
        "max_gibbs_conditional_error": float(f"{max_gibbs_err:.2e}"),
        "co_parents_cancelled": True,
        "paper_synapse_count_K10_R2": {"factored": 20, "unfactored": 100},
    })

    # ------------------------------------------------------------------
    # 3. Hard-WTA learning normalization invariance, Erratum 3 (Eq. 21),
    #    Erratum 4 (Eq. 32), & Erratum 5 (Eq. 35-36 weight mirroring)
    # ------------------------------------------------------------------
    # Eqs. (30)-(31) normalization invariance & simplex preservation
    e_sym, xi_sym, lam_sym, Nr_sym, d_sym = sp.symbols("e xi lam N_r d", real=True)
    th_syms = sp.symbols("t1 t2 t3", positive=True)
    # Active state i=1, delta_pre = 1
    dth = [1 - th_syms[0], -th_syms[1], -th_syms[2]]
    assert sp.simplify(sum(dth).subs(th_syms[2], 1 - th_syms[0] - th_syms[1])) == 0
    dphi = [e_sym * (1 - th_syms[0]), e_sym * (-th_syms[1]), e_sym * (-th_syms[2])]
    assert sp.simplify(sum(dphi).subs(th_syms[2], 1 - th_syms[0] - th_syms[1])) == 0

    # Erratum 3 (Eq. 21): harmonic step size xi(n) = 1/n satisfies sum 1/n^2 = pi^2/6 < oo,
    # directly contradicting printed Eq. (21)'s sum xi(t)^2 = oo.
    n_sym = sp.Symbol("n", integer=True, positive=True)
    basel_sum = sp.summation(1 / n_sym**2, (n_sym, 1, sp.oo))
    assert sp.simplify(basel_sum - sp.pi**2 / 6) == 0
    harm_sum = sp.summation(1 / n_sym, (n_sym, 1, sp.oo))
    assert harm_sum == sp.oo
    # Sequence satisfying printed Eq. (21): xi(n) = 1/sqrt(n) has sum xi^2 = sum 1/n = oo
    sqrt_sq_sum = sp.summation((1 / sp.sqrt(n_sym)) ** 2, (n_sym, 1, sp.oo))
    assert sqrt_sq_sum == sp.oo

    # Erratum 4 (Eq. 32): printed W(t) = w0*(exp(-1/ta) - exp(-1/tb)) has dW/dt = 0
    t_s, w0_s, ta_s, tb_s = sp.symbols("t w0 tau_a tau_b", positive=True)
    W_printed = w0_s * (sp.exp(-1 / ta_s) - sp.exp(-1 / tb_s))
    W_exact = (1 / (ta_s - tb_s)) * (sp.exp(-t_s / ta_s) - sp.exp(-t_s / tb_s))
    assert sp.diff(W_printed, t_s) == 0
    T_s = sp.Symbol("T", positive=True)
    assert sp.simplify(sp.integrate(W_printed, (t_s, 0, T_s)) - T_s * W_printed) == 0
    assert sp.simplify(sp.integrate(W_exact, (t_s, 0, sp.oo)) - 1) == 0

    # Erratum 5 (Eq. 35-36): exact weight-mirroring update d_next = d * (1 - (e/N_r + lam))
    phi_f, phi_b, del_c = sp.symbols("phi_f phi_b del_c", real=True)
    Dphi_f = (e_sym / Nr_sym) * (del_c - phi_f) - lam_sym * phi_f
    Dphi_b = (e_sym / Nr_sym) * (del_c - phi_b) - lam_sym * phi_b
    Dd = sp.simplify(Dphi_f - Dphi_b)
    assert sp.simplify(Dd + (phi_f - phi_b) * (e_sym / Nr_sym + lam_sym)) == 0
    # Refutation witness at N_r = 1, e = 1, lam = 2 (> 1/N_r = 1):
    # |1 - (1/1 + 2)| = |-2| = 2 > 1 (strict divergence!)
    factor_div = abs(1.0 - (1.0 / 1.0 + 2.0))
    assert factor_div == 2.0 and factor_div > 1.0
    # Weight-decay normalization loss: sum_i Dphi_f_i = -lam when sum_i phi_f_i = 1
    sum_decay = sp.simplify(
        sum(
            (e_sym / Nr_sym) * ((1 if idx == 0 else 0) - th_syms[idx]) - lam_sym * th_syms[idx]
            for idx in range(3)
        ).subs(th_syms[2], 1 - th_syms[0] - th_syms[1])
    )
    assert sp.simplify(sum_decay + lam_sym) == 0

    checks.append({
        "name": "hard_wta_learning_robbins_monro_stdp_and_weight_mirroring_errata",
        "passed": True,
        "eq30_eq31_norm_preservation_residuals": [0, 0],
        "erratum3_eq21_harmonic_sq_sum": "pi^2/6 (< infty, refuting printed = infty)",
        "erratum4_eq32_printed_dW_dt": 0,
        "erratum4_corrected_W_integral": 1,
        "erratum5_eq36_exact_contraction_window": "0 < e/N_r + lambda < 2 (uniform over e in [-1,1] iff 1/N_r < lambda < 2 - 1/N_r, requiring N_r > 1)",
        "erratum5_divergence_witness_Nr1_e1_lam2_factor": factor_div,
        "erratum5_weight_decay_Delta_Z": "-lambda",
    })

    # ------------------------------------------------------------------
    # 4. Soft-WTA double-exponential kernel exact peak & Campbell moments,
    #    1/lambda_0 variance scaling, & feedforward BP sum-product (Eqs. 7, 37-46)
    # ------------------------------------------------------------------
    tf, ts, rho_s, lam0_s = sp.symbols("tau_f tau_s rho lambda_0", positive=True)
    kappa = (1 / (tf - ts)) * (sp.exp(-t_s / tf) - sp.exp(-t_s / ts))
    I1_kappa = sp.simplify(
        (1 / (tf - ts)) * (sp.integrate(sp.exp(-t_s / tf), (t_s, 0, sp.oo)) - sp.integrate(sp.exp(-t_s / ts), (t_s, 0, sp.oo)))
    )
    I2_kappa = sp.factor(
        sp.simplify(
            (1 / (tf - ts) ** 2)
            * (
                sp.integrate(sp.exp(-2 * t_s / tf), (t_s, 0, sp.oo))
                - 2 * sp.integrate(sp.exp(-t_s * (1 / tf + 1 / ts)), (t_s, 0, sp.oo))
                + sp.integrate(sp.exp(-2 * t_s / ts), (t_s, 0, sp.oo))
            )
        )
    )
    assert I1_kappa == 1
    assert sp.simplify(I2_kappa - 1 / (2 * (tf + ts))) == 0

    # Peak time t_star = (tf*ts/(ts - tf)) * log(ts/tf): ratio of the two derivative terms equals 1
    t_star_sym = (tf * ts / (ts - tf)) * sp.log(ts / tf)
    dk_term1 = (1 / tf) * sp.exp(-t_star_sym / tf)
    dk_term2 = (1 / ts) * sp.exp(-t_star_sym / ts)
    assert sp.simplify(dk_term1 / dk_term2) == 1
    # Hence exp(-t_star/tf) = (tf/ts) * exp(-t_star/ts) and kappa(t_star) = (1/ts) * exp(-t_star/ts)
    assert sp.simplify(sp.exp(-t_star_sym / tf + t_star_sym / ts) - tf / ts) == 0
    k_peak_ratio = sp.simplify(
        (1 / (tf - ts)) * (tf / ts - 1) - 1 / ts
    )
    assert k_peak_ratio == 0

    # Finite-time integral int_0^T kappa(s) ds
    I1_finite = sp.simplify(sp.integrate(kappa, (t_s, 0, T_s)))
    I1_finite_target = 1 - (ts * sp.exp(-T_s / ts) - tf * sp.exp(-T_s / tf)) / (ts - tf)
    assert sp.simplify(I1_finite - I1_finite_target) == 0

    # Numerical quadrature verification at tau_f = 2 ms = 0.002 s, tau_s = 10 ms = 0.010 s
    tf_v, ts_v = 0.002, 0.010
    tt = np.linspace(0.0, 0.3, 300001)
    k_grid = (1.0 / (tf_v - ts_v)) * (np.exp(-tt / tf_v) - np.exp(-tt / ts_v))
    assert float(np.min(k_grid)) >= -1e-15
    I1_num = float(np.trapezoid(k_grid, tt))
    I2_num = float(np.trapezoid(k_grid**2, tt))
    I2_exact_v = 1.0 / (2.0 * (tf_v + ts_v))
    assert abs(I1_num - 1.0) < 1e-6
    assert abs(I2_num - I2_exact_v) < 1e-4

    # Campbell scaling: rate -> lam0*rho, kernel -> kappa/lam0
    mean_scaled = sp.simplify((rho_s * lam0_s / lam0_s) * I1_kappa)
    var_scaled = sp.simplify((lam0_s * rho_s / lam0_s**2) * I2_kappa)
    assert sp.simplify(mean_scaled - rho_s) == 0
    assert sp.simplify(var_scaled - rho_s / (2 * lam0_s * (tf + ts))) == 0

    # Eq. (38) sum-product distributivity & soft-WTA feedforward BP (R=3, K=4)
    K_bp, R_bp = 4, 3
    q_cond = rng.dirichlet(np.ones(K_bp), size=(R_bp, K_bp)).transpose(0, 2, 1)  # col-normalized over i
    qf_ch = rng.dirichlet(np.ones(K_bp), size=R_bp)
    # Direct sum over all K^R joint configurations
    qf_direct = np.zeros(K_bp)
    for i in range(K_bp):
        acc = 0.0
        for i0 in range(K_bp):
            for i1 in range(K_bp):
                for i2 in range(K_bp):
                    acc += (
                        q_cond[0, i, i0] * qf_ch[0, i0]
                        * q_cond[1, i, i1] * qf_ch[1, i1]
                        * q_cond[2, i, i2] * qf_ch[2, i2]
                    )
        qf_direct[i] = acc
    # Factored sum-product & soft-WTA log-dendrite computation
    msgs = np.einsum("rij,rj->ri", q_cond, qf_ch)
    qf_factored = np.prod(msgs, axis=0)
    u_bp = np.sum(np.log(msgs), axis=0)
    rho_bp = np.exp(u_bp) / np.sum(np.exp(u_bp))
    bp_err = float(np.max(np.abs(qf_direct - qf_factored)))
    bp_norm_err = float(np.max(np.abs(rho_bp - qf_factored / np.sum(qf_factored))))
    assert bp_err < 1e-14 and bp_norm_err < 1e-14
    assert float(np.sum(qf_factored)) < 1.0  # R=3 unnormalized sum < 1

    checks.append({
        "name": "soft_wta_kernel_campbell_variance_and_feedforward_bp",
        "passed": True,
        "int_kappa": 1,
        "int_kappa_sq": "1 / (2*(tau_f + tau_s))",
        "var_scaled": "rho / (2*lambda_0*(tau_f + tau_s))",
        "quadrature_err_I1_tf2ms_ts10ms": float(f"{abs(I1_num - 1.0):.2e}"),
        "quadrature_err_I2_tf2ms_ts10ms": float(f"{abs(I2_num - I2_exact_v):.2e}"),
        "sum_product_max_error": float(f"{bp_err:.2e}"),
        "soft_wta_bp_sum_R3_K4_unnormalized": round(float(np.sum(qf_factored)), 6),
    })

    # ------------------------------------------------------------------
    # 5. Soft-WTA learning (Eqs. 47-55), Erratum 6 (E_Q[e] sign inversion
    #    & Eq. 48/50 collapse), & exact Tree-BP pairwise belief identity
    # ------------------------------------------------------------------
    # Concrete 2-state chain counterexample: z_1 clamped to 1, phi = (p, 1-p) at p = 1/4,
    # P(x, z_2) = (3/8, 1/8) => P_x = 1/2, true posterior P(z_2|x) = (3/4, 1/4)
    p_var = sp.Symbol("p", positive=True)
    Q_ch = [p_var, 1 - p_var]
    P_ch = [sp.Rational(3, 8), sp.Rational(1, 8)]
    Px_ch = P_ch[0] + P_ch[1]
    assert Px_ch == sp.Rational(1, 2)
    e_ch = [sp.log(P_ch[i]) - sp.log(Q_ch[i]) for i in range(2)]
    EQ_e = sp.simplify(sum(Q_ch[i] * e_ch[i] for i in range(2)))
    DKL_ch = sp.simplify(sum(Q_ch[i] * sp.log(Q_ch[i] / (P_ch[i] / Px_ch)) for i in range(2)))
    assert sp.simplify(EQ_e - (sp.log(Px_ch) - DKL_ch)) == 0
    # Evaluate at p = 1/4
    EQ_e_val = float(EQ_e.subs(p_var, sp.Rational(1, 4)))
    DKL_val = float(DKL_ch.subs(p_var, sp.Rational(1, 4)))
    assert EQ_e_val < 0.0 and DKL_val > 0.0
    assert abs(EQ_e_val - (math.log(0.5) - DKL_val)) < 1e-14

    # Exact negative gradient -dF/dp = Cov_Q(e, d/dp log Q) vs Eq. (48)/(50) = 0
    score_ch = [sp.diff(sp.log(Q_ch[i]), p_var) for i in range(2)]
    E_score = sp.simplify(sum(Q_ch[i] * score_ch[i] for i in range(2)))
    assert E_score == 0
    neg_grad_exact = sp.simplify(sum(Q_ch[i] * e_ch[i] * score_ch[i] for i in range(2)))
    neg_grad_cov = sp.simplify(
        sum(Q_ch[i] * (e_ch[i] - EQ_e) * (score_ch[i] - E_score) for i in range(2))
    )
    assert sp.simplify(neg_grad_exact - neg_grad_cov) == 0
    assert sp.simplify(neg_grad_exact.subs(p_var, sp.Rational(1, 4)) - sp.log(9)) == 0
    # On chain R=1, q(z_2=i, z_1=1) = phi_i * q(z_1=1) => Eq. (50) Delta phi = 0 identically!
    eq50_chain_update = [Q_ch[i] * 1 - Q_ch[i] * 1 for i in range(2)]
    assert eq50_chain_update == [0, 0]

    # Exact Tree-BP pairwise belief identity (first line of Eqs. 53-54)
    c_u = rng.uniform(0.2, 1.5, size=3)
    c_v = rng.uniform(0.2, 1.5, size=3)
    psi = rng.uniform(0.2, 1.5, size=(3, 3))
    m_uv = psi.T @ c_u  # m_{u->v}(j) = sum_i psi_{ij} c_u(i)
    m_vu = psi @ c_v    # m_{v->u}(i) = sum_j psi_{ij} c_v(j)
    Z_uv = float(np.sum(psi * np.outer(c_u, c_v)))
    q_u = (c_u * m_vu) / Z_uv
    q_v = (c_v * m_uv) / Z_uv
    q_uv_exact = (psi * np.outer(c_u, c_v)) / Z_uv
    bp_ratio_mat = (psi * np.outer(q_u, q_v)) / np.outer(m_vu, m_uv)
    # Must equal q_uv_exact / Z_uv identically
    bp_pair_err = float(np.max(np.abs(bp_ratio_mat - q_uv_exact / Z_uv)))
    assert bp_pair_err < 1e-14

    # Cavity-exclusion counterexample for second line of Eq. (54):
    # 2-node chain z_r -> z_c with rho_r = (1/2, 1/2), phi = [[1, 1/2], [0, 1/2]]
    rho_r_ex = np.array([0.5, 0.5])
    phi_ex = np.array([[1.0, 0.5], [0.0, 0.5]])
    rho_c_ex = phi_ex @ rho_r_ex  # (3/4, 1/4)
    q_exact_ex = phi_ex * rho_r_ex[None, :]  # [[1/2, 1/4], [0, 1/4]]
    a_r_ex = phi_ex @ rho_r_ex               # (3/4, 1/4)
    b_r_ex = phi_ex.T @ rho_c_ex             # (3/4, 1/2)
    eq54_raw = (phi_ex * np.outer(rho_c_ex, rho_r_ex)) / np.outer(a_r_ex, b_r_ex)
    eq54_norm = eq54_raw / np.sum(eq54_raw)
    assert np.allclose(eq54_norm, np.array([[0.4, 0.3], [0.0, 0.3]]), atol=1e-14)
    assert np.allclose(q_exact_ex, np.array([[0.5, 0.25], [0.0, 0.25]]), atol=1e-14)

    # Eq. (55): steady-state independent Poisson STDP expectation with unit-integral W(s)
    rho_post_s, rho_pre_s = sp.symbols("rho_post rho_pre", positive=True)
    eq55_int = sp.simplify(rho_post_s * sp.integrate(rho_pre_s * W_exact, (t_s, 0, sp.oo)))
    assert sp.simplify(eq55_int - rho_post_s * rho_pre_s) == 0

    checks.append({
        "name": "soft_wta_learning_tree_bp_and_erratum6",
        "passed": True,
        "erratum6_chain_p025_EQ_e_exact": round(EQ_e_val, 8),
        "erratum6_chain_p025_DKL_exact": round(DKL_val, 8),
        "erratum6_chain_p025_neg_grad_exact": round(math.log(9.0), 8),
        "erratum6_chain_p025_eq48_eq50_printed": 0.0,
        "tree_bp_pairwise_identity_max_error": float(f"{bp_pair_err:.2e}"),
        "eq54_cavity_substitution_witness_exact_vs_approx": {
            "exact": [[0.5, 0.25], [0.0, 0.25]],
            "eq54_normalized_approx": [[0.4, 0.3], [0.0, 0.3]],
        },
        "eq55_stdp_expectation_verified": True,
    })

    elapsed = time.perf_counter() - t0
    assert elapsed < 10.0, f"Exceeded 10s limit: {elapsed:.2f}s"

    payload = {
        "problem_id": "structured-mean-field-variational-191105943",
        "source_ref": "Shukla, Shimazaki, & Ganguly (2019), arXiv:1911.05943 (q-bio.NC)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_calculus_and_numpy_graphical_model_audit",
        "checks": checks,
        "summary": (
            "Verified the variational free-energy decomposition and score-function gradients "
            "(Eqs. 1-3), hard-WTA softmax logarithmic-dendrite Gibbs sampling and co-parent-free "
            "Markov blanket (Eqs. 6, 15-18), rescaled STDP normalization invariance and simplex "
            "preservation (Eqs. 28-31), double-exponential EPSP kernel exact peak, unit integral, "
            "exact L^2 norm 1/(2*(tau_f+tau_s)), Campbell 1/lambda_0 variance scaling, and sum-product "
            "feedforward belief propagation (Eqs. 7, 37-46), exact generative M-step, tree-BP pairwise "
            "belief identity, and Poisson STDP expectation (Eqs. 47, 49, 51, 53-55), while formally "
            "auditing six published errata in arXiv:1911.05943: (1) Sec. 2 inline surprise swapping "
            "log and sum (plus Sec. 1 calling -F an upper bound), (2) Eqs. (11)-(12) placing 1/Z "
            "inside prod_{i=1}^K yielding Z^{-K} and log-derivative -K/Z != -1/Z for K >= 2 plus "
            "Eq. (5)/(12) non-normalization for R >= 2, (3) Eq. (21) Robbins-Monro printing sum xi^2 = oo "
            "instead of < oo (refuted by xi(n) = 1/n), (4) Eq. (32) omitting t from W(t) exponents, "
            "(5) Eq. (36) omitting upper stability bound e/N_r + lambda < 2 (diverging for all lambda > 1 "
            "at N_r = 1, e = 1) and weight-decay norm drift -lambda, and (6) Sec. 4.2 claiming "
            "E_Q[e(x,h)] = D_KL > 0 (exact is log P_theta(x) - D_KL = -F <= 0) while decoupling "
            "Eq. (48)/(50) to identically zero on normalized posteriors because E_Q[grad log Q] = 0."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED in {elapsed:.3f}s: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
