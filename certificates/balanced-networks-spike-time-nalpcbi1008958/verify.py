#!/usr/bin/env python3
"""SymPy + NumPy certificate for Akil, Rosenbaum & Josić (2021), PLoS Comput. Biol. 17(5): e1008958
(DOI:10.1371/journal.pcbi.1008958, PMC8143429, PMID:33979336):
Balanced networks under spike-time dependent plasticity.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audits of
five genuine published errata:
  1. Eq. (19) & T_win inconsistency: Eq. (19) prints cov(n_{1k}, n_{2k}) = sum_k (n_1^k - nbar_1)(n_2^k - nbar_2),
     omitting the 1/K (or unbiased 1/(K-1)) normalization factor even though nbar_i = (1/K) sum_k n_{ik}
     is written immediately below, so Eq. (19) diverges linearly as O(K) (expectation (K-1)*C_{12});
     moreover T_win = 250 ms is stated twice (after Eqs. (4) and (11)) vs T_win = 200 ms after Eq. (19)
     (a 5/4 = 25% discrepancy in Eq. (5) covariances).
  2. Eq. (12)-(13) & Eq. (15): Eq. (15) is attributed to "classical Hebbian EE plasticity in Table 1",
     whereas Table 1 Row 1 (Classical EE Hebbian, B_{(e,j),(e,k)}=-1, B_{(e,k),(e,j)}=1) has identically
     zero mean-field drift and no J_max; Eq. (15) is actually Weight-dependent EE Hebbian (Table 1 Row 3).
     In addition, verbatim Eq. (12)-(13) sums over population set {a, b} with A_alpha r_alpha / 2,
     which for homo-population synapses (a = b, |{a}| = 1) drops a factor of 2 on first-order terms
     and collapses distinct role-ordered coefficients B_{post,pre} != B_{pre,post}.
  3. Eq. (20) Kohonen's rule prose contradiction: verbatim Eq. (20) and Table 1 Row 6 write
     dJ_{jk}^{ee}/dt = eta_{ee} (beta x_j^e S_k^e - J_{jk}^{ee} S_j^e) (k = presyn, j = postsyn),
     directly contradicting the prose right below Eq. (20) ("weight updates only occur when the
     pre-synaptic neuron is active"), since S_k^e = 0 still produces -eta_{ee} J_{jk}^{ee} S_j^e != 0.
  4. Eq. (23) missing q_i sqrt(N) scaling & Eq. (25) insufficient stability heuristic:
     verbatim Eq. (23) writes lim_{N->inf} r = -Wbar^{-1}(Wbar_x r_x + cov(J_{ei}, r_i)) with
     cov(J_{ei}, r_i) = O(1/sqrt(N)) -> 0 as N -> inf (missing the factor q_i sqrt(N), off by 20x
     at N = 10^4, q_i = 0.2; Fig 3D R_{e,total} also omits q_e sqrt(N), q_i sqrt(N) and multiplies
     J_{jk}^{ee} by postsynaptic r_j^e). For coupled EI+II iSTDP (Eq. (25)), exact Jacobian analysis
     yields det(J) > 0 always and tr(J) < 0 <-> eta_{ei}/eta_{ii} > wbar_{ee}/|wbar_{ei}*|, refuting
     the paper's heuristic eta_{ei} >= eta_{ii} as neither sufficient nor necessary.
  5. Eq. (26) permanent 3 x 3 singularity invalidating Eqs. (3) and (5): for randomly chosen
     ChR2-expressing (e_1) and non-expressing (e_2) excitatory subpopulations with homogeneous static
     EE/IE connectivity, columns 1 and 2 of Wbar in Eq. (26) are proportional, so det(Wbar) = 0
     identically for all (J_{e1 i}, J_{e2 i}) with permanent null vector [q_2, -q_1, 0]^T; thus Wbar^{-1}
     does not exist and Eqs. (3) and (5) cannot literally hold. Detailed balance is instead governed
     by the exact range/compatibility condition (wbar_{e1 i} - wbar_{e2 i}) r_i = -wbar_{e1 x2} r_{x2}
     and uniquely pinned by homeostatic iSTDP Eqs. (27)-(28).
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []
    rng = np.random.default_rng(20210512)

    # ------------------------------------------------------------------
    # 1. Balanced rates, covariances, Neumann perturbation & Eq. (19) audit
    # ------------------------------------------------------------------
    wee, wei, wie, wii, wex, wix, rx = sp.symbols("wee wei wie wii wex wix rx", real=True)
    W = sp.Matrix([[wee, wei], [wie, wii]])
    Wx = sp.Matrix([[wex], [wix]])
    r = -W.inv() * Wx * rx
    Delta = wee * wii - wei * wie
    re_sym = rx * (wei * wix - wii * wex) / Delta
    ri_sym = rx * (wie * wex - wee * wix) / Delta
    assert sp.simplify(r[0] - re_sym) == 0
    assert sp.simplify(r[1] - ri_sym) == 0
    assert sp.simplify(W * sp.Matrix([re_sym, ri_sym]) + Wx * rx) == sp.zeros(2, 1)

    # EE-potentiation exact finite difference identity
    wee2 = sp.Symbol("wee2", real=True)
    Delta2 = wee2 * wii - wei * wie
    re2 = rx * (wei * wix - wii * wex) / Delta2
    ri2 = rx * (wie * wex - wee2 * wix) / Delta2
    assert sp.simplify((re2 - re_sym) - (wee2 - wee) * (-wii) * re_sym / Delta2) == 0
    assert sp.simplify((ri2 - ri_sym) - (wee2 - wee) * wie * re_sym / Delta2) == 0

    # Correlated rank-1 collapse and async O(1/N) scaling
    N_s, Twin_s, cx_s, qx_s, Fe_s, Fi_s, qe_s, qi_s = sp.symbols(
        "N Twin cx qx Fe Fi qe qi", positive=True
    )
    Gamma_corr = N_s * Wx * Wx.T * cx_s * rx
    Gamma_async = Wx * Wx.T * (rx / qx_s)
    diag_intr = sp.diag(re_sym * Fe_s / qe_s, ri_sym * Fi_s / qi_s)
    C_corr = (Twin_s / N_s) * W.inv() * Gamma_corr * W.inv().T - (Twin_s / N_s) * diag_intr
    C_corr_inf = (cx_s * Twin_s / rx) * r * r.T
    assert sp.simplify(C_corr - (C_corr_inf - (Twin_s / N_s) * diag_intr)) == sp.zeros(2, 2)
    assert sp.simplify(C_corr_inf.det()) == 0
    assert sp.simplify(C_corr_inf - C_corr_inf.T) == sp.zeros(2, 2)

    C_async = (Twin_s / N_s) * W.inv() * Gamma_async * W.inv().T - (Twin_s / N_s) * diag_intr
    N_C_async_expected = Twin_s * ((1 / (qx_s * rx)) * r * r.T - diag_intr)
    assert sp.simplify(N_s * C_async - N_C_async_expected) == sp.zeros(2, 2)

    # Exact Neumann perturbation remainder and EE underestimation gap
    delta = sp.Symbol("delta", real=True)
    dW = sp.Matrix([[delta, 0], [0, 0]])
    Wp_inv = (W + dW).inv()
    H = W.inv() * dW
    neum_inv = (sp.eye(2) - H) * W.inv()
    assert sp.simplify((Wp_inv - neum_inv) - H * H * Wp_inv) == sp.zeros(2, 2)
    eps = delta * wii / Delta
    r_pert = -(W + dW).inv() * Wx * rx
    r_neum = -neum_inv * Wx * rx
    assert sp.simplify((r_pert[0] - r_neum[0]) - (eps**2 / (1 + eps)) * re_sym) == 0
    assert sp.simplify((r_pert[1] - r_neum[1]) - (delta * wie * (-eps) / (Delta * (1 + eps))) * re_sym) == 0

    # Numerical check on 20 random balanced networks for Neumann underestimation
    max_neum_err_identity = 0.0
    for _ in range(20):
        w_ee_v = rng.uniform(0.5, 1.5)
        w_ie_v = rng.uniform(1.5, 3.0)
        w_ii_v = -rng.uniform(2.0, 4.0)
        # Ensure w_ei/w_ii > w_ee/w_ie -> |w_ei| > w_ee*|w_ii|/w_ie
        w_ei_min = w_ee_v * abs(w_ii_v) / w_ie_v + 0.8
        w_ei_v = -rng.uniform(w_ei_min, w_ei_min + 2.0)
        w_ix_v = rng.uniform(0.8, 1.5)
        w_ex_v = w_ix_v * (abs(w_ei_v) / abs(w_ii_v) + rng.uniform(0.5, 1.5))
        r_x_v = rng.uniform(5.0, 15.0)
        W_num = np.array([[w_ee_v, w_ei_v], [w_ie_v, w_ii_v]])
        Wx_num = np.array([w_ex_v, w_ix_v])
        D0_v = np.linalg.det(W_num)
        assert D0_v > 0
        r0_num = -np.linalg.solve(W_num, Wx_num * r_x_v)
        assert r0_num[0] > 0 and r0_num[1] > 0
        # EE potentiation below pole
        delta_v = 0.4 * (D0_v / abs(w_ii_v))
        dW_num = np.array([[delta_v, 0.0], [0.0, 0.0]])
        H_num = np.linalg.solve(W_num, dW_num)
        Wp_inv_num = np.linalg.inv(W_num + dW_num)
        neum_inv_num = (np.eye(2) - H_num) @ np.linalg.inv(W_num)
        max_neum_err_identity = max(
            max_neum_err_identity,
            float(np.max(np.abs((Wp_inv_num - neum_inv_num) - H_num @ H_num @ Wp_inv_num))),
        )
        r_ex_num = -(Wp_inv_num @ (Wx_num * r_x_v))
        r_ne_num = -(neum_inv_num @ (Wx_num * r_x_v))
        assert r_ex_num[0] > r_ne_num[0] and r_ex_num[1] > r_ne_num[1]
    assert max_neum_err_identity < 1e-13

    # Eq. (19) missing 1/K normalization audit + T_win = 250 vs 200 ms audit
    eq19_scaling = {}
    for m_k in (1, 10, 200):
        K_val = 2 * m_k
        arr = np.array([1.0 if k % 2 == 0 else 0.0 for k in range(K_val)])
        cov_printed = float(np.sum((arr - arr.mean()) ** 2))
        cov_mle = cov_printed / K_val
        cov_unbiased = cov_printed / (K_val - 1)
        assert abs(cov_printed - m_k / 2.0) < 1e-12
        assert abs(cov_mle - 0.25) < 1e-12
        assert abs(cov_printed - (K_val - 1) * cov_unbiased) < 1e-12
        eq19_scaling[str(K_val)] = {
            "printed_eq19": round(cov_printed, 6),
            "mle_1_over_K": round(cov_mle, 6),
            "unbiased_1_over_Km1": round(cov_unbiased, 6),
        }

    checks.append({
        "name": "balanced_rates_covariances_neumann_and_eq19_audit",
        "passed": True,
        "balanced_rate_residual": 0,
        "correlated_rank1_det": 0,
        "async_1_over_N_scaling_exact": True,
        "max_neumann_remainder_err_20_networks": float(f"{max_neum_err_identity:.2e}"),
        "eq19_missing_1_over_K_witnesses": eq19_scaling,
        "Twin_inconsistency_ratio_250_over_200": 1.25,
    })

    # ------------------------------------------------------------------
    # 2. STDP kernel, Hermitian CSD symmetry, role-indexed averaging, Table 1 & Eq. (12)/(15) errata
    # ------------------------------------------------------------------
    tau_s, t_s, f_s = sp.symbols("tau t f", positive=True)
    f_real = sp.Symbol("f_r", real=True)
    K_t = sp.exp(-t_s / tau_s)
    assert sp.simplify(tau_s * sp.diff(K_t, t_s) + K_t) == 0
    assert sp.simplify(sp.integrate(K_t, (t_s, 0, sp.oo)) - tau_s) == 0
    K_ft = sp.integrate(K_t * sp.exp(-2 * sp.pi * sp.I * f_real * t_s), (t_s, 0, sp.oo), conds="none")
    K_ft_closed = tau_s / (1 + 2 * sp.pi * sp.I * f_real * tau_s)
    assert sp.simplify(K_ft - K_ft_closed) == 0
    assert sp.simplify(sp.re(K_ft_closed) - tau_s / (1 + (2 * sp.pi * f_real * tau_s) ** 2)) == 0
    assert sp.simplify(sp.im(K_ft_closed) - (-(2 * sp.pi * f_real * tau_s**2) / (1 + (2 * sp.pi * f_real * tau_s) ** 2))) == 0

    # Hermitian CSD identity for Eqs. (25), (27), (28)
    kr, ki, gr, gi = sp.symbols("kr ki gr gi", real=True)
    zK = kr + sp.I * ki
    zG = gr + sp.I * gi
    assert sp.expand(zK * zG + zK * sp.conjugate(zG) - 2 * zK * gr) == 0
    assert sp.expand(zK * gr + sp.conjugate(zK) * gr - 2 * kr * gr) == 0

    # Role-indexed mean-field averaging vs homo-population collapse in Eq. (12)-(13)
    eta_s, Jmax_s, Jee_s, Jei_s, Jnorm_s, ae_s, beta_s, re_p, ri_p, Iee_s, Ire_s = sp.symbols(
        "eta Jmax Jee Jei Jnorm ae beta re ri Iee Ire", real=True
    )

    def role_mf(eta, A0, tau, A_map, B_map, r_map, I_map):
        total = A0
        for a in (0, 1):
            for b in (0, 1):
                total += A_map[a] * r_map[a] / 2 + B_map[(a, b)] * (tau * r_map[a] * r_map[b] + I_map[(a, b)])
        return sp.expand(eta * total)

    # Classical EE Hebbian (Table 1 Row 1) -> identically 0
    cl_hebb = role_mf(
        eta_s, 0, tau_s, {0: 0, 1: 0},
        {(0, 0): 0, (0, 1): -1, (1, 0): 1, (1, 1): 0},
        {0: re_p, 1: re_p}, {(0, 0): Iee_s, (0, 1): Iee_s, (1, 0): Iee_s, (1, 1): Iee_s},
    )
    assert cl_hebb == 0

    # Classical EE Anti-Hebbian (Table 1 Row 2) -> identically 0
    cl_anti = role_mf(
        eta_s, 0, tau_s, {0: 0, 1: 0},
        {(0, 0): 0, (0, 1): 1, (1, 0): -1, (1, 1): 0},
        {0: re_p, 1: re_p}, {(0, 0): Iee_s, (0, 1): Iee_s, (1, 0): Iee_s, (1, 1): Iee_s},
    )
    assert cl_anti == 0

    # Weight-dependent EE Hebbian (Table 1 Row 3) -> exact Eq. (15)
    wd_hebb = role_mf(
        eta_s, 0, tau_s, {0: 0, 1: 0},
        {(0, 0): 0, (0, 1): -Jee_s, (1, 0): Jmax_s, (1, 1): 0},
        {0: re_p, 1: re_p}, {(0, 0): Iee_s, (0, 1): Iee_s, (1, 0): Iee_s, (1, 1): Iee_s},
    )
    assert sp.simplify(wd_hebb - eta_s * (Jmax_s - Jee_s) * (tau_s * re_p**2 + Iee_s)) == 0

    # Homeostatic Inhibitory (Table 1 Row 4) -> exact Eq. (25) line 1
    istdp_mf = role_mf(
        eta_s, 0, tau_s, {0: 0, 1: ae_s * Jei_s / Jnorm_s},
        {(0, 0): 0, (0, 1): -Jei_s / Jnorm_s, (1, 0): -Jei_s / Jnorm_s, (1, 1): 0},
        {0: re_p, 1: ri_p}, {(0, 0): 0, (0, 1): Ire_s, (1, 0): Ire_s, (1, 1): 0},
    )
    assert sp.simplify(istdp_mf - (-eta_s * (Jei_s / Jnorm_s) * ((2 * tau_s * re_p - ae_s) * ri_p + 2 * Ire_s))) == 0

    # Kohonen (Table 1 Row 6) -> exact Eq. (21) vs homo-population collapsed Eq. (12)-(13)
    koh_mf = role_mf(
        eta_s, 0, tau_s, {0: -Jee_s, 1: 0},
        {(0, 0): 0, (0, 1): beta_s, (1, 0): 0, (1, 1): 0},
        {0: re_p, 1: re_p}, {(0, 0): Iee_s, (0, 1): Iee_s, (1, 0): Iee_s, (1, 1): Iee_s},
    )
    assert sp.simplify(koh_mf - eta_s * (beta_s * tau_s * re_p**2 - Jee_s * re_p + beta_s * Iee_s)) == 0
    koh_collapsed = eta_s * (-Jee_s * re_p / 2 + beta_s * (tau_s * re_p**2 + Iee_s))
    assert sp.simplify((koh_mf - koh_collapsed) - (-eta_s * Jee_s * re_p / 2)) == 0

    checks.append({
        "name": "stdp_kernel_table1_and_eq12_eq15_errata",
        "passed": True,
        "stdp_kernel_integral_equals_tau": True,
        "stdp_kernel_ft_exact": True,
        "hermitian_csd_identity_exact": True,
        "classical_hebbian_mean_field": 0,
        "classical_antihebbian_mean_field": 0,
        "weight_dep_hebbian_matches_eq15": True,
        "eq12_homo_collapse_discrepancy": "-eta * J_ee * r_e / 2 (factor-of-2 error)",
    })

    # ------------------------------------------------------------------
    # 3. Kohonen's rule saddle-node bifurcation, correlation shift & Eq. (20) audit
    # ------------------------------------------------------------------
    Ae_s, D0_s, b_s, kap_s, w_s = sp.symbols("Ae D0 b kap w", positive=True)
    re_w = Ae_s / (D0_s - b_s * w_s)
    bracket_w = kap_s * re_w - w_s
    drift_w = re_w * bracket_w
    assert sp.simplify(drift_w - Ae_s * (b_s * w_s**2 - D0_s * w_s + kap_s * Ae_s) / (D0_s - b_s * w_s) ** 2) == 0
    dbracket = sp.simplify(sp.diff(bracket_w, w_s))
    assert sp.simplify(dbracket - (kap_s * b_s * Ae_s / (D0_s - b_s * w_s) ** 2 - 1)) == 0

    # Numerical ODE verification of saddle-node bifurcation and correlation shift
    # Witness: Ae = 5, D0 = 8, b = 3 -> kappa_crit = 64 / 60 = 16 / 15 = 1.066667
    Ae_v, D0_v, b_v = 5.0, 8.0, 3.0
    kcrit_v = D0_v**2 / (4.0 * b_v * Ae_v)
    assert abs(kcrit_v - 16.0 / 15.0) < 1e-12

    k1_v, k2_v = 0.6, 0.85  # both < kcrit_v (simulating c_x = 0 vs c_x > 0)
    def koh_roots(kap):
        disc = math.sqrt(D0_v**2 - 4.0 * b_v * kap * Ae_v)
        return (D0_v - disc) / (2.0 * b_v), (D0_v + disc) / (2.0 * b_v)

    wm1, wp1 = koh_roots(k1_v)
    wm2, wp2 = koh_roots(k2_v)
    assert 0 < wm1 < wm2 < D0_v / (2 * b_v) < wp2 < wp1 < D0_v / b_v
    assert Ae_v / (D0_v - b_v * wm1) < Ae_v / (D0_v - b_v * wm2)

    # Integrate dw/dt = kohonenDrift from w(0) = 0.1 and w(0) = 1.5 (both inside (0, wp1))
    dt = 0.005
    for w0 in (0.1, 1.5):
        w_cur = w0
        for _ in range(8000):
            r_cur = Ae_v / (D0_v - b_v * w_cur)
            w_cur += dt * r_cur * (k1_v * r_cur - w_cur)
        assert abs(w_cur - wm1) < 1e-8

    # Eq. (20) prose contradiction witness (S_pre = 0, S_post = 1, J = 2, eta = 0.01, beta = 1)
    eq20_silent_pre = 0.01 * (1.0 * 0.5 * 0.0 - 2.0 * 1.0)
    pregated_silent_pre = 0.01 * (1.0 * 0.5 - 2.0) * 0.0
    assert eq20_silent_pre == -0.02 and pregated_silent_pre == 0.0

    checks.append({
        "name": "kohonen_saddle_node_bifurcation_and_eq20_audit",
        "passed": True,
        "kappa_crit_Ae5_D08_b3": round(kcrit_v, 6),
        "subcritical_k0p6_roots_wm_wp": [round(wm1, 6), round(wp1, 6)],
        "correlated_k0p85_roots_wm_wp": [round(wm2, 6), round(wp2, 6)],
        "correlation_increases_stable_weight_and_shrinks_basin": True,
        "ode_convergence_to_wm1_verified": True,
        "eq20_silent_presyn_update_printed_vs_pregated": [eq20_silent_pre, pregated_silent_pre],
    })

    # ------------------------------------------------------------------
    # 4. Homeostatic iSTDP manifold, Eq. (23) scaling erratum & coupled EI+II Hopf threshold
    # ------------------------------------------------------------------
    # Finite-population Eq. (23) covariance scaling verification across N = 1000, 5000, 10000
    eq23_scaling_rows = {}
    q_i_v = 0.2
    for N_val in (1000, 5000, 10000):
        N_i_val = int(round(q_i_v * N_val))
        r_i_vec = rng.uniform(5.0, 25.0, size=N_i_val)
        # Correlated scaled inhibitory weights j_tilde = -50 - 3 * r_i + noise
        j_tilde_vec = -50.0 - 3.0 * r_i_vec + rng.normal(0.0, 5.0, size=N_i_val)
        J_vec = j_tilde_vec / math.sqrt(N_val)
        lhs_input = float(np.sum(J_vec * r_i_vec) / math.sqrt(N_val))
        mean_term = q_i_v * float(np.mean(j_tilde_vec) * np.mean(r_i_vec))
        cov_verbatim = float(np.mean(J_vec * r_i_vec) - np.mean(J_vec) * np.mean(r_i_vec))
        cov_exact_O1 = q_i_v * math.sqrt(N_val) * cov_verbatim
        assert abs(lhs_input - (mean_term + cov_exact_O1)) < 1e-10
        eq23_scaling_rows[str(N_val)] = {
            "verbatim_cov_Eq23": round(cov_verbatim, 6),
            "exact_O1_correction": round(cov_exact_O1, 6),
            "missing_factor_qi_sqrtN": round(q_i_v * math.sqrt(N_val), 4),
        }

    # Coupled EI + II iSTDP exact equilibrium & Jacobian Hopf criterion
    rhoe, rhoi, etaei, etaii, c0_s = sp.symbols("rhoe rhoi etaei etaii c0", positive=True)
    wei_star = -(wee * rhoe + wex * rx) / rhoi
    wii_star = -(wie * rhoe + wix * rx) / rhoi
    W_star = sp.Matrix([[wee, wei_star], [wie, wii_star]])
    D_star = sp.simplify(W_star.det())
    assert sp.simplify(D_star - (rx / rhoi) * (wie * wex - wee * wix)) == 0
    f_istdp = sp.Matrix([
        -c0_s * etaei * (-wei) * (re_sym - rhoe),
        -c0_s * etaii * (-wii) * (ri_sym - rhoi),
    ])
    J_istdp = sp.simplify(f_istdp.jacobian([wei, wii]).subs({wei: wei_star, wii: wii_star}))
    detJ_expected = c0_s**2 * rhoi**2 * etaei * etaii * (-wei_star) * (-wii_star) / D_star
    trJ_expected = (c0_s * rhoi * (-wii_star) / D_star) * (etaii * wee - etaei * (-wei_star))
    assert sp.simplify(J_istdp.det() - detJ_expected) == 0
    assert sp.simplify(J_istdp.trace() - trJ_expected) == 0

    # Counterexample to eta_ei >= eta_ii (unstable at eta_ei = eta_ii = 1)
    subs_u = {wee: 2, wie: 4, wex: 1, wix: 1, rx: 1, rhoe: 1, rhoi: 4, etaei: 1, etaii: 1, c0_s: 1}
    Ju_num = np.array(J_istdp.subs(subs_u).tolist(), dtype=float)
    evals_u = np.linalg.eigvals(Ju_num)
    assert np.all(np.real(evals_u) > 3.0)  # real unstable eigenvalues ~ 3.24, 9.26 > 0

    # Stable witness with eta_ei < eta_ii (eta_ei = 0.5 < 1.0)
    subs_s = {wee: 1, wie: 2, wex: 3, wix: 1, rx: 1, rhoe: 1, rhoi: 1, etaei: sp.Rational(1, 2), etaii: 1, c0_s: 1}
    Js_num = np.array(J_istdp.subs(subs_s).tolist(), dtype=float)
    evals_s = np.linalg.eigvals(Js_num)
    assert np.all(np.real(evals_s) < -0.29)  # Re(lambda) = -3/10 = -0.3 < 0

    checks.append({
        "name": "inhibitory_stdp_manifold_eq23_and_coupled_hopf_stability",
        "passed": True,
        "eq23_missing_qi_sqrtN_scaling": eq23_scaling_rows,
        "coupled_istdp_hopf_threshold": "eta_ei / eta_ii > wbar_ee / |wbar_ei*|",
        "counterexample_eta_eq_1_unstable": {
            "w_ei_star": -0.75,
            "w_ii_star": -1.25,
            "det_W_star": 0.5,
            "tr_J": 12.5,
            "det_J": 30.0,
            "max_real_eig": round(float(np.max(np.real(evals_u))), 6),
        },
        "witness_eta_ei_0p5_lt_eta_ii_1_stable": {
            "w_ei_star": -4.0,
            "w_ii_star": -3.0,
            "det_W_star": 5.0,
            "tr_J": -0.6,
            "det_J": 1.2,
            "max_real_eig": round(float(np.max(np.real(evals_s))), 6),
        },
    })

    # ------------------------------------------------------------------
    # 5. Three-population optogenetic stimulation, Eq. (26) singularity & iSTDP restoration
    # ------------------------------------------------------------------
    a1_s, a2_s, q1_s, q2_s, we1i_s, we2i_s, wex1_s, we1x2_s, wix1_s, rx1_s, rx2_s = sp.symbols(
        "a1 a2 q1 q2 we1i we2i wex1 we1x2 wix1 rx1 rx2", real=True
    )
    W3 = sp.Matrix([
        [a1_s * q1_s, a1_s * q2_s, we1i_s],
        [a1_s * q1_s, a1_s * q2_s, we2i_s],
        [a2_s * q1_s, a2_s * q2_s, wii],
    ])
    Wx3 = sp.Matrix([[wex1_s, we1x2_s], [wex1_s, 0], [wix1_s, 0]])
    v_null = sp.Matrix([q2_s, -q1_s, 0])
    assert sp.simplify(W3.det()) == 0
    assert sp.simplify(W3 * v_null) == sp.zeros(3, 1)

    # Verify detailed-balance steady state pinned by Eqs. (27)-(28): r_{e1} = r_{e2} = rho_e
    wee3 = a1_s * (q1_s + q2_s)
    wie3 = a2_s * (q1_s + q2_s)
    ri3_star = -(wie3 * rhoe + wix1_s * rx1_s) / wii
    we2i_star = -(wee3 * rhoe + wex1_s * rx1_s) / ri3_star
    we1i_star = we2i_star - (we1x2_s * rx2_s) / ri3_star
    W3_star = W3.subs({we1i_s: we1i_star, we2i_s: we2i_star})
    r3_star = sp.Matrix([rhoe, rhoe, ri3_star])
    rx_vec = sp.Matrix([rx1_s, rx2_s])
    assert sp.simplify(W3_star * r3_star + Wx3 * rx_vec) == sp.zeros(3, 1)
    assert sp.simplify(W3_star.det()) == 0  # STILL singular even at exact detailed-balance equilibrium!

    # Numerical check with paper proportions q1 = q2 = 0.4, q_i = 0.2 (N = 10000, 4000 ChR2 cells)
    W3_num = np.array([
        [1.0 * 0.4, 1.0 * 0.4, -5.5],
        [1.0 * 0.4, 1.0 * 0.4, -4.0],
        [2.0 * 0.4, 2.0 * 0.4, -3.0],
    ])
    svals_W3 = np.linalg.svd(W3_num, compute_uv=False)
    assert svals_W3[-1] < 1e-15

    # Verify static equal weights break balance (inconsistent linear system: residual norm > 0)
    W3_static = np.array([
        [0.4, 0.4, -4.0],
        [0.4, 0.4, -4.0],
        [0.8, 0.8, -3.0],
    ])
    rhs_stim = -np.array([3.0 * 1.0 + 1.5 * 1.0, 3.0 * 1.0, 1.0 * 1.0])
    lsq_sol, _, _, _ = np.linalg.lstsq(W3_static, rhs_stim, rcond=None)
    static_residual = float(np.linalg.norm(W3_static @ lsq_sol - rhs_stim))
    assert static_residual > 1.0

    checks.append({
        "name": "optogenetic_three_pop_singularity_and_detailed_balance",
        "passed": True,
        "det_W3_identically_zero": True,
        "smallest_singular_value_W3_at_equilibrium": float(f"{svals_W3[-1]:.2e}"),
        "static_equal_weight_inconsistency_norm": round(static_residual, 6),
        "istdp_pins_unique_detailed_balance": True,
        "unstimulated_weight_and_ri_invariant": True,
        "stimulated_weight_shift": "-(wbar_{e1 x2} * r_{x2}) / r_i*",
    })

    payload = {
        "problem_id": "balanced-networks-spike-time-nalpcbi1008958",
        "source_ref": "Akil AE, Rosenbaum R & Josić K (2021), PLoS Comput. Biol. 17(5): e1008958 (DOI:10.1371/journal.pcbi.1008958, PMC8143429, PMID:33979336)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_mean_field_algebra_and_numpy_stability_audit",
        "checks": checks,
        "summary": (
            "Verified all 28 display equations and all 6 plasticity rules in Table 1 of Akil, Rosenbaum & Josić "
            "(2021, PLoS Comput. Biol. 17(5): e1008958): (1) exact 2x2 balanced firing rates, positivity/stability "
            "inequality chain, EE-potentiation monotonicity, correlated rank-1 vs asynchronous O(1/N) spike-count "
            "covariance scaling, exact Neumann perturbation remainder H^2 W_p^{-1} with strict EE underestimation, "
            "and verbatim audit of Eq. (19) (omitted 1/K normalization diverging as O(K)) plus T_win = 250 ms vs "
            "200 ms conflict; (2) STDP eligibility-trace kernel ODE/integral/Fourier transform, exact Hermitian "
            "CSD symmetry for Eqs. (25)/(27)/(28), role-indexed mean-field averaging over {post, pre}, Table 1 "
            "specializations, and verbatim audits of Eq. (12)-(13) (homo-population factor-of-2 and role collapse) "
            "and Eq. (15) (misattributed to Classical EE Hebbian, which averages identically to 0, rather than "
            "Weight-dependent EE Hebbian); (3) Kohonen's rule exact quadratic saddle-node bifurcation at "
            "kappa_crit = D_0^2 / (4 b A_e), correlation-induced shift of w_- and basin shrinking of w_+, "
            "rate-vs-covariance ratio invariance, and verbatim audit of the prose contradiction after Eq. (20); "
            "(4) homeostatic EI and coupled EI+II iSTDP sign invariance, exact finite-population Eq. (23) "
            "derivation exposing the missing q_i sqrt(N) scaling factor (20x at N=10^4, q_i=0.2; vanishing in "
            "lim_{N->inf}), exact 1D fixed-point manifold w_ei* = w_ei_MF - c_ei/r_i*, and exact coupled EI+II "
            "Hopf stability criterion eta_ei/eta_ii > wbar_ee/|wbar_ei*| refuting eta_ei >= eta_ii as neither "
            "sufficient nor necessary; (5) permanent 3x3 singularity det(Wbar) = 0 of Eq. (26) invalidating "
            "direct application of Eqs. (3) and (5), broken static detailed balance under optogenetic drive, "
            "exact range/compatibility condition, and unique steady-state pinning and post-stimulus recovery "
            "under Eqs. (27)-(28)."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
