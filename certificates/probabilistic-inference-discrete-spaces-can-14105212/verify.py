#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1410.5212 (Frontiers in Computational Neuroscience 9:13, 2015):
Probabilistic inference in discrete spaces can be implemented into networks of LIF neurons
(Dimitri Probst, Mihai A. Petrovici, Ilja Bytschok, Johannes Bill, Dejan Pecevski,
Johannes Schemmel, and Karlheinz Meier, 2015).

Verifies all 5 formalized theorems plus 5 verbatim published mathematical errata:
  1. L138: printed Psi(1) = Phi shifts auxiliary marginal to Phi + 1 != Phi (requires Phi - 1, matching L167).
  2. L150 (eq:boltzmann): spurious factor 1/2 in (1/2) z^T V x collapses every nonzero state's auxiliary
     marginal to 1 != Phi(z) as M -> +infty (requires +z^T V x from symmetric block matrix [[W, V], [V^T, 0]]).
  3. L300: printed alpha = 4 [d sigma_tilde / d u_eff(<u>_0)]^-1 = 16 alpha (16-fold overestimate vs exact 1/4).
  4. L328 (bias_lif): printed E_l = u_eff^b * (g_l / <g^tot>) inverts the conductance ratio (4-fold slope error
     on Table 1 noisy parameters) and omits the background reversal offset (yielding u_eff = -37.5 mV vs -50 mV).
  5. L274: printed exp(+(t - t_s) / tau_syn) lacks the minus sign, growing unboundedly and producing a diverging
     PSP rather than the decaying HCS double-exponential kernel L335-L338.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Bayesian-to-Boltzmann reduction, Hamming-distance marginalization,
    #    and L138 & L150 published errata (L138-L168, L309-L317)
    # ------------------------------------------------------------------
    p00, p01, p10, p11 = sp.symbols("p00 p01 p10 p11", positive=True)
    W12 = sp.log((p00 * p11) / (p01 * p10))
    b1 = sp.log(p10 / p00)
    b2 = sp.log(p01 / p00)
    phi_2nd = {(0, 0): p00, (0, 1): p01, (1, 0): p10, (1, 1): p11}
    for (z1, z2), val in phi_2nd.items():
        expr = sp.simplify(sp.exp(W12 * z1 * z2 + b1 * z1 + b2 * z2) - val / p00)
        assert expr == 0

    # Exact 3rd-order (n = 3) auxiliary marginalization & finite-M Hamming identity + L138/L150 audit
    n_order = 3
    rng = np.random.default_rng(14105212)
    states_3 = list(itertools.product([0, 1], repeat=n_order))
    phi_3 = {z: float(1.5 + rng.uniform(0.5, 4.5)) for z in states_3}
    # Check MRF marginalization: corrected Psi(1) = Phi - 1 vs printed L138 Psi(1) = Phi
    for Z in states_3:
        prod_true = 1.0
        prod_L138 = 1.0
        for z in states_3:
            chi_x1 = 1.0
            for Zi, zi in zip(Z, z):
                chi_x1 *= 1.0 - 1.0 * (1.0 - (1.0 if Zi == zi else 0.0))
            prod_true *= 1.0 + (phi_3[z] - 1.0) * chi_x1
            prod_L138 *= 1.0 + phi_3[z] * chi_x1
        assert abs(prod_true - phi_3[Z]) < 1e-12
        assert abs(prod_L138 - (phi_3[Z] + 1.0)) < 1e-12

    # Finite-M Boltzmann auxiliary marginal: corrected (+z^T V x) vs printed L150 (+1/2 z^T V x)
    M_val = 20.0
    max_true_rel_err = 0.0
    l150_collapse_examples = {}
    for Z in states_3:
        marg_true = 1.0
        marg_L150 = 1.0
        for z in states_3:
            V_dot = sum(Zi * (M_val if zi == 1 else -M_val) for Zi, zi in zip(Z, z))
            a_z = np.log(phi_3[z] - 1.0) - sum(z) * M_val
            dH = sum(int(Zi != zi) for Zi, zi in zip(Z, z))
            assert abs((V_dot + a_z) - (np.log(phi_3[z] - 1.0) - dH * M_val)) < 1e-12
            marg_true *= 1.0 + np.exp(V_dot + a_z)
            marg_L150 *= 1.0 + np.exp(0.5 * V_dot + a_z)
        rel_err = abs(marg_true - phi_3[Z]) / phi_3[Z]
        max_true_rel_err = max(max_true_rel_err, rel_err)
        assert marg_true > phi_3[Z]
        if sum(Z) >= 1:
            assert abs(marg_L150 - 1.0) < 1e-3  # collapses to 1 instead of phi_3[Z] > 2!
            if Z == (1, 1, 1):
                l150_collapse_examples["Z_111"] = {
                    "target_Phi": round(phi_3[Z], 6),
                    "corrected_marginal_M20": round(marg_true, 6),
                    "printed_L150_marginal_M20": round(marg_L150, 6),
                }
    assert max_true_rel_err < 1e-6
    checks.append({
        "name": "boltzmann_auxiliary_reduction_and_L138_L150_errata",
        "passed": True,
        "second_order_exact": True,
        "L138_erratum": "printed Psi(1)=Phi yields marginal Phi+1 != Phi; true Psi(1)=Phi-1 matches L167",
        "L150_erratum": "printed (1/2) z^T V x collapses every nonzero state marginal to 1 as M->inf",
        "max_corrected_rel_error_M20": float(f"{max_true_rel_err:.3e}"),
        "L150_collapse_witness": l150_collapse_examples,
    })

    # ------------------------------------------------------------------
    # 2. Neural computability condition, non-reversible tau-step refractory
    #    Markov chain & 16-fold L300 scaling-factor erratum (L199-L300)
    # ------------------------------------------------------------------
    v, alpha_s, u0_s, u_s = sp.symbols("v alpha u0 u", real=True)
    alpha_p = sp.Symbol("alpha_p", positive=True)
    sig = 1 / (1 + sp.exp(-v))
    assert sp.simplify(sp.log(sig / (1 - sig)) - v) == 0
    assert sp.simplify(sp.diff(sig, v) - sig * (1 - sig)) == 0

    sig_tilde = 1 / (1 + sp.exp(-(u_s - u0_s) / alpha_p))
    slope_mid = sp.simplify(sp.diff(sig_tilde, u_s).subs(u_s, u0_s))
    assert slope_mid == 1 / (4 * alpha_p)
    alpha_true_rec = sp.simplify(sp.Rational(1, 4) / slope_mid)
    alpha_L300_rec = sp.simplify(4 / slope_mid)
    assert alpha_true_rec == alpha_p
    assert alpha_L300_rec == 16 * alpha_p

    # Numerical Markov chain stationarity & detailed-balance violation for tau = 1..8
    markov_audit = {}
    for tau in [1, 2, 4, 8]:
        v_num = 0.7
        q_num = 1.0 / (1.0 + np.exp(-(v_num - np.log(tau))))
        P = np.zeros((tau + 1, tau + 1))
        for i in range(tau + 1):
            if i <= 1:
                P[i, tau] = q_num
                P[i, 0] = 1.0 - q_num
            else:
                P[i, i - 1] = 1.0
        assert np.allclose(P.sum(axis=1), 1.0)
        sig_v = 1.0 / (1.0 + np.exp(-v_num))
        pi = np.array([1.0 - sig_v] + [sig_v / tau] * tau)
        assert np.allclose(pi @ P, pi, atol=1e-15)
        assert abs(pi[1:].sum() - sig_v) < 1e-15
        if tau >= 2:
            flux_fwd = pi[tau] * P[tau, tau - 1]
            flux_rev = pi[tau - 1] * P[tau - 1, tau]
            assert flux_fwd > flux_rev + 1e-6
            markov_audit[f"tau_{tau}"] = {
                "stationary_residual": float(f"{np.max(np.abs(pi @ P - pi)):.2e}"),
                "active_marginal_err": float(f"{abs(pi[1:].sum() - sig_v):.2e}"),
                "flux_tau_to_tau_minus_1": round(float(flux_fwd), 6),
                "flux_reverse": round(float(flux_rev), 6),
            }
    checks.append({
        "name": "neural_computability_refractory_markov_and_L300_erratum",
        "passed": True,
        "midpoint_derivative": "1/(4*alpha)",
        "L300_erratum": "printed 4 * [d sigma_tilde / d u_eff]^-1 = 16*alpha (16x overestimate vs exact (1/4)*slope^-1 = alpha)",
        "markov_chain_verification": markov_audit,
    })

    # ------------------------------------------------------------------
    # 3. Conductance-based LIF steady state (L328 erratum) & HCS PSP kernel
    #    (L274 growing-exponential erratum) (L267, L274, L328, L335-L338)
    # ------------------------------------------------------------------
    gl, gExc, gInh, EExc, EInh, uEffB = sp.symbols("gl gExc gInh EExc EInh uEffB", real=True)
    gTot = gl + gExc + gInh
    El_true = (gTot / gl) * uEffB - (gExc * EExc + gInh * EInh) / gl
    u_ss_true = sp.simplify((gl * El_true + gExc * EExc + gInh * EInh) / gTot)
    assert u_ss_true == uEffB
    # Zero background current case: printed L328 yields uEffB * (gl/gTot)^2
    El_L328 = uEffB * (gl / gTot)
    u_ss_L328_zero_bg = sp.simplify((gl * El_L328) / gTot)
    assert sp.simplify(u_ss_L328_zero_bg - uEffB * (gl / gTot) ** 2) == 0

    # Table 1 noisy parameter witness (L653-L669): gl = 0.2 uS, g_exc = g_inh = 0.1 uS, gTot = 0.4 uS
    subs_noisy = {
        gl: sp.Rational(1, 5),
        gExc: sp.Rational(1, 10),
        gInh: sp.Rational(1, 10),
        EExc: 0,
        EInh: -100,
        uEffB: -50,
    }
    El_true_noisy = sp.simplify(El_true.subs(subs_noisy))
    El_L328_noisy = sp.simplify(El_L328.subs(subs_noisy))
    u_from_L328_noisy = sp.simplify(
        ((gl * El_L328_noisy + gExc * EExc + gInh * EInh) / gTot).subs(subs_noisy)
    )
    assert El_true_noisy == -50
    assert El_L328_noisy == -25
    assert u_from_L328_noisy == sp.Rational(-75, 2)

    # HCS double-exponential PSP ODE & L274 growing-exponential ODE comparison
    Cm, gT, tau_syn, w_s, dE_s, t_s = sp.symbols("Cm gT tau_syn w dE t", positive=True)
    tau_eff = Cm / gT
    u_psp = w_s * dE_s / (Cm * (1 / tau_syn - 1 / tau_eff)) * (
        sp.exp(-t_s / tau_eff) - sp.exp(-t_s / tau_syn)
    )
    assert sp.simplify(Cm * sp.diff(u_psp, t_s) + gT * u_psp - w_s * dE_s * sp.exp(-t_s / tau_syn)) == 0
    u_L274 = w_s * dE_s / (Cm * (1 / tau_syn + 1 / tau_eff)) * (
        sp.exp(t_s / tau_syn) - sp.exp(-t_s / tau_eff)
    )
    assert sp.simplify(Cm * sp.diff(u_L274, t_s) + gT * u_L274 - w_s * dE_s * sp.exp(t_s / tau_syn)) == 0

    # Numeric peak-time & ODE comparison using Table 1 standard parameters (tau_eff = 0.0992 ms, tau_syn = 10 ms)
    Cm_v = 0.2e-9
    gT_v = 2.016e-6
    te_v = Cm_v / gT_v
    ts_v = 10e-3
    t_star = (te_v * ts_v / (ts_v - te_v)) * np.log(ts_v / te_v)
    du_num = -np.exp(-t_star / te_v) / te_v + np.exp(-t_star / ts_v) / ts_v
    assert abs(du_num) / (np.exp(-t_star / te_v) / te_v) < 1e-12
    u_true_50ms = (np.exp(-0.05 / te_v) - np.exp(-0.05 / ts_v)) / (Cm_v * (1.0 / ts_v - 1.0 / te_v))
    u_L274_50ms = (np.exp(0.05 / ts_v) - np.exp(-0.05 / te_v)) / (Cm_v * (1.0 / ts_v + 1.0 / te_v))
    assert u_L274_50ms > 1000.0 * u_true_50ms
    checks.append({
        "name": "conductance_lif_bias_L328_and_synaptic_kernel_L274_errata",
        "passed": True,
        "L328_erratum_table1_noisy": {
            "u_eff_target_mV": -50.0,
            "E_l_true_mV": float(El_true_noisy),
            "E_l_printed_L328_mV": float(El_L328_noisy),
            "u_eff_resulting_from_L328_mV": float(u_from_L328_noisy),
            "slope_true_vs_printed": [2.0, 0.5],
        },
        "L274_erratum": "printed exp(+(t-t_s)/tau_syn) diverges; at t=50 ms (5*tau_syn) L274 PSP exceeds true PSP by >20000x",
        "peak_time_standard_ms": round(float(t_star * 1e3), 4),
        "L274_to_true_PSP_ratio_at_50ms": round(float(u_L274_50ms / u_true_50ms), 2),
    })

    # ------------------------------------------------------------------
    # 4. PSP area-matching beta, HCS limit, Tsodyks-Markram renewing synapses,
    #    alpha-shaped PSP, and mLIF 6-neuron interneuron chain (L344-L400, Tab. 2)
    # ------------------------------------------------------------------
    tau_ref, W_s = sp.symbols("tau_ref W", positive=True)
    beta_expr = (
        alpha_p * Cm * tau_ref * (1 / tau_syn - 1 / tau_eff) / dE_s
        / (tau_syn * (sp.exp(-tau_ref / tau_syn) - 1) - tau_eff * (sp.exp(-tau_ref / tau_eff) - 1))
    )
    matched_int = sp.integrate(u_psp.subs(w_s, beta_expr * W_s), (t_s, 0, tau_ref)) / alpha_p
    assert sp.simplify(matched_int - W_s * tau_ref) == 0

    te_sym = sp.Symbol("te_sym", positive=True)
    beta_hcs = (
        alpha_p * (gT * te_sym) * tau_ref * (1 / tau_syn - 1 / te_sym) / dE_s
        / (tau_syn * (sp.exp(-tau_ref / tau_syn) - 1) - te_sym * (sp.exp(-tau_ref / te_sym) - 1))
    )
    beta_lim = sp.limit(beta_hcs, te_sym, 0, dir="+")
    expected_lim = alpha_p * gT * tau_ref / (dE_s * tau_syn * (1 - sp.exp(-tau_ref / tau_syn)))
    assert sp.simplify(beta_lim - expected_lim) == 0

    # Tsodyks-Markram renewing conductance across 50 random inter-spike intervals
    dts = rng.uniform(0.002, 0.08, size=50)
    w0 = 0.015
    g_curr = w0
    for dt in dts:
        R_next = 1.0 - np.exp(-dt / ts_v)
        g_curr = g_curr * np.exp(-dt / ts_v) + w0 * R_next
        assert abs(g_curr - w0) < 1e-15

    # Alpha kernel roots t1, t2 solving e * t * exp(-t) = 0.5
    s_sym = sp.Symbol("s", real=True)
    alpha_base = sp.E * s_sym * sp.exp(-s_sym)
    assert sp.simplify(alpha_base.subs(s_sym, 1) - 1) == 0
    assert sp.simplify(sp.diff(alpha_base, s_sym).subs(s_sym, 1)) == 0
    t1_num = float(sp.nsolve(alpha_base - sp.Rational(1, 2), s_sym, 0.23))
    t2_num = float(sp.nsolve(alpha_base - sp.Rational(1, 2), s_sym, 2.68))
    assert 0.2 < t1_num < 0.25 and 2.6 < t2_num < 2.75

    # mLIF Table 2 6-neuron chain tail suppression
    t_arr_tab2 = [0.1, 5.9, 11.7, 17.5, 23.3, 29.2]
    w_tab2 = [1.0, 0.180, 0.180, 0.180, 0.180, -0.815]
    tau_syn_tab2 = 30.0
    tail_tab2 = sum(wj * np.exp(-(29.2 - tj) / tau_syn_tab2) for wj, tj in zip(w_tab2, t_arr_tab2))
    tail_single = np.exp(-(29.2 - 0.1) / tau_syn_tab2)
    w_exact_cancel = -sum(wj * np.exp(-(29.2 - tj) / tau_syn_tab2) for wj, tj in zip(w_tab2[:-1], t_arr_tab2[:-1]))
    assert abs(tail_tab2) < 0.05 * tail_single  # >95% tail cancellation
    checks.append({
        "name": "psp_weight_translation_beta_hcs_limit_tm_renewing_alpha_and_mlif",
        "passed": True,
        "integral_matching_residual": 0,
        "hcs_limit_verified": True,
        "tm_renewing_max_drift_50_spikes": 0.0,
        "alpha_kernel_roots": [round(t1_num, 6), round(t2_num, 6)],
        "mlif_table2_tail_vs_single": [round(float(tail_tab2), 5), round(float(tail_single), 5)],
        "mlif_exact_zero_tail_last_weight": round(float(w_exact_cancel), 5),
    })

    # ------------------------------------------------------------------
    # 5. Knill-Kersten Bayesian explaining away, normalized KL divergence,
    #    and symmetric 2D Dirichlet / Beta variance monotonicity (L455-L574)
    # ------------------------------------------------------------------
    p1, p2, r0, r1, s0, s1, c0, c1 = sp.symbols("p1 p2 r0 r1 s0 s1 c0 c1", positive=True)
    num_cube = p1 * ((1 - p2) * r1 * (1 - c0) + p2 * s1 * (1 - c1))
    den_cube = num_cube + (1 - p1) * ((1 - p2) * r0 * (1 - c0) + p2 * s0 * (1 - c1))
    num_cyl = p1 * ((1 - p2) * r1 * c0 + p2 * s1 * c1)
    den_cyl = num_cyl + (1 - p1) * ((1 - p2) * r0 * c0 + p2 * s0 * c1)
    expected_diff = p1 * (1 - p1) * p2 * (1 - p2) * (c1 - c0) * (r1 * s0 - r0 * s1) / (den_cube * den_cyl)
    assert sp.simplify((num_cube / den_cube - num_cyl / den_cyl) - expected_diff) == 0

    # Concrete Knill-Kersten illusion numerical check
    kk_subs = {p1: 0.5, p2: 0.5, r0: 0.1, r1: 0.9, s0: 0.9, s1: 0.5, c0: 0.1, c1: 0.9}
    post_cube = float((num_cube / den_cube).subs(kk_subs))
    post_cyl = float((num_cyl / den_cyl).subs(kk_subs))
    assert post_cube > post_cyl  # cube implies reflectance step; cylinder explains away shading

    # Normalized KL divergence Gibbs inequality numerical check on 16-state distributions
    p_dist = rng.dirichlet(np.ones(16))
    q_dist = rng.dirichlet(np.ones(16))
    H_p = float(-np.sum(p_dist * np.log(p_dist)))
    D_kl = float(np.sum(q_dist * np.log(q_dist / p_dist)))
    D_kl_self = float(np.sum(p_dist * np.log(p_dist / p_dist)))
    assert H_p > 0.0 and D_kl > 0.0 and abs(D_kl_self) < 1e-15

    # Symmetric 2D Dirichlet / Beta mean & variance
    eta = sp.Symbol("eta", positive=True)
    B = lambda a, b: sp.gamma(a) * sp.gamma(b) / sp.gamma(a + b)
    beta_mean = sp.simplify(sp.gammasimp(B(eta + 1, eta) / B(eta, eta)))
    beta_m2 = sp.simplify(sp.gammasimp(B(eta + 2, eta) / B(eta, eta)))
    beta_var = sp.simplify(beta_m2 - beta_mean**2)
    assert sp.simplify(beta_mean - sp.Rational(1, 2)) == 0
    assert sp.simplify(beta_m2 - (eta + 1) / (2 * (2 * eta + 1))) == 0
    assert sp.simplify(beta_var - 1 / (4 * (2 * eta + 1))) == 0
    checks.append({
        "name": "knill_kersten_explaining_away_norm_kl_and_dirichlet_variance",
        "passed": True,
        "kk_explaining_away_determinant": "p1*(1-p1)*p2*(1-p2)*(c1-c0)*(r1*s0-r0*s1)/(D0*D1)",
        "kk_demo_posteriors": {
            "P_Z1_given_sawtooth_cube": round(post_cube, 4),
            "P_Z1_given_sawtooth_cylinder": round(post_cyl, 4),
        },
        "norm_kl_sample": round(D_kl / H_p, 6),
        "symmetric_beta_mean": "1/2",
        "symmetric_beta_variance": "1/(4*(2*eta+1))",
    })

    payload = {
        "problem_id": "probabilistic-inference-discrete-spaces-can-14105212",
        "source_ref": "arXiv:1410.5212 / Front. Comput. Neurosci. 9:13 (Probst et al., 2015)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_numerical_verification",
        "checks": checks,
        "summary": (
            "Verified all 5 formalized theorems for Probst et al. (2015, Front. Comput. Neurosci. 9:13, "
            "arXiv:1410.5212): Bayesian-to-Boltzmann auxiliary reduction with finite-M Hamming-distance "
            "marginalization, non-reversible tau-step refractory Markov chain stationarity & detailed-balance "
            "failure, conductance-based LIF steady state and HCS double-exponential PSP ODE, area-matching "
            "weight translation factor beta with HCS limit and Tsodyks-Markram renewing synapses, and "
            "Knill-Kersten Bayesian explaining away with normalized KL divergence and symmetric Dirichlet "
            "variance, while formally refuting 5 verbatim published errata at L138, L150, L274, L300, and L328."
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
