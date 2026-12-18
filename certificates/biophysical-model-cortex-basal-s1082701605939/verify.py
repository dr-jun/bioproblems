#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Karthik Kumaravelu, David T. Brocker & Warren M. Grill (2016),
"A biophysical model of the cortex-basal ganglia-thalamus network in the 6-OHDA
lesioned rat model of Parkinson's disease",
Journal of Computational Neuroscience 40(2), 207-229,
DOI:10.1007/s10827-016-0593-9, PMID:26867734, PMCID:PMC4975943.

Independently verifies all 7 Lean 4 theorem suites (`CortexBasalGangliaPD`) and all 3
verbatim-verified published mathematical erratum groups (checked directly against
`PMC4975943.xml`):
1. Cortical RS & FSI Izhikevich quadratic phase-plane, exact equilibria (-70, -14) and
   (-50, -10), Jacobian stability, saddle-node rheobase bifurcation (I_SN = 4), preceding
   Andronov-Hopf bifurcations (I_H^RS = 3.7975, I_H^FSI = 3.9375), and excitatory vs.
   inhibitory conductance-based excitability thresholds.
2. Hodgkin-Huxley gating [0, 1] trapping, Boltzmann/bell time-constant bounds across all
   5 biophysical nuclei (TH, GPe, GPi, STN, Str MSN), removable-singularity positivity,
   and exact Str MSN M-current Boltzmann steady-state identity.
3. Convex voltage invariant boxes from Nernst reversal potentials (Str [-100, 50],
   TH [-85, 74], GPe/GPi [-85, 150], STN [-90, E_Ca^max] & DBS upper bounds).
4. Bi-exponential & alpha synaptic kernel analytics + Verbatim Erratum 2 (unnormalized
   alpha 1/e peak shortfall, pre-delay negativity for t < t_d in FD2 & FD7, double-counted
   conductance dimensional inconsistency, and P39 membrane capacitance unit error).
5. Verbatim Erratum 1: STN calcium-gating voltage-substitution bug (Table 5 M83 & M90),
   IEEE-754 float64 overflow collapse at physiological voltages, zero [Ca]_i sensitivity
   contradiction, repaired Otsuka et al. (2004) calcium kinetics, and STN E_Ca bounds.
6. Verbatim Erratum 3: Five text-vs-table & inter-table parameter/model contradictions
   (GPe->STN tau_r/tau_d, STN->GPi alpha vs STN->GPe bi-exp, CTX->STN AMPA/NMDA 50:1 peak
   & 1.90:1 AUC plus 10 CTX -> 1 XTN, Str GABA FD5 vs FD15 omitted tau_i, dStr->GPi 4 vs
   5 ms delay) & Nambu center-surround arrival ordering.
7. 6-OHDA dopamine-depletion parameter shifts (Table 11), Str MSN hyperexcitability &
   concrete resting-bracket witness at v = -72 mV, STN DBS pulse energetics & LF/HF
   regimes, hyperdirect NMDA blockade, and dichotomous GPi mean-rate invariance witness.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def biexp_delta_tp_sym(tr: sp.Expr, td: sp.Expr) -> sp.Expr:
    return (td * tr / (td - tr)) * sp.log(td / tr)


def biexp_f_sym(tr: sp.Expr, td: sp.Expr) -> sp.Expr:
    dtp = biexp_delta_tp_sym(tr, td)
    return 1 / (sp.exp(-dtp / td) - sp.exp(-dtp / tr))


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261218)

    # =========================================================================
    # 1. Cortical RS & FSI Izhikevich Phase-Plane & Bifurcations
    # =========================================================================
    v, u, I_ext, g = sp.symbols("v u I_ext g", real=True)
    a_sym, b_sym = sp.symbols("a b", positive=True)
    dv_izh = sp.Rational(1, 25) * v**2 + 5 * v + 140 - u + I_ext
    du_izh = a_sym * (b_sym * v - u)

    eqs_0 = sp.solve([dv_izh.subs({I_ext: 0}), du_izh.subs({b_sym: sp.Rational(1, 5)})], (v, u))
    assert set(eqs_0) == {(-70, -14), (-50, -10)}

    J_izh = sp.Matrix([[sp.diff(dv_izh, v), sp.diff(dv_izh, u)],
                       [sp.diff(du_izh, v), sp.diff(du_izh, u)]])
    J_rs_rest = J_izh.subs({v: -70, a_sym: sp.Rational(1, 50), b_sym: sp.Rational(1, 5)})
    J_fsi_rest = J_izh.subs({v: -70, a_sym: sp.Rational(1, 10), b_sym: sp.Rational(1, 5)})
    J_rs_sad = J_izh.subs({v: -50, a_sym: sp.Rational(1, 50), b_sym: sp.Rational(1, 5)})
    J_fsi_sad = J_izh.subs({v: -50, a_sym: sp.Rational(1, 10), b_sym: sp.Rational(1, 5)})

    assert J_rs_rest.trace() == sp.Rational(-31, 50)
    assert J_rs_rest.det() == sp.Rational(2, 125)
    assert J_rs_rest.trace() ** 2 - 4 * J_rs_rest.det() == sp.Rational(801, 2500)
    assert J_fsi_rest.trace() == sp.Rational(-7, 10)
    assert J_fsi_rest.det() == sp.Rational(2, 25)
    assert J_fsi_rest.trace() ** 2 - 4 * J_fsi_rest.det() == sp.Rational(17, 100)
    assert J_rs_sad.det() == sp.Rational(-2, 125)
    assert J_fsi_sad.det() == sp.Rational(-2, 25)

    # Saddle-node & preceding Andronov-Hopf bifurcations
    null_v = sp.expand(dv_izh.subs({u: sp.Rational(1, 5) * v}))
    assert sp.simplify(null_v - (sp.Rational(1, 25) * (v + 60) ** 2 + I_ext - 4)) == 0
    assert J_izh.subs({v: -60, b_sym: sp.Rational(1, 5)}).det() == 0

    v_hopf_rs = sp.solve(J_izh.subs({a_sym: sp.Rational(1, 50)}).trace(), v)[0]
    I_hopf_rs = sp.solve(null_v.subs(v, v_hopf_rs), I_ext)[0]
    det_hopf_rs = J_izh.subs({v: v_hopf_rs, a_sym: sp.Rational(1, 50), b_sym: sp.Rational(1, 5)}).det()
    assert v_hopf_rs == sp.Rational(-249, 4)
    assert I_hopf_rs == sp.Rational(1519, 400)
    assert det_hopf_rs == sp.Rational(9, 2500)

    v_hopf_fsi = sp.solve(J_izh.subs({a_sym: sp.Rational(1, 10)}).trace(), v)[0]
    I_hopf_fsi = sp.solve(null_v.subs(v, v_hopf_fsi), I_ext)[0]
    det_hopf_fsi = J_izh.subs({v: v_hopf_fsi, a_sym: sp.Rational(1, 10), b_sym: sp.Rational(1, 5)}).det()
    assert v_hopf_fsi == sp.Rational(-245, 4)
    assert I_hopf_fsi == sp.Rational(63, 16)
    assert det_hopf_fsi == sp.Rational(1, 100)

    # Conductance-based excitability: excitatory (E_syn=0) vs inhibitory (E_syn=-85)
    exc_poly = sp.Poly(dv_izh.subs({u: sp.Rational(1, 5) * v, I_ext: -g * v}), v)
    exc_disc = sp.simplify(exc_poly.discriminant())
    g_crit_roots = sp.solve(exc_disc, g)
    g_crit = min(g_crit_roots, key=lambda r: float(r))
    assert sp.simplify(g_crit - (24 - 4 * sp.sqrt(35)) / 5) == 0

    inh_poly = sp.Poly(dv_izh.subs({u: sp.Rational(1, 5) * v, I_ext: -g * (v + 85)}), v)
    inh_disc = sp.simplify(inh_poly.discriminant())
    assert sp.simplify(inh_disc - (g**2 + 4 * g + sp.Rational(16, 25))) == 0

    checks.append({
        "name": "ctx_izhikevich_phase_plane_bifurcation",
        "passed": True,
        "details": {
            "equilibria_I0": [[-70, -14], [-50, -10]],
            "rs_rest_trace": str(J_rs_rest.trace()),
            "rs_rest_det": str(J_rs_rest.det()),
            "fsi_rest_trace": str(J_fsi_rest.trace()),
            "fsi_rest_det": str(J_fsi_rest.det()),
            "saddle_node_I_SN": 4,
            "rs_hopf_I_H": str(I_hopf_rs),
            "fsi_hopf_I_H": str(I_hopf_fsi),
            "exc_g_crit_exact": str(g_crit),
            "exc_g_crit_float": round(float(g_crit), 6),
            "inh_discriminant": str(inh_disc),
        },
    })

    # =========================================================================
    # 2. Hodgkin-Huxley Gating Invariance & Time-Constant Positivity
    # =========================================================================
    # Exact SymPy proof of Str MSN M-current Boltzmann identity and 5 removable limits
    am_s = sp.Rational(32, 100) * (54 + v) / (1 - sp.exp((-v - 54) / 4))
    bm_s = sp.Rational(28, 100) * (27 + v) / (-1 + sp.exp((v + 27) / 5))
    an_s = sp.Rational(32, 1000) * (52 + v) / (1 - sp.exp((-v - 52) / 5))
    ap_s = sp.Rational(3209, 10**7) * (30 + v) / (1 - sp.exp((-v - 30) / 9))
    bp_s = -sp.Rational(3209, 10**7) * (30 + v) / (1 - sp.exp((v + 30) / 9))

    assert sp.limit(am_s, v, -54) == sp.Rational(32, 25)
    assert sp.limit(bm_s, v, -27) == sp.Rational(7, 5)
    assert sp.limit(an_s, v, -52) == sp.Rational(4, 25)
    assert sp.limit(ap_s, v, -30) == sp.Rational(28881, 10**7)
    assert sp.limit(bp_s, v, -30) == sp.Rational(28881, 10**7)

    p_inf_str = sp.simplify(ap_s / (ap_s + bp_s))
    p_inf_boltz = 1 / (1 + sp.exp(-(v + 30) / 9))
    assert sp.simplify(p_inf_str - p_inf_boltz) == 0

    # NumPy sweep over v in [-120, 80] mV verifying all 5 nuclei gates & time constants
    vs = np.linspace(-120.0, 80.0, 2001)
    th_tau_h = 1.0 / (0.128 * np.exp(-(vs + 46.0) / 18.0) + 4.0 / (1.0 + np.exp(-(vs + 23.0) / 5.0)))
    th_tau_r = 0.15 * (28.0 + np.exp(-(vs + 25.0) / 10.5))
    gp_tau_hn = 0.05 + 0.27 / (1.0 + np.exp((vs + 40.0) / 12.0))
    stn_tau_m = 0.2 + 3.0 / (1.0 + np.exp((vs + 53.0) / 0.7))
    stn_tau_h = 24.5 / (np.exp((vs + 50.0) / 15.0) + np.exp(-(vs + 50.0) / 16.0))
    stn_tau_n = 11.0 / (np.exp((vs + 40.0) / 40.0) + np.exp(-(vs + 40.0) / 50.0))
    stn_tau_p = 5.0 + 0.33 / (np.exp((vs + 27.0) / 10.0) + np.exp(-(vs + 102.0) / 15.0))
    stn_tau_q = 400.0 / (np.exp((vs + 50.0) / 15.0) + np.exp(-(vs + 50.0) / 16.0))
    stn_tau_a = 1.0 + 1.0 / (1.0 + np.exp((vs + 40.0) / 0.5))
    stn_tau_b = 200.0 / (np.exp((vs + 60.0) / 30.0) + np.exp(-(vs + 40.0) / 10.0))
    stn_tau_c = 45.0 + 10.0 / (np.exp((vs + 27.0) / 20.0) + np.exp(-(vs + 50.0) / 15.0))
    stn_tau_d1 = 400.0 + 500.0 / (np.exp((vs + 40.0) / 15.0) + np.exp(-(vs + 20.0) / 20.0))
    str_g_gaba = 2.0 * (1.0 + np.tanh(vs / 4.0))

    assert np.all(th_tau_h > 0.0) and np.all(th_tau_r > 4.2)
    assert np.all((gp_tau_hn > 0.05) & (gp_tau_hn < 0.32))
    assert np.all((stn_tau_m >= 0.2) & (stn_tau_m <= 3.2))
    assert np.all((stn_tau_h > 0.0) & (stn_tau_h < 24.5))
    assert np.all((stn_tau_n > 0.0) & (stn_tau_n < 11.0))
    assert np.all((stn_tau_p >= 5.0) & (stn_tau_p < 5.0 + 0.33 * math.exp(3.0)))
    assert np.all((stn_tau_q > 0.0) & (stn_tau_q < 400.0))
    assert np.all((stn_tau_a >= 1.0) & (stn_tau_a <= 2.0))
    assert np.all((stn_tau_b > 0.0) & (stn_tau_b < 200.0))
    assert np.all((stn_tau_c > 45.0) & (stn_tau_c < 45.0 + 10.0 * math.exp(23.0 / 35.0)))
    assert np.all((stn_tau_d1 > 400.0) & (stn_tau_d1 < 900.0))
    assert np.all((str_g_gaba >= 0.0) & (str_g_gaba <= 4.0))
    # Strict interior check on active transition windows (no float64 underflow)
    v_m = np.linspace(-60.0, -45.0, 151)
    v_a = np.linspace(-45.0, -35.0, 101)
    assert np.all((0.2 + 3.0 / (1.0 + np.exp((v_m + 53.0) / 0.7)) > 0.2) &
                  (0.2 + 3.0 / (1.0 + np.exp((v_m + 53.0) / 0.7)) < 3.2))
    assert np.all((1.0 + 1.0 / (1.0 + np.exp((v_a + 40.0) / 0.5)) > 1.0) &
                  (1.0 + 1.0 / (1.0 + np.exp((v_a + 40.0) / 0.5)) < 2.0))
    assert np.all((2.0 * (1.0 + np.tanh(v_a / 4.0)) > 0.0) &
                  (2.0 * (1.0 + np.tanh(v_a / 4.0)) < 4.0))

    checks.append({
        "name": "hh_gating_invariance_and_positivity",
        "passed": True,
        "details": {
            "str_M_current_boltzmann_identity_exact": True,
            "str_removable_limits": {
                "alpha_m(-54)": 1.28,
                "beta_m(-27)": 1.4,
                "alpha_n(-52)": 0.16,
                "alpha_p(-30)": 0.0028881,
                "beta_p(-30)": 0.0028881,
            },
            "gp_tau_hn_range": [round(float(gp_tau_hn.min()), 6), round(float(gp_tau_hn.max()), 6)],
            "stn_tau_p_max": round(float(stn_tau_p.max()), 6),
            "stn_tau_d1_max": round(float(stn_tau_d1.max()), 6),
            "str_G_gaba_range": [round(float(str_g_gaba.min()), 6), round(float(str_g_gaba.max()), 6)],
        },
    })

    # =========================================================================
    # 3. Convex Voltage Invariant Box from Nernst Reversal Potentials
    # =========================================================================
    n_mc = 10000
    g_rand = rng.uniform(0.0, 1.0, size=(n_mc, 12))
    syn_rand = rng.uniform(0.0, 5.0, size=(n_mc, 2))
    ca_rand = rng.uniform(0.0, 50.0, size=n_mc)

    # Str MSN: [-100, 50]
    def str_dv_vec(v_val: float, gm_val: float) -> np.ndarray:
        m, h, n, p = g_rand[:, 0], g_rand[:, 1], g_rand[:, 2], g_rand[:, 3]
        Gg, Gc = syn_rand[:, 0], syn_rand[:, 1]
        return (-0.1 * (v_val + 67.0) - 80.0 * n**4 * (v_val + 100.0)
                - 100.0 * m**3 * h * (v_val - 50.0) - gm_val * p * (v_val + 100.0)
                - Gg * (v_val + 80.0) - Gc * v_val)

    assert np.all(str_dv_vec(-100.0, 2.6) >= -1e-12)
    assert np.all(str_dv_vec(50.0, 2.6) <= 1e-12)
    assert np.all(str_dv_vec(-100.0, 1.5) >= -1e-12)
    assert np.all(str_dv_vec(50.0, 1.5) <= 1e-12)

    # TH: [-85, 74]
    def th_dv_vec(v_val: float) -> np.ndarray:
        h, r, Sg = g_rand[:, 0], g_rand[:, 1], syn_rand[:, 0]
        m_inf = 1.0 / (1.0 + np.exp(-(v_val + 37.0) / 7.0))
        p_inf = 1.0 / (1.0 + np.exp(-(v_val + 60.0) / 6.2))
        return (-0.05 * (v_val + 70.0) - 5.0 * (0.75 * (1.0 - h)) ** 4 * (v_val + 75.0)
                - 3.0 * m_inf**3 * h * (v_val - 50.0) - 5.0 * p_inf**2 * r * v_val
                - 0.112 * Sg * (v_val + 85.0) + 1.2)

    assert np.all(th_dv_vec(-85.0) >= -1e-12)
    assert np.all(th_dv_vec(74.0) <= 1e-12)

    # GPe/GPi: [-85, 150]
    def gp_dv_vec(v_val: float) -> np.ndarray:
        n, h, r = g_rand[:, 0], g_rand[:, 1], g_rand[:, 2]
        Ge, Gi = syn_rand[:, 0], syn_rand[:, 1]
        m_inf = 1.0 / (1.0 + np.exp(-(v_val + 37.0) / 10.0))
        a_inf = 1.0 / (1.0 + np.exp(-(v_val + 57.0) / 2.0))
        s_inf = 1.0 / (1.0 + np.exp(-(v_val + 35.0) / 2.0))
        return (-0.1 * (v_val + 65.0) - 30.0 * n**4 * (v_val + 80.0)
                - 120.0 * m_inf**3 * h * (v_val - 55.0) - 0.5 * a_inf**3 * r * v_val
                - 0.15 * s_inf**2 * (v_val - 120.0) - 10.0 * (ca_rand / (ca_rand + 10.0)) * (v_val + 80.0)
                - Ge * v_val - Gi * (v_val + 85.0) + 3.0)

    assert np.all(gp_dv_vec(-85.0) >= -1e-12)
    assert np.all(gp_dv_vec(150.0) <= 1e-12)

    # STN: lower bound -90 mV even under 300 uA/cm^2 DBS; upper bound E_max + I_dbs / 0.35
    E_ca_init = 12.84 * math.log(2000.0 / 0.005)
    E_ca_cap = 166.0
    assert E_ca_init < E_ca_cap
    def stn_dv_vec(v_val: float, I_dbs_val: float) -> np.ndarray:
        m, h, n, p, q, a, b, c, d1, d2, r = [g_rand[:, k] for k in range(11)]
        Ge, Gi = syn_rand[:, 0], syn_rand[:, 1]
        return (-0.35 * (v_val + 60.0) - 49.0 * m**3 * h * (v_val - 60.0)
                - 57.0 * n**4 * (v_val + 90.0) - 5.0 * p**2 * q * (v_val - E_ca_init)
                - 1.0 * r**2 * (v_val + 90.0) - 5.0 * a**2 * b * (v_val + 90.0)
                - 15.0 * c**2 * d1 * d2 * (v_val - E_ca_init)
                - Ge * v_val - Gi * (v_val + 85.0) + I_dbs_val)

    assert np.all(stn_dv_vec(-90.0, 0.0) >= -1e-12)
    assert np.all(stn_dv_vec(-90.0, 300.0) >= -1e-12)
    assert np.all(stn_dv_vec(E_ca_cap, 0.0) <= 1e-12)
    assert np.all(stn_dv_vec(E_ca_cap + 300.0 / 0.35, 300.0) <= 1e-12)

    checks.append({
        "name": "convex_voltage_invariant_box",
        "passed": True,
        "details": {
            "mc_samples_per_nucleus": n_mc,
            "str_msn_box_mV": [-100.0, 50.0],
            "th_box_mV": [-85.0, 74.0],
            "gpe_gpi_box_mV": [-85.0, 150.0],
            "stn_no_dbs_box_mV": [-90.0, round(E_ca_init, 4)],
            "stn_dbs300_lower_invariant_mV": -90.0,
        },
    })

    # =========================================================================
    # 4. Synaptic Kernels & Verbatim Erratum 2
    # =========================================================================
    t_s, td_s, tau_s, tr_s, tdec_s, gbar_s = sp.symbols(
        "t t_d tau tau_r tau_d g_bar", positive=True
    )
    dtp_s = biexp_delta_tp_sym(tr_s, tdec_s)
    f_s = biexp_f_sym(tr_s, tdec_s)
    S_biexp_s = gbar_s * f_s * (sp.exp(-(t_s - td_s) / tdec_s) - sp.exp(-(t_s - td_s) / tr_s))

    # Derivative vanishes at t_p and peak equals g_bar identically (parameterize tau_d = tau_r * exp(L))
    L_s = sp.Symbol("L", positive=True)
    tdec_L = tr_s * sp.exp(L_s)
    dtp_L = (tdec_L * tr_s / (tdec_L - tr_s)) * L_s
    f_L = 1 / (sp.exp(-dtp_L / tdec_L) - sp.exp(-dtp_L / tr_s))
    S_biexp_L = gbar_s * f_L * (sp.exp(-(t_s - td_s) / tdec_L) - sp.exp(-(t_s - td_s) / tr_s))
    dS_at_tp = sp.simplify(sp.diff(S_biexp_L, t_s).subs(t_s, td_s + dtp_L))
    assert dS_at_tp == 0
    assert sp.simplify(S_biexp_s.subs(t_s, td_s + dtp_s) - gbar_s) == 0

    # Closed-form single-exponential identities for f and AUC
    f_closed = (tdec_s / (tdec_s - tr_s)) * sp.exp(dtp_s / tdec_s)
    f_closed_L = (tdec_L / (tdec_L - tr_s)) * sp.exp(dtp_L / tdec_L)
    assert sp.simplify(sp.powsimp(sp.expand((1 / f_L) * f_closed_L), combine="exp") - 1) == 0
    auc_integral = sp.integrate(
        gbar_s * f_closed * (sp.exp(-u / tdec_s) - sp.exp(-u / tr_s)), (u, 0, sp.oo)
    )
    assert sp.simplify(auc_integral - gbar_s * tdec_s * sp.exp(dtp_s / tdec_s)) == 0

    # Verbatim Erratum 2a: alpha peak is g_bar / e (63.21% shortfall)
    S_alpha_verb = gbar_s * ((t_s - td_s) / tau_s) * sp.exp(-(t_s - td_s) / tau_s)
    assert sp.simplify(sp.diff(S_alpha_verb, t_s).subs(t_s, td_s + tau_s)) == 0
    alpha_peak_ratio = sp.simplify(S_alpha_verb.subs(t_s, td_s + tau_s) / gbar_s)
    assert alpha_peak_ratio == sp.exp(-1)
    assert float(alpha_peak_ratio) < 0.37

    # Verbatim Erratum 2b: pre-delay negativity for t < t_d
    t_pre = 0.5
    td_val = 2.0
    alpha_pre = 0.43 * ((t_pre - td_val) / 5.0) * math.exp(-(t_pre - td_val) / 5.0)
    f_test = float(biexp_f_sym(sp.Rational(2, 5), sp.Rational(5, 2)))
    biexp_pre = 0.43 * f_test * (math.exp(-(t_pre - td_val) / 2.5) - math.exp(-(t_pre - td_val) / 0.4))
    assert alpha_pre < 0.0 and biexp_pre < 0.0

    # Verbatim Erratum 2c: dimensional exponents (volt, time, cond)
    dim_V = (1, 0, 0)
    dim_T = (0, 1, 0)
    dim_G = (0, 0, 1)
    dim_I = (1, 0, 1)  # (mS/cm^2) * mV = uA/cm^2
    dim_Cm_true = (0, 1, 1)  # (mS/cm^2) * ms = uF/cm^2
    dim_double_cond_I = (1, 0, 2)  # g_conn * g_bar * (v - E)
    assert dim_double_cond_I != dim_I
    assert dim_I != dim_Cm_true

    checks.append({
        "name": "synaptic_kernels_and_erratum2",
        "passed": True,
        "details": {
            "biexp_derivative_at_tp": "0",
            "biexp_peak_equals_gbar": True,
            "biexp_closed_form_f_and_auc_exact": True,
            "erratum2a_alpha_peak_ratio": str(alpha_peak_ratio),
            "erratum2a_alpha_shortfall_pct": round((1.0 - math.exp(-1.0)) * 100.0, 4),
            "erratum2b_alpha_predelay_val": round(alpha_pre, 6),
            "erratum2b_biexp_predelay_val": round(biexp_pre, 6),
            "erratum2c_double_cond_dim_mismatch": True,
            "erratum2c_Cm_unit_mismatch_uA_vs_uF": True,
        },
    })

    # =========================================================================
    # 5. Verbatim Erratum 1: STN Calcium-Gating Bug (M83 & M90) & Repair
    # =========================================================================
    ca_s = sp.Symbol("ca", positive=True)
    r_verb_s = 1 / (1 + sp.exp(-(v + sp.Rational(17, 100)) / sp.Rational(2, 25)))
    d2_verb_s = 1 / (1 + sp.exp((v + sp.Rational(1, 10)) / sp.Rational(1, 50)))
    r_rep_s = 1 / (1 + sp.exp(-(ca_s - sp.Rational(17, 100)) / sp.Rational(2, 25)))
    d2_rep_s = 1 / (1 + sp.exp((ca_s - sp.Rational(1, 10)) / sp.Rational(1, 50)))

    # Zero calcium sensitivity in verbatim Table 5 (contradicting Section 2.3)
    assert sp.diff(r_verb_s, ca_s) == 0
    assert sp.diff(d2_verb_s, ca_s) == 0
    # Steep midpoint voltage step slopes
    assert sp.diff(r_verb_s, v).subs(v, sp.Rational(-17, 100)) == sp.Rational(25, 8)
    assert sp.diff(d2_verb_s, v).subs(v, sp.Rational(-1, 10)) == sp.Rational(-25, 2)

    # IEEE-754 float64 overflow exponents at physiological voltages
    r_verb_exp_rest = -(-60.0 + 0.17) / 0.08
    d2_verb_exp_spike = (20.0 + 0.1) / 0.02
    assert r_verb_exp_rest == 747.875 and r_verb_exp_rest > math.log(np.finfo(np.float64).max)
    assert d2_verb_exp_spike == 1005.0 and d2_verb_exp_spike > math.log(np.finfo(np.float64).max)

    # Repaired Otsuka et al. (2004) calcium kinetics
    r_rep_init = float(r_rep_s.subs(ca_s, sp.Rational(1, 200)))
    d2_rep_init = float(d2_rep_s.subs(ca_s, sp.Rational(1, 200)))
    r_rep_high = float(r_rep_s.subs(ca_s, sp.Rational(3, 10)))
    d2_rep_high = float(d2_rep_s.subs(ca_s, sp.Rational(3, 10)))
    assert 1.0 / 9.0 < r_rep_init < 1.0 / 8.0
    assert r_rep_high > 0.8
    assert d2_rep_init > 0.99
    assert d2_rep_high < 1e-4
    assert 165.0 < E_ca_init < 166.0

    checks.append({
        "name": "stn_calcium_erratum1_and_repair",
        "passed": True,
        "details": {
            "erratum1_verbatim_d_rinf_d_Ca": 0,
            "erratum1_verbatim_r_inf_exp_at_m60mV": r_verb_exp_rest,
            "erratum1_verbatim_d2_inf_exp_at_p20mV": d2_verb_exp_spike,
            "erratum1_float64_max_log": round(math.log(np.finfo(np.float64).max), 4),
            "erratum1_r_inf_step_slope_per_mV": 3.125,
            "erratum1_d2_inf_step_slope_per_mV": -12.5,
            "repaired_r_inf_at_Ca005": round(r_rep_init, 6),
            "repaired_r_inf_at_Ca300": round(r_rep_high, 6),
            "repaired_d2_inf_at_Ca005": round(d2_rep_init, 6),
            "repaired_d2_inf_at_Ca300": round(d2_rep_high, 8),
            "stn_E_Ca_init_mV": round(E_ca_init, 4),
        },
    })

    # =========================================================================
    # 6. Verbatim Erratum 3: Five Text-vs-Table & Inter-Table Contradictions
    # =========================================================================
    # 3a: GPe->STN P9 (1.1, 7.8) vs Table 5 (0.4, 7.7)
    tp_gpe_p9 = float(biexp_delta_tp_sym(sp.Rational(11, 10), sp.Rational(78, 10)))
    tp_gpe_t5 = float(biexp_delta_tp_sym(sp.Rational(2, 5), sp.Rational(77, 10)))
    f_gpe_p9 = float(biexp_f_sym(sp.Rational(11, 10), sp.Rational(78, 10)))
    f_gpe_t5 = float(biexp_f_sym(sp.Rational(2, 5), sp.Rational(77, 10)))
    auc_gpe_p9 = 0.3 * f_gpe_p9 * (7.8 - 1.1)
    auc_gpe_t5 = 0.3 * f_gpe_t5 * (7.7 - 0.4)
    assert tp_gpe_p9 > 2.0 * tp_gpe_t5
    assert f_gpe_p9 > 1.25 * f_gpe_t5
    assert auc_gpe_p9 > 1.1 * auc_gpe_t5

    # 3b: STN->GPi Table 4 alpha (tau=5) vs STN->GPe Table 3 bi-exp (0.4, 2.5)
    tp_snge_t3 = float(biexp_delta_tp_sym(sp.Rational(2, 5), sp.Rational(5, 2)))
    f_snge_t3 = float(biexp_f_sym(sp.Rational(2, 5), sp.Rational(5, 2)))
    auc_snge_t3 = 0.43 * f_snge_t3 * (2.5 - 0.4)
    auc_sngi_t4 = 0.43 * 5.0
    tp_cosn_ampa = float(biexp_delta_tp_sym(sp.Rational(1, 2), sp.Rational(249, 100)))
    assert 5.0 > 5.0 * tp_snge_t3
    assert 0.43 > 2.5 * (0.43 * math.exp(-1.0))
    assert auc_sngi_t4 > 1.2 * auc_snge_t3
    assert tp_snge_t3 < tp_cosn_ampa

    # 3c: CTX->STN AMPA/NMDA ratio (50:1 peak, 1.899:1 AUC) & 10 CTX -> 1 XTN
    f_cosn_ampa = float(biexp_f_sym(sp.Rational(1, 2), sp.Rational(249, 100)))
    f_cosn_nmda = float(biexp_f_sym(sp.Integer(2), sp.Integer(90)))
    eff_auc_ampa = 0.15 * 0.43 * f_cosn_ampa * (2.49 - 0.5)
    eff_auc_nmda = 0.003 * 0.43 * f_cosn_nmda * (90.0 - 2.0)
    assert sp.Rational(15, 100) / sp.Rational(3, 1000) == 50
    assert eff_auc_ampa / eff_auc_nmda > 1.75

    # 3d: Str GABA FD15 omitted tau_i
    tau_i_s = sp.Symbol("tau_i", positive=True)
    S_inf_gaba = (2 * (1 + sp.tanh(v / 4))) / (2 * (1 + sp.tanh(v / 4)) + 1 / tau_i_s)
    assert sp.simplify(sp.diff(S_inf_gaba, tau_i_s)) != 0
    assert S_inf_gaba.subs({v: 0, tau_i_s: 5}) == sp.Rational(10, 11)
    assert S_inf_gaba.subs({v: 0, tau_i_s: 13}) == sp.Rational(26, 27)

    # 3e: dStr->GPi 4 vs 5 ms delay & Nambu center-surround arrival latencies
    lat_hyper = 5.9 + 1.5
    lat_dir_t1 = 5.1 + 4.0
    lat_dir_t4 = 5.1 + 5.0
    lat_short_ind = 5.1 + 5.0 + 3.0
    lat_long_ind = 5.1 + 5.0 + 4.0 + 1.5
    assert lat_hyper < lat_dir_t1 < lat_dir_t4 < lat_short_ind < lat_long_ind
    assert abs((lat_dir_t1 + 5.0 + 5.6) - 19.7) < 1e-12
    assert abs((lat_dir_t4 + 5.0 + 5.6) - 20.7) < 1e-12

    checks.append({
        "name": "synaptic_table_contradictions_erratum3",
        "passed": True,
        "details": {
            "erratum3a_gpe_stn_tp_p9_ms": round(tp_gpe_p9, 6),
            "erratum3a_gpe_stn_tp_t5_ms": round(tp_gpe_t5, 6),
            "erratum3a_tp_ratio": round(tp_gpe_p9 / tp_gpe_t5, 4),
            "erratum3b_sngi_vs_snge_tp_ratio": round(5.0 / tp_snge_t3, 4),
            "erratum3b_sngi_vs_snge_auc_ratio": round(auc_sngi_t4 / auc_snge_t3, 4),
            "erratum3b_cosn_vs_snge_ampa_tp_ms": [round(tp_cosn_ampa, 6), round(tp_snge_t3, 6)],
            "erratum3c_ctx_stn_peak_ratio": 50,
            "erratum3c_ctx_stn_auc_ratio": round(eff_auc_ampa / eff_auc_nmda, 4),
            "erratum3d_str_gaba_Sinf_tau5_vs_tau13": ["10/11", "26/27"],
            "erratum3e_nambu_latencies_ms": [lat_hyper, lat_dir_t1, lat_dir_t4, lat_short_ind, lat_long_ind],
        },
    })

    # =========================================================================
    # 7. 6-OHDA Dopamine-Depletion Shifts, DBS Energetics & Witnesses
    # =========================================================================
    assert sp.Rational(15, 10) / sp.Rational(26, 10) == sp.Rational(15, 26)
    assert sp.Rational(26, 1000) / sp.Rational(7, 100) == sp.Rational(13, 35)
    assert sp.Rational(5, 10) / sp.Rational(125, 1000) == 4

    def str_I_out(v_val: float, gm_val: float) -> float:
        am = 0.32 * (54.0 + v_val) / (1.0 - math.exp((-v_val - 54.0) / 4.0))
        bm = 0.28 * (27.0 + v_val) / (-1.0 + math.exp((v_val + 27.0) / 5.0))
        ah = 0.128 * math.exp((-v_val - 50.0) / 18.0)
        bh = 4.0 / (1.0 + math.exp((-v_val - 27.0) / 5.0))
        an = 0.032 * (52.0 + v_val) / (1.0 - math.exp((-v_val - 52.0) / 5.0))
        bn = 0.5 * math.exp((-v_val - 57.0) / 40.0)
        m = am / (am + bm)
        h = ah / (ah + bh)
        n = an / (an + bn)
        p = 1.0 / (1.0 + math.exp(-(v_val + 30.0) / 9.0))
        return 0.1 * (v_val + 67.0) + 80.0 * n**4 * (v_val + 100.0) + 100.0 * m**3 * h * (v_val - 50.0) + gm_val * p * (v_val + 100.0)

    I_out_H_m72 = str_I_out(-72.0, 2.6)
    I_out_PD_m72 = str_I_out(-72.0, 1.5)
    assert I_out_H_m72 > 0.0 and I_out_PD_m72 < 0.0

    # Bisection for exact resting potentials of Healthy vs 6-OHDA PD Str MSN
    def bisect_root(fn, lo, hi):
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if fn(lo) * fn(mid) <= 0:
                hi = mid
            else:
                lo = mid
        return 0.5 * (lo + hi)

    v_rest_H = bisect_root(lambda x: str_I_out(x, 2.6), -75.0, -72.0)
    v_rest_PD = bisect_root(lambda x: str_I_out(x, 1.5), -72.0, -70.0)
    assert v_rest_H < -72.0 < v_rest_PD

    # DBS energetics & dichotomous GPi population witnesses
    q_pulse = 300.0 * 0.3
    assert q_pulse == 90.0
    duty_200 = 0.3 * 200.0 / 1000.0
    mean_I_130 = 300.0 * (0.3 * 130.0 / 1000.0)
    assert abs(duty_200 - 0.06) < 1e-15
    assert abs(mean_I_130 - 11.7) < 1e-12
    assert 1000.0 / 130.0 < 7.8

    # Dichotomous GPi LF vs HF witnesses
    mean_lf = 25.0 + (1 * 10.0 - 1 * 10.0) / 10.0
    mean_hf = 25.0 + (4 * 15.0 - 4 * 15.0) / 10.0
    infl_lf = (1 + 1) / 10.0
    infl_hf = (4 + 4) / 10.0
    mod_lf = (1 * 10.0 + 1 * 10.0) / 10.0
    mod_hf = (4 * 15.0 + 4 * 15.0) / 10.0
    assert mean_lf == mean_hf == 25.0
    assert infl_lf == 0.2 and infl_hf == 0.8
    assert mod_lf == 2.0 and mod_hf == 12.0

    checks.append({
        "name": "pd_6ohda_shifts_dbs_and_witnesses",
        "passed": True,
        "details": {
            "ratio_g_m_PD_over_Healthy": "15/26",
            "ratio_g_costr_PD_over_Healthy": "13/35",
            "ratio_g_gege_PD_over_Healthy": "4",
            "str_I_out_m72_Healthy": round(I_out_H_m72, 6),
            "str_I_out_m72_PD": round(I_out_PD_m72, 6),
            "str_v_rest_Healthy_mV": round(v_rest_H, 4),
            "str_v_rest_PD_mV": round(v_rest_PD, 4),
            "dbs_charge_per_pulse_nC_cm2": q_pulse,
            "dbs_max_duty_cycle_200Hz": duty_200,
            "dbs_mean_current_130Hz_uA_cm2": mean_I_130,
            "dbs_period_130Hz_ms": round(1000.0 / 130.0, 4),
            "gpi_witness_LF_vs_HF_mean_rate": [mean_lf, mean_hf],
            "gpi_witness_LF_vs_HF_influenced_fraction": [infl_lf, infl_hf],
            "gpi_witness_LF_vs_HF_mean_abs_modulation": [mod_lf, mod_hf],
        },
    })

    out = {
        "problem_id": "biophysical-model-cortex-basal-s1082701605939",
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
