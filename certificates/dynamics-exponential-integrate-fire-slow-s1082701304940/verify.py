#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Victor J. Barranca, Daniel C. Johnson, Jennifer L. Moyher, Joshua P. Sauppe,
Maxim S. Shkarayev, Gregor Kovacic & David Cai (2014),
"Dynamics of the exponential integrate-and-fire model with slow currents and adaptation",
Journal of Computational Neuroscience 37(1), 161-180,
DOI:10.1007/s10827-013-0494-0, PMID:24443127, PMCID:PMC4082791.

Independently verifies all 7 Lean 4 theorem suites (`ExponentialIFAdaptation`) and all 4
verbatim-verified published mathematical errata (checked directly against `PMC4082791.xml`):
1. Pure EIF strict convexity & rheobase saddle-node (Eq. 6), P24 parameter-recovery bijection,
   and Verbatim Erratum 2 (Eqs. 11-12 & IEq5: opposite sign + spurious factor C = 0.29 nF).
2. Finite-time spike blow-up (Eqs. 9-10), quantitative P21 switching-dominance ratio audit
   (7.66x vs claimed two orders of magnitude at V_switch = -30 mV), AMPA alpha-kernel unit area
   and peak (Eq. 5), and exact closed-form van Rossum spike-train metric (Equb-Equc).
3. Adaptive EIF (aEIF, P14 & P28) nullclines, saddle-node vs Andronov-Hopf vs Bogdanov-Takens
   boundary (a * tau_w = C), Type I vs Type II excitability trichotomy, and Barranca et al.
   fitted aEIF witness (a * tau_w = 0.36 > 0.29 = C, strictly Type II).
4. Muscarinic I_M gating kinetics (Eqs. 2-3), exact Boltzmann sigmoid reduction, unimodal
   symmetry & ceiling tau_n^rep(-30) = 5000/3 ms, and Verbatim Erratum 1 (Eq. 3a vs Eq. 3e:
   exact factor-of-9 inversion in tau_n = (1/3)/(alpha_n + beta_n)).
5. Conductance-based 2D mEIF (Eqs. 7a-7b), fast-subsystem convexity & spike-jump threshold
   elevation envelope theorem, conductance Bogdanov-Takens criterion a_eff(V_SN)*tau_n(V_SN) = C,
   and proof that Barranca et al.'s Tables 1-2 pyramidal mEIF is strictly Type II (answering P58).
6. Spike-to-spike adaptation return map (Eq. 8), exact cycle-mean identity n_bar = n_inf + j*tau/T,
   divisive steady-state f-I slope reduction, and calcium AHP Michaelis-Menten kinetics / unified
   cEIF Bogdanov-Takens identity (Eq. 16, Eque-Equg, Tables 9-10).
7. Appendix Hodgkin-Huxley Verbatim Errata 3 & 4 (Equr: +20 mV shift in beta_h; Equw: missing /5
   divisor in alpha_n collapsing alpha_n(-70) by > 10^12x), Eq. (13) critical exponent & Table 7,
   Eq. (14) periodic-drive envelope, Eq. (15) network mean-field, and Tables 4 & 8 speedups.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Pure EIF Convexity, Rheobase, P24 Bijection & Verbatim Erratum 2
    # =========================================================================
    V, I = sp.symbols("V I", real=True)
    C_s, gL_s, VL_s, VT_s, DT_s = sp.symbols("C g_L V_L V_T Delta_T", positive=True)
    VL_r, VT_r = sp.symbols("V_Lr V_Tr", real=True)

    f_eif = (gL_s * (VL_r - V + DT_s * sp.exp((V - VT_r) / DT_s)) + I) / C_s
    df_eif = sp.simplify(sp.diff(f_eif, V))
    d2f_eif = sp.simplify(sp.diff(df_eif, V))
    assert sp.simplify(df_eif - (gL_s / C_s) * (sp.exp((V - VT_r) / DT_s) - 1)) == 0
    assert sp.simplify(d2f_eif - (gL_s / (C_s * DT_s)) * sp.exp((V - VT_r) / DT_s)) == 0

    I_rh_sym = gL_s * (VT_r - VL_r - DT_s)
    assert sp.simplify(f_eif.subs([(V, VT_r), (I, I_rh_sym)])) == 0
    assert sp.simplify(df_eif.subs(V, VT_r)) == 0

    # P24 exponential-linear regression recovery bijection
    F_rep = (gL_s / C_s) * (VL_r - V + DT_s * sp.exp((V - VT_r) / DT_s))
    alpha_c = gL_s * VL_r / C_s
    beta_c = -gL_s / C_s
    gamma_c = (gL_s * DT_s / C_s) * sp.exp(-VT_r / DT_s)
    delta_c = 1 / DT_s
    assert sp.simplify(F_rep - (alpha_c + beta_c * V + gamma_c * sp.exp(delta_c * V))) == 0
    gL_rec = sp.simplify(-C_s * beta_c)
    VL_rec = sp.simplify(-alpha_c / beta_c)
    DT_rec = sp.simplify(1 / delta_c)
    VT_rec = sp.simplify(-(1 / delta_c) * sp.log(sp.simplify(-gamma_c * delta_c / beta_c)))
    assert gL_rec == gL_s and VL_rec == VL_r and DT_rec == DT_s and sp.simplify(VT_rec - VT_r) == 0

    # Verbatim Erratum 2 (Eqs. 11-12 & IEq5)
    F_verb = gL_s * (VL_r - V + DT_s * sp.exp((V - VT_r) / DT_s))
    I_ionic_rep = sp.simplify(-C_s * F_rep)
    I_ionic_verb = sp.simplify(C_s * F_verb)
    assert sp.simplify(I_ionic_verb + C_s * I_ionic_rep) == 0
    # Concrete Tables 1 & 2 parameters
    C_val = sp.Rational(29, 100)
    gL_val = sp.Rational(29, 1000)
    VL_val = sp.Integer(-70)
    VT_val = sp.Integer(-46)
    DT_val = sp.Rational(18, 5)
    I_rh_t12 = gL_val * (VT_val - VL_val - DT_val)
    assert I_rh_t12 == sp.Rational(7395, 12500)  # 0.5916 nA
    I_rh_fig6 = gL_val * (sp.Rational(-449, 10) - VL_val - sp.Rational(41, 10))
    assert I_rh_fig6 == sp.Rational(609, 1000)  # 0.609 nA
    I_ionic_rep_m46 = sp.simplify(I_ionic_rep.subs(
        [(C_s, C_val), (gL_s, gL_val), (VL_r, VL_val), (VT_r, VT_val), (DT_s, DT_val), (V, VT_val)]
    ))
    I_ionic_verb_m46 = sp.simplify(I_ionic_verb.subs(
        [(C_s, C_val), (gL_s, gL_val), (VL_r, VL_val), (VT_r, VT_val), (DT_s, DT_val), (V, VT_val)]
    ))
    assert I_ionic_rep_m46 == sp.Rational(7395, 12500)
    assert I_ionic_verb_m46 == sp.Rational(-214455, 1250000)
    assert I_ionic_verb_m46 / I_ionic_rep_m46 == -C_val

    checks.append({
        "name": "eif_convexity_rheobase_and_erratum2",
        "passed": True,
        "details": {
            "tau_m_ms_exact": float(C_val / gL_val),
            "rheobase_table12_nA": float(I_rh_t12),
            "rheobase_fig6_nA": float(I_rh_fig6),
            "p24_bijection_exact": True,
            "erratum2_ratio_verb_over_rep": str(sp.simplify(I_ionic_verb / I_ionic_rep)),
            "erratum2_m46_true_nA": float(I_ionic_rep_m46),
            "erratum2_m46_verbatim_nA": float(I_ionic_verb_m46),
        },
    })

    # =========================================================================
    # 2. Analytic Blow-Up (Eqs. 9-10), P21 Audit, AMPA Kernel & Van Rossum
    # =========================================================================
    t, t0, V0 = sp.symbols("t t_0 V_0", real=True)
    arg_b = sp.exp(-(V0 - VT_r) / DT_s) + (gL_s / C_s) * (t0 - t)
    V_blow = VT_r - DT_s * sp.log(arg_b)
    assert sp.simplify(V_blow.subs(t, t0) - V0) == 0
    lhs_ode = sp.simplify(C_s * sp.diff(V_blow, t))
    rhs_ode = sp.simplify(gL_s * DT_s * sp.exp((V_blow - VT_r) / DT_s))
    assert sp.simplify(lhs_ode - rhs_ode) == 0
    t_spike_sym = sp.solve(arg_b, t)[0]
    assert sp.simplify(t_spike_sym - (t0 + (C_s / gL_s) * sp.exp(-(V0 - VT_r) / DT_s))) == 0

    # P21 switching dominance audit at V_switch = -30 mV
    p21_ratio_sym = (DT_val * sp.exp((-30 - VT_val) / DT_val)) / (-30 - VL_val)
    assert sp.simplify(p21_ratio_sym - sp.Rational(9, 100) * sp.exp(sp.Rational(40, 9))) == 0
    p21_ratio_num = float(p21_ratio_sym.evalf())
    assert 7.0 < p21_ratio_num < 9.0
    t_blow_m30 = float(((C_val / gL_val) * sp.exp(-(-30 - VT_val) / DT_val)).evalf())
    assert abs(t_blow_m30 - 0.117436) < 1e-5

    # AMPA alpha kernel Eq. (5)
    tau_s = sp.symbols("tau_syn", positive=True)
    G_ampa = (t / tau_s**2) * sp.exp(-t / tau_s)
    ampa_integral = sp.integrate(G_ampa, (t, 0, sp.oo))
    assert ampa_integral == 1
    dG = sp.simplify(sp.diff(G_ampa, t))
    peak_t = sp.solve(dG, t)
    assert peak_t == [tau_s]
    assert sp.simplify(G_ampa.subs(t, tau_s) - 1 / (sp.E * tau_s)) == 0

    # Van Rossum squared distance (Equb-Equc) exact symbolic & quadrature check
    tc_s = sp.symbols("t_c", positive=True)
    u_s, v_s = sp.symbols("u v", nonnegative=True)
    # Assume u <= v: integrate on (u, v) and (v, oo)
    I_vr_mid = sp.integrate(sp.exp(-2 * (t - u_s) / tc_s), (t, u_s, v_s))
    I_vr_tail = sp.integrate(
        (sp.exp(-(t - u_s) / tc_s) - sp.exp(-(t - v_s) / tc_s)) ** 2, (t, v_s, sp.oo)
    )
    D2_vr = sp.simplify((I_vr_mid + I_vr_tail) / tc_s)
    assert sp.simplify(D2_vr - (1 - sp.exp(-(v_s - u_s) / tc_s))) == 0
    # Numerical check with Table 2/P25 tc = 5 ms, spikes at 10.0 and 12.5 ms
    t_grid = np.linspace(0.0, 200.0, 200001)
    f_tr = np.where(t_grid >= 10.0, np.exp(-(t_grid - 10.0) / 5.0), 0.0)
    g_tr = np.where(t_grid >= 12.5, np.exp(-(t_grid - 12.5) / 5.0), 0.0)
    vr_num = float(np.trapezoid((f_tr - g_tr) ** 2, t_grid) / 5.0)
    vr_exact = 1.0 - math.exp(-2.5 / 5.0)
    assert abs(vr_num - vr_exact) < 1e-4

    checks.append({
        "name": "eif_blowup_p21_ampa_and_van_rossum",
        "passed": True,
        "details": {
            "eq10_solves_eq9_exact": True,
            "blowup_time_from_m30_ms": round(t_blow_m30, 6),
            "p21_exp_to_leak_ratio_at_m30": round(p21_ratio_num, 6),
            "ampa_unit_integral": int(ampa_integral),
            "van_rossum_closed_form": str(D2_vr),
            "van_rossum_quadrature_err": round(abs(vr_num - vr_exact), 7),
        },
    })

    # =========================================================================
    # 3. Adaptive EIF (aEIF, P14 & P28) Nullclines, Bifurcations & Type I/II
    # =========================================================================
    a_s, tw_s = sp.symbols("a tau_w", positive=True)
    I_eq_aeif = (gL_s + a_s) * (V - VL_r) - gL_s * DT_s * sp.exp((V - VT_r) / DT_s)
    V_SN_aeif = VT_r + DT_s * sp.log(1 + a_s / gL_s)
    V_H_aeif = VT_r + DT_s * sp.log(1 + C_s / (gL_s * tw_s))
    J_aeif = sp.Matrix([
        [(gL_s / C_s) * (sp.exp((V - VT_r) / DT_s) - 1), -1 / C_s],
        [a_s / tw_s, -1 / tw_s],
    ])
    tr_aeif = sp.simplify(J_aeif.trace())
    det_aeif = sp.simplify(J_aeif.det())
    assert sp.simplify(det_aeif - sp.diff(I_eq_aeif, V) / (C_s * tw_s)) == 0
    assert sp.simplify(det_aeif.subs(V, V_SN_aeif)) == 0
    assert sp.simplify(tr_aeif.subs(V, V_H_aeif)) == 0
    assert sp.simplify(tr_aeif.subs(V, V_SN_aeif) - (a_s * tw_s - C_s) / (C_s * tw_s)) == 0
    assert sp.simplify(det_aeif.subs(V, V_H_aeif) - (a_s * tw_s - C_s) / (C_s * tw_s**2)) == 0

    # Barranca et al. P28 aEIF witness
    a_val = sp.Rational(3, 1000)
    tw_val = sp.Integer(120)
    a_BT = C_val / tw_val
    assert a_BT == sp.Rational(29, 12000)
    assert a_val * tw_val == sp.Rational(9, 25)
    assert a_val * tw_val > C_val  # strictly Type II
    subs_aeif = [(C_s, C_val), (gL_s, gL_val), (VL_r, VL_val), (VT_r, VT_val),
                 (DT_s, DT_val), (a_s, a_val), (tw_s, tw_val)]
    V_SN_num = float(V_SN_aeif.subs(subs_aeif).evalf())
    V_H_num = float(V_H_aeif.subs(subs_aeif).evalf())
    I_SN_num = float(I_eq_aeif.subs(subs_aeif).subs(V, V_SN_aeif.subs(subs_aeif)).evalf())
    I_H_num = float(I_eq_aeif.subs(subs_aeif).subs(V, V_H_aeif.subs(subs_aeif)).evalf())
    omega_H_num = float(sp.sqrt(det_aeif.subs(subs_aeif).subs(V, V_H_aeif.subs(subs_aeif))).evalf())
    assert V_H_num < V_SN_num and I_H_num < I_SN_num and omega_H_num > 0

    checks.append({
        "name": "aeif_nullclines_bifurcations_and_type_classification",
        "passed": True,
        "details": {
            "a_BT_uS": round(float(a_BT), 6),
            "a_times_tau_w_nF": float(a_val * tw_val),
            "C_nF": float(C_val),
            "excitability_class": "Type II (Andronov-Hopf before Saddle-Node)",
            "V_H_mV": round(V_H_num, 6),
            "V_SN_mV": round(V_SN_num, 6),
            "I_H_nA": round(I_H_num, 6),
            "I_SN_nA": round(I_SN_num, 6),
            "hopf_freq_Hz": round(1000.0 * omega_H_num / (2.0 * math.pi), 6),
        },
    })

    # =========================================================================
    # 4. Muscarinic I_M Kinetics (Eqs. 2-3), Boltzmann & Verbatim Erratum 1
    # =========================================================================
    n_s = sp.symbols("n", real=True)
    alpha_M = sp.Rational(1, 10000) * (V + 30) / (1 - sp.exp(-(V + 30) / 9))
    beta_M = sp.Rational(-1, 10000) * (V + 30) / (1 - sp.exp((V + 30) / 9))
    n_inf_M = 1 / (1 + sp.exp(-(V + 30) / 9))
    assert sp.simplify(alpha_M / (alpha_M + beta_M) - n_inf_M) == 0
    assert sp.limit(alpha_M, V, -30) == sp.Rational(9, 10000)
    assert sp.limit(beta_M, V, -30) == sp.Rational(9, 10000)

    tau_M_rep = 3 / (alpha_M + beta_M)
    tau_M_err = sp.Rational(1, 3) / (alpha_M + beta_M)
    dn_direct = sp.Rational(1, 3) * (alpha_M * (1 - n_s) - beta_M * n_s)
    dn_rep = (n_inf_M - n_s) / tau_M_rep
    dn_err = (n_inf_M - n_s) / tau_M_err
    assert sp.simplify(dn_direct - dn_rep) == 0
    assert sp.simplify(dn_err - 9 * dn_direct) == 0
    assert sp.simplify(tau_M_rep / tau_M_err) == 9
    tau_peak_rep = sp.limit(tau_M_rep, V, -30)
    tau_peak_err = sp.limit(tau_M_err, V, -30)
    assert tau_peak_rep == sp.Rational(5000, 3)
    assert tau_peak_err == sp.Rational(5000, 27)
    # Symmetry around V = -30
    u_sym = sp.symbols("u_sym", real=True)
    assert sp.simplify(tau_M_rep.subs(V, -30 - u_sym) - tau_M_rep.subs(V, -30 + u_sym)) == 0

    checks.append({
        "name": "muscarinic_kinetics_boltzmann_and_erratum1",
        "passed": True,
        "details": {
            "boltzmann_reduction_exact": True,
            "tau_peak_repaired_ms": str(tau_peak_rep),
            "tau_peak_verbatim_eq3e_ms": str(tau_peak_err),
            "erratum1_rate_multiplier": 9,
            "tau_symmetric_about_m30": True,
        },
    })

    # =========================================================================
    # 5. Conductance-Based 2D mEIF Bifurcations & Type II Proof (Answering P58)
    # =========================================================================
    gM_s, VK_r = sp.symbols("g_M V_K", real=True)
    gM_p = sp.symbols("g_Mp", positive=True)
    n_p = sp.symbols("n_p", nonnegative=True)
    V_min_n = VT_r + DT_s * sp.log(1 + (gM_p / gL_s) * n_p)
    I_rh_fast = gL_s * (V_min_n - VL_r - DT_s) + gM_p * n_p * (V_min_n - VK_r - DT_s)
    assert sp.simplify(sp.diff(I_rh_fast, n_p) - gM_p * (V_min_n - VK_r)) == 0

    # Symbolic 2D mEIF Jacobian determinant & saddle-node trace identity
    ni_f = sp.Function("n_inf")(V)
    tn_f = sp.Function("tau_n")(V)
    I_eq_meif_sym = gL_s * (V - VL_r - DT_s * sp.exp((V - VT_r) / DT_s)) + gM_p * ni_f * (V - VK_r)
    J_meif_sym = sp.Matrix([
        [(gL_s / C_s) * (sp.exp((V - VT_r) / DT_s) - 1) - (gM_p / C_s) * ni_f,
         -(gM_p / C_s) * (V - VK_r)],
        [sp.diff(ni_f, V) / tn_f, -1 / tn_f],
    ])
    assert sp.simplify(J_meif_sym.det() - sp.diff(I_eq_meif_sym, V) / (C_s * tn_f)) == 0
    a_eff_sym = gM_p * (V - VK_r) * sp.diff(ni_f, V)
    # Eliminate gL*(exp - 1) - gM*n_inf using det = 0 => equals a_eff_sym
    tr_at_sn = sp.simplify(
        J_meif_sym.trace() + sp.diff(I_eq_meif_sym, V) / C_s - (a_eff_sym * tn_f - C_s) / (C_s * tn_f)
    )
    assert tr_at_sn == 0

    # Concrete Barranca et al. Tables 1-2 pyramidal mEIF numerical root finding
    gM_val = 0.0203
    VK_val = -90.0
    jM_val = 0.014
    C_f, gL_f, VL_f, VT_f, DT_f = 0.29, 0.029, -70.0, -46.0, 3.6
    assert abs(gM_val / gL_f - 0.7) < 1e-15

    def n_inf_num(v: float) -> float:
        return 1.0 / (1.0 + math.exp(-(v + 30.0) / 9.0))

    def tau_rep_num(v: float) -> float:
        u = (v + 30.0) / 9.0
        if abs(u) < 1e-8:
            return 5000.0 / 3.0
        a = 0.0001 * (v + 30.0) / (1.0 - math.exp(-u))
        b = -0.0001 * (v + 30.0) / (1.0 - math.exp(u))
        return 3.0 / (a + b)

    def meif_Ieq(v: float) -> float:
        return gL_f * (v - VL_f - DT_f * math.exp((v - VT_f) / DT_f)) + gM_val * n_inf_num(v) * (v - VK_val)

    def meif_Ieq_d(v: float) -> float:
        ni = n_inf_num(v)
        return gL_f * (1.0 - math.exp((v - VT_f) / DT_f)) + gM_val * ni + gM_val * (v - VK_val) * ni * (1.0 - ni) / 9.0

    def meif_tr(v: float, scale_tau: float = 1.0) -> float:
        ni = n_inf_num(v)
        return (gL_f / C_f) * (math.exp((v - VT_f) / DT_f) - 1.0) - (gM_val / C_f) * ni - 1.0 / (scale_tau * tau_rep_num(v))

    def bisect(fn, lo: float, hi: float, iters: int = 80) -> float:
        flo = fn(lo)
        for _ in range(iters):
            mid = 0.5 * (lo + hi)
            if flo * fn(mid) <= 0.0:
                hi = mid
            else:
                lo = mid
                flo = fn(mid)
        return 0.5 * (lo + hi)

    V_H_meif = bisect(lambda v: meif_tr(v, 1.0), -46.0, -45.0)
    V_H_meif_err = bisect(lambda v: meif_tr(v, 1.0 / 9.0), -46.0, -45.0)
    V_SN_meif = bisect(meif_Ieq_d, -45.0, -43.5)
    I_H_meif = meif_Ieq(V_H_meif)
    I_SN_meif = meif_Ieq(V_SN_meif)
    ni_sn = n_inf_num(V_SN_meif)
    a_eff_sn = gM_val * (V_SN_meif - VK_val) * ni_sn * (1.0 - ni_sn) / 9.0
    tau_sn = tau_rep_num(V_SN_meif)
    assert -46.0 < V_H_meif < -45.0 < V_SN_meif < -43.5
    assert meif_Ieq_d(V_H_meif) > 0.0 and meif_tr(V_SN_meif, 1.0) > 0.0
    assert a_eff_sn * tau_sn > 10.0 * C_f
    jump_lb_nA = gM_val * jM_val * (VT_f - VK_val)
    assert abs(jump_lb_nA - 0.0125048) < 1e-7

    checks.append({
        "name": "meif_conductance_bifurcations_and_type2_proof",
        "passed": True,
        "details": {
            "envelope_theorem_exact": True,
            "master_sn_trace_identity_exact": True,
            "V_H_meif_mV": round(V_H_meif, 6),
            "V_H_meif_erratum1_mV": round(V_H_meif_err, 6),
            "V_SN_meif_mV": round(V_SN_meif, 6),
            "I_H_meif_nA": round(I_H_meif, 6),
            "I_SN_meif_nA": round(I_SN_meif, 6),
            "a_eff_VSN_uS": round(a_eff_sn, 6),
            "tau_n_VSN_ms": round(tau_sn, 3),
            "a_eff_times_tau_over_C": round(a_eff_sn * tau_sn / C_f, 3),
            "per_spike_rheobase_lower_bound_nA": round(jump_lb_nA, 6),
        },
    })

    # =========================================================================
    # 6. Adaptation Return Map (Eq. 8), Linearized f-I Law & Calcium AHP
    # =========================================================================
    nInf_s, tau_a, j_s, T_s = sp.symbols("n_inf tau j T", positive=True)
    n_star_post = nInf_s + j_s / (1 - sp.exp(-T_s / tau_a))
    phi_at_star = nInf_s + (n_star_post - nInf_s) * sp.exp(-T_s / tau_a) + j_s
    assert sp.simplify(phi_at_star - n_star_post) == 0
    cycle_mean = sp.simplify(
        sp.integrate(nInf_s + (n_star_post - nInf_s) * sp.exp(-t / tau_a), (t, 0, T_s), conds="none") / T_s
    )
    assert sp.simplify(cycle_mean - (nInf_s + j_s * tau_a / T_s)) == 0

    kap_s, I0_s, gAd_s = sp.symbols("kappa I_0 g_ad", positive=True)
    f_ss = kap_s * (I - (I0_s + gAd_s * nInf_s)) / (1 + kap_s * gAd_s * j_s * tau_a)
    assert sp.simplify(f_ss - kap_s * (I - I0_s - gAd_s * (nInf_s + j_s * tau_a * f_ss))) == 0

    # Calcium AHP Michaelis-Menten gate & Table 9 ratio
    c_s = sp.symbols("c", nonnegative=True)
    h_ahp = c_s / (30 + c_s)
    assert sp.simplify(sp.diff(h_ahp, c_s) - 30 / (30 + c_s) ** 2) == 0
    assert sp.simplify(sp.diff(h_ahp, c_s, 2) + 60 / (30 + c_s) ** 3) == 0
    assert h_ahp.subs(c_s, 30) == sp.Rational(1, 2)
    gAHP_val = 40 * gL_val
    gAHP_over_gM = gAHP_val / sp.Rational(203, 10000)
    assert gAHP_over_gM == sp.Rational(400, 7)

    # P19 saturation check at Table 5 observed rate 0.011 spikes/ms (T = 1/0.011 = 90.91 ms)
    T_obs = 1.0 / 0.011
    tau_obs = tau_rep_num(-50.0)
    n_inf_obs = n_inf_num(-50.0)
    n_post_obs = n_inf_obs + jM_val / (1.0 - math.exp(-T_obs / tau_obs))
    assert n_post_obs < 0.99

    checks.append({
        "name": "adaptation_return_map_fi_law_and_ahp_kinetics",
        "passed": True,
        "details": {
            "cycle_mean_exact_identity": str(cycle_mean),
            "fi_linear_steady_state_exact": True,
            "ahp_half_saturation_K": 30,
            "gAHP_over_gM_exact": str(gAHP_over_gM),
            "p19_steady_post_spike_n_at_11Hz": round(n_post_obs, 6),
        },
    })

    # =========================================================================
    # 7. Appendix HH Errata 3 & 4 (Equr, Equw), Eq. (13)-(15) & Benchmarks
    # =========================================================================
    bh_verb = 4 / (1 + sp.exp((-V + 10) / 5))
    bh_rep = 4 / (1 + sp.exp(-(V + 10) / 5))
    assert sp.simplify(bh_verb - bh_rep.subs(V, V - 20)) == 0
    bh_ratio_m10 = sp.simplify(bh_rep.subs(V, -10) / bh_verb.subs(V, -10))
    assert sp.simplify(bh_ratio_m10 - (1 + sp.exp(4)) / 2) == 0
    bh_ratio_m10_f = float(bh_ratio_m10.evalf())
    assert bh_ratio_m10_f > 27.0
    # h_inf and tau_h impact at V = -10 mV
    ah_m10 = float((sp.Rational(128, 1000) * sp.exp(-(-10 + 33) / sp.Integer(18))).evalf())
    bh_v_m10 = float(bh_verb.subs(V, -10).evalf())
    bh_r_m10 = float(bh_rep.subs(V, -10).evalf())
    h_inf_v = ah_m10 / (ah_m10 + bh_v_m10)
    h_inf_r = ah_m10 / (ah_m10 + bh_r_m10)

    ak_verb = sp.Rational(-32, 1000) * (V + 35) / (sp.exp(-(V + 35)) - 1)
    ak_rep = sp.Rational(-32, 1000) * (V + 35) / (sp.exp(-(V + 35) / 5) - 1)
    lim_ak_v = sp.limit(ak_verb, V, -35)
    lim_ak_r = sp.limit(ak_rep, V, -35)
    assert lim_ak_v == sp.Rational(32, 1000) and lim_ak_r == sp.Rational(160, 1000)
    assert lim_ak_r == 5 * lim_ak_v
    ak_ratio_m70 = float((ak_verb.subs(V, -70) / ak_rep.subs(V, -70)).evalf())
    assert ak_ratio_m70 < 1e-12

    # Table 7, Eq. (14), Eq. (15), Tables 4 & 8
    delta_rel_err = sp.Rational(64 - 58, 58)
    assert delta_rel_err == sp.Rational(3, 29)
    net_g_mean = sp.Rational(1, 20) * 1 + sp.Rational(9, 10) * 1 * sp.Rational(126, 10000)
    assert net_g_mean == sp.Rational(3067, 50000)
    speedups = [1 - 4 / 28, 1 - 6 / 42, 1 - 8 / 57, 1 - 8 / 60, 1 - 10 / 78, 1 - 14 / 100]
    assert all(s > 0.85 for s in speedups)

    checks.append({
        "name": "appendix_hh_errata3_4_and_published_benchmarks",
        "passed": True,
        "details": {
            "erratum3_beta_h_shift_mV": 20,
            "erratum3_ratio_at_m10": round(bh_ratio_m10_f, 6),
            "erratum3_h_inf_m10_verbatim": round(h_inf_v, 6),
            "erratum3_h_inf_m10_repaired": round(h_inf_r, 6),
            "erratum4_alpha_n_m35_limit_ratio": 5,
            "erratum4_alpha_n_m70_ratio": float(f"{ak_ratio_m70:.4e}"),
            "table7_delta_rel_err_exact": str(delta_rel_err),
            "table7_delta_rel_err_pct": round(100.0 * float(delta_rel_err), 4),
            "eq15_network_mean_cond_uS": float(net_g_mean),
            "tables4_8_min_speedup_pct": round(100.0 * min(speedups), 2),
        },
    })

    out = {
        "problem_id": "dynamics-exponential-integrate-fire-slow-s1082701304940",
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
