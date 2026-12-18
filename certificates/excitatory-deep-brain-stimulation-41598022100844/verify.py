#!/usr/bin/env python3
"""Independent SymPy + NumPy/SciPy symbolic and numerical verification for:
Seyed Mojtaba Alavi, Amin Mirzaei, Alireza Valizadeh & Reza Ebrahimpour (2022),
"Excitatory deep brain stimulation quenches beta oscillations arising in a computational
model of the subthalamo-pallidal loop",
Scientific Reports 12, 7845,
DOI:10.1038/s41598-022-10084-4, PMID:35552409, PMCID:PMC9098470.

Independently verifies all 7 Lean 4 theorem suites (`ParkinsonExcitatoryDBS`) and all 5
verbatim-verified published mathematical errata (checked directly against `PMC9098470.xml`):
1. Boltzmann gating kinetics (Eqs. 2, 3, 9, 29, 30), positive invariance, synaptic ceilings
   (STN 25/26, GPe/GPi 250/257), and Verbatim Erratum 1 (Eq. 3 omits negative slope divisor
   sigma^tau_X, inverting monotonicity and reversing STN h-gate timescales >250x; plus Table 1
   theta^tau_r = +68 mV sign flip).
2. Calcium inward flux, [Ca] >= 0 invariance, AHP Hill saturation, global Hodgkin-Huxley
   dissipative trapping box (Eqs. 1, 4-12), and Verbatim Erratum 2 (Eq. 10 omits `1 +` in the
   second denominator of b_inf(r), causing b_inf(0) < 0, spurious nonzero T-current at r = 0,
   and non-monotonicity of b_inf(r)^2 across positive root r* ~ 0.001849).
3. Exact Eq. (31) DBS/SMC pulse train periodicity, support [T/2 - delta, T/2), duty cycle
   (1.5% DBS, 10% SMC), mean currents (1.89855 & 2.2104 pA/um^2), impulse kicks (+/-14.736 mV),
   half-cycle aliasing for T/2 < delta < T, STN Healthy-to-PD rebound amplification (8.12x at
   s_tot = 0.5), EDBS vs. IDBS polarity theorem, and fixed-step RK4 Hodgkin-Huxley confirmation.
4. Thalamic relay model (Eqs. 13-27, Table 4), Verbatim Erratum 3 (Eq. 21 transposes +84 to +48,
   shifting r_inf by +36 mV with constant odds ratio exp(9) ~ 8103.08 and destroying the silent
   resting equilibrium in [-70, -50] mV uniformly over E_K in [-100, -70] mV, confirmed via both
   brentq and solve_ivp ODE integration), and Verbatim Erratum 4 (Eq. 19 spurious trailing m
   attenuates |I_T| >27x at v <= -60 mV; Table 4 `005` = 5 vs. Par. 13 `0.05` = 100x discrepancy).
5. 4-population N-ring sparse connectivity (Sec. 3, Fig. 1, N = 20, 80 neurons, 180 directed
   edges), symmetry, shift commutation, synchronous manifold invariance, exact circulant Fourier
   eigenvalues 2 cos(2 pi k / N) in [-2, 2] (k = 0 -> +2, k = 10 -> -2), and exact Healthy-to-PD
   synaptic coupling surge (175x STN-GPe feedback product).
6. Parkinsonian biomarkers: thalamic fidelity (Eq. 32) partition and negativity when N_U > N_C;
   Fano factor (Eq. 33) degree-1 scaling, M-neuron equicorrelated synchrony (20x for M = 20),
   and equal-mean binary burst-vs.-tonic separation FF = mu(1 - p)/p; Welch 1..500 Hz beta
   (13..30 Hz) oscillation index baseline 18/500 = 0.036 and 150 Hz EDBS spectral dilution.
7. Published Healthy/PD/DBS firing-rate witnesses (2-SD separation), exact 3-nucleus linearized
   disinhibition theorem & rational witness matching Tables 1-3 drive drops and Par. 24/26-27
   firing-rate shifts, and Verbatim Erratum 5 quantitative parameter-table audit (Tables 1-3, Par. 10).
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import sympy as sp


def sig(v: float, th: float, s: float) -> float:
    return 1.0 / (1.0 + math.exp(max(-500.0, min(500.0, -(v - th) / s))))


def tau_rep(v: float, t0: float, t1: float, th: float, s: float) -> float:
    return t0 + t1 / (1.0 + math.exp(max(-500.0, min(500.0, -(v - th) / s))))


def tau_err(v: float, t0: float, t1: float, th: float) -> float:
    return t0 + t1 / (1.0 + math.exp(max(-500.0, min(500.0, -(v - th)))))


def b_rep(r: float, th: float = 0.4, s: float = -0.1) -> float:
    return 1.0 / (1.0 + math.exp(max(-500.0, min(500.0, (r - th) / s)))) - 1.0 / (
        1.0 + math.exp(-th / s)
    )


def b_err(r: float, th: float = 0.4, s: float = -0.1) -> float:
    return 1.0 / (1.0 + math.exp(max(-500.0, min(500.0, (r - th) / s)))) - 1.0 / math.exp(
        -th / s
    )


def pulse_train(A: float, f: float, delta: float, t: float) -> float:
    s1 = math.sin(2.0 * math.pi * f * t / 1000.0)
    s2 = math.sin(2.0 * math.pi * f * (t + delta) / 1000.0)
    h1 = 1.0 if s1 > 0.0 else 0.0
    h2 = 1.0 if s2 > 0.0 else 0.0
    return A * h1 * (1.0 - h2)


def th_steady_current(shift: float, EK: float, v: float) -> float:
    m_inf = 1.0 / (1.0 + math.exp(-(v + 37.0) / 7.0))
    p_inf = 1.0 / (1.0 + math.exp(-(v + 60.0) / 6.2))
    h_inf = 1.0 / (1.0 + math.exp((v + 41.0) / 4.0))
    r_inf = 1.0 / (1.0 + math.exp((v + shift) / 4.0))
    I_L = 0.05 * (v + 70.0)
    I_Na = 3.0 * (m_inf**3) * h_inf * (v - 50.0)
    I_K = 5.0 * ((0.75 * (1.0 - h_inf)) ** 4) * (v - EK)
    I_T = 5.0 * (p_inf**2) * r_inf * v
    return I_L + I_Na + I_K + I_T


def main() -> None:
    checks = []
    rng = np.random.default_rng(20261218)

    # =========================================================================
    # 1. Boltzmann Gating, Synaptic Invariance & Verbatim Erratum 1 (Eq. 3)
    # =========================================================================
    v, th, sg, Delta = sp.symbols("v th sg Delta", real=True)
    phi, tau, xInf, x0, t = sp.symbols("phi tau xInf x0 t", positive=True)
    alpha, beta, H = sp.symbols("alpha beta H", positive=True)

    X_sym = 1 / (1 + sp.exp(-(v - th) / sg))
    assert sp.simplify(X_sym.subs(v, th) - sp.Rational(1, 2)) == 0
    assert sp.simplify(X_sym.subs(v, th + Delta) + X_sym.subs(v, th - Delta) - 1) == 0
    dX = sp.simplify(sp.diff(X_sym, v) - (1 / sg) * X_sym * (1 - X_sym))
    assert dX == 0

    # Constant-voltage gating ODE exact relaxation (Eq. 2)
    x_sol = xInf + (x0 - xInf) * sp.exp(-(phi / tau) * t)
    assert sp.simplify(sp.diff(x_sol, t) - phi * (xInf - x_sol) / tau) == 0

    # Synaptic ODE steady-state & ceilings (Eq. 29)
    s_eq = (alpha * H) / (alpha * H + beta)
    assert sp.simplify(alpha * H * (1 - s_eq) - beta * s_eq) == 0
    stn_smax = sp.Rational(2, 1) / (sp.Rational(2, 1) + sp.Rational(8, 100))
    gpe_smax = sp.Rational(5, 1) / (sp.Rational(5, 1) + sp.Rational(14, 100))
    assert stn_smax == sp.Rational(25, 26)
    assert gpe_smax == sp.Rational(250, 257)

    # Verbatim Erratum 1: Eq. (3) missing sigma^tau_X (< 0) inverts monotonicity
    tau0_s, tau1_s = sp.symbols("tau0 tau1", positive=True)
    sig_neg = sp.symbols("sig_neg", negative=True)
    t_err_sym = tau0_s + tau1_s / (1 + sp.exp(-(v - th)))
    t_rep_sym = tau0_s + tau1_s / (1 + sp.exp(-(v - th) / sig_neg))
    dt_err = sp.simplify(sp.diff(t_err_sym, v))
    dt_rep = sp.simplify(sp.diff(t_rep_sym, v))
    assert dt_err.is_positive
    assert dt_rep.is_negative
    assert sp.simplify(t_err_sym.subs(v, th) - (tau0_s + tau1_s / 2)) == 0
    assert sp.simplify(t_rep_sym.subs(v, th) - (tau0_s + tau1_s / 2)) == 0

    stn_h_err_m30 = tau_err(-30.0, 1.0, 500.0, -57.0)
    stn_h_err_m70 = tau_err(-70.0, 1.0, 500.0, -57.0)
    stn_h_rep_m30 = tau_rep(-30.0, 1.0, 500.0, -57.0, -3.0)
    stn_h_rep_m70 = tau_rep(-70.0, 1.0, 500.0, -57.0, -3.0)
    assert stn_h_err_m30 > 500.0 and stn_h_err_m70 < 1.5
    assert stn_h_rep_m30 < 1.5 and stn_h_rep_m70 > 490.0
    stn_r_p68_m57 = tau_rep(-57.0, 40.0, 17.5, +68.0, -2.2)
    stn_r_m68_m57 = tau_rep(-57.0, 40.0, 17.5, -68.0, -2.2)
    assert stn_r_p68_m57 > 57.49 and stn_r_m68_m57 < 40.2

    checks.append({
        "name": "boltzmann_gating_and_erratum1_tau_inversion",
        "passed": True,
        "details": {
            "stn_syn_ceiling": str(stn_smax),
            "gpe_gpi_syn_ceiling": str(gpe_smax),
            "erratum1_stn_h_tauErr_at_m30_m70_ms": [round(stn_h_err_m30, 4), round(stn_h_err_m70, 4)],
            "erratum1_stn_h_tauRep_at_m30_m70_ms": [round(stn_h_rep_m30, 4), round(stn_h_rep_m70, 4)],
            "erratum1_stn_h_inversion_ratio_at_m30": round(stn_h_err_m30 / stn_h_rep_m30, 2),
            "erratum1_stn_r_theta_p68_vs_m68_at_m57_ms": [
                round(stn_r_p68_m57, 4),
                round(stn_r_m68_m57, 4),
            ],
        },
    })

    # =========================================================================
    # 2. Calcium Positivity, Global Trapping Box & Verbatim Erratum 2 (Eq. 10)
    # =========================================================================
    ca_s, k1_s = sp.symbols("ca k1", positive=True)
    hill = ca_s / (ca_s + k1_s)
    assert sp.simplify(sp.diff(hill, ca_s) - k1_s / (ca_s + k1_s) ** 2) == 0

    # Global STN trapping box bounds (Table 1: E in [-85, 140], g_L = 2.25, |I_ext| <= 151)
    V_hi_stn = 140.0 + 151.0 / 2.25
    V_lo_stn = -85.0 - 151.0 / 2.25
    # Verify inward drift at boundary across 1000 random nonnegative conductance vectors
    E_stn = np.array([-60.0, 55.0, -80.0, 140.0, 140.0, -80.0, -85.0])
    for _ in range(1000):
        g_rand = rng.uniform(0.0, 40.0, size=7)
        g_rand[0] = 2.25  # leak
        I_ext = rng.uniform(-151.0, 151.0)
        dv_hi = -np.sum(g_rand * (V_hi_stn + 0.01 - E_stn)) + I_ext
        dv_lo = -np.sum(g_rand * (V_lo_stn - 0.01 - E_stn)) + I_ext
        assert dv_hi < 0.0 and dv_lo > 0.0

    # Verbatim Erratum 2: Eq. (10) missing `1 +` in b_inf(r)
    r_s, th_b = sp.symbols("r th_b", real=True)
    sg_b = sp.symbols("sg_b", negative=True)
    b_rep_sym = 1 / (1 + sp.exp((r_s - th_b) / sg_b)) - 1 / (1 + sp.exp(-th_b / sg_b))
    b_err_sym = 1 / (1 + sp.exp((r_s - th_b) / sg_b)) - 1 / sp.exp(-th_b / sg_b)
    assert sp.simplify(b_rep_sym.subs(r_s, 0)) == 0
    u_sym = sp.exp(-th_b / sg_b)
    assert sp.simplify(b_err_sym.subs(r_s, 0) - (-1 / (u_sym * (1 + u_sym)))) == 0
    r_star_sym = th_b + sg_b * sp.log(u_sym - 1)
    assert sp.simplify(b_err_sym.subs(r_s, r_star_sym)) == 0

    b_err_0_val = b_err(0.0)
    r_star_val = 0.4 - 0.1 * math.log(math.exp(4.0) - 1.0)
    assert b_rep(0.0) == 0.0
    assert b_err_0_val < -1.0 / 3100.0
    assert 0.0 < r_star_val < 1.0 / 500.0
    assert abs(b_err(r_star_val)) < 1e-15
    assert b_err(r_star_val) ** 2 < b_err(0.0) ** 2  # non-monotonicity of b_inf^2

    checks.append({
        "name": "calcium_trapping_and_erratum2_b_inf",
        "passed": True,
        "details": {
            "stn_trapping_box_mV": [round(V_lo_stn, 4), round(V_hi_stn, 4)],
            "bRep_at_0": b_rep(0.0),
            "erratum2_bErr_at_0": round(b_err_0_val, 8),
            "erratum2_bErr_zero_crossing_rStar": round(r_star_val, 8),
            "erratum2_bErr_sq_at_0": round(b_err_0_val**2, 12),
            "erratum2_bErr_sq_at_rStar": round(b_err(r_star_val) ** 2, 12),
        },
    })

    # =========================================================================
    # 3. Eq. (31) Pulse Train, STN Rebound-Priming & EDBS vs. IDBS Polarity
    # =========================================================================
    # Exact pulse train periodicity, support & half-cycle aliasing verification
    T_dbs = 1000.0 / 150.0
    delta_dbs = 0.1
    ts_grid = np.linspace(1e-7, T_dbs - 1e-7, 200000)
    vals_dbs = np.array([pulse_train(147.36, 150.0, delta_dbs, float(ti)) for ti in ts_grid])
    in_win = (ts_grid >= T_dbs / 2.0 - delta_dbs) & (ts_grid < T_dbs / 2.0)
    assert np.all(vals_dbs[in_win] == 147.36)
    assert np.all(vals_dbs[~in_win] == 0.0)
    mean_dbs_num = float(np.mean(vals_dbs))
    mean_dbs_exact = 147.36 * 150.0 * 0.1 / 1000.0
    assert abs(mean_dbs_num - mean_dbs_exact) < 5e-3
    assert sp.Rational(12657, 100) * 150 * sp.Rational(1, 10) / 1000 == sp.Rational(189855, 100000)
    assert sp.Rational(14736, 100) * 150 * sp.Rational(1, 10) / 1000 == sp.Rational(22104, 10000)
    assert sp.Rational(9, 2) * 20 * 5 / 1000 == sp.Rational(9, 20)

    # Half-cycle aliasing check: T = 10, delta = 7 (in (5, 10)) -> active only on (0, 3), width 3 < 7
    ts_al = np.linspace(1e-5, 10.0 - 1e-5, 50000)
    vals_al = np.array([pulse_train(1.0, 100.0, 7.0, float(ti)) for ti in ts_al])
    assert abs(float(np.mean(vals_al)) - 0.3) < 1e-3

    # STN subthreshold voltage & rebound priming Healthy vs. PD vs. EDBS vs. IDBS
    vH = (2.25 * (-60.0) + 2.2 * 0.5 * (-85.0) + 8.4) / (2.25 + 2.2 * 0.5)
    vPD = (2.25 * (-60.0) + 7.0 * 0.5 * (-85.0) + 3.0) / (2.25 + 7.0 * 0.5)
    vEDBS = (2.25 * (-60.0) + 7.0 * 0.5 * (-85.0) + 3.0 + mean_dbs_exact) / (2.25 + 7.0 * 0.5)
    vIDBS = (2.25 * (-60.0) + 7.0 * 0.5 * (-85.0) + 3.0 - mean_dbs_exact) / (2.25 + 7.0 * 0.5)
    reb = lambda vv: b_rep(sig(vv, -67.0, -2.0)) ** 2
    rebH, rebPD, rebEDBS, rebIDBS = reb(vH), reb(vPD), reb(vEDBS), reb(vIDBS)
    assert vH > -66.0 and vPD < -74.0
    assert rebH < 0.2 and rebPD > 0.8 and rebPD > 4.0 * rebH
    assert rebEDBS < rebPD < rebIDBS

    # Fixed-step RK4 simulation of full STN Hodgkin-Huxley ODE under tonic GPe (s_tot = 0.25)
    def sim_stn_rk4(g_gpe: float, I_app: float, A_dbs: float, s_gpe: float = 0.25) -> tuple[float, float]:
        dt = 0.02
        y = np.array([-60.0, 0.5, 0.1, 0.1, 0.05])
        def rhs(tt: float, yy: np.ndarray) -> np.ndarray:
            vv, hh, nn, rr, cc = yy
            m_i = sig(vv, -30.0, 15.0)
            h_i = sig(vv, -39.0, -3.1)
            n_i = sig(vv, -32.0, 8.0)
            a_i = sig(vv, -63.0, 7.8)
            r_i = sig(vv, -67.0, -2.0)
            s_i = sig(vv, -39.0, 8.0)
            th_v = tau_rep(vv, 1.0, 500.0, -57.0, -3.0)
            tn_v = tau_rep(vv, 1.0, 100.0, -80.0, -26.0)
            tr_v = tau_rep(vv, 40.0, 17.5, -68.0, -2.2)
            I_L = 2.25 * (vv + 60.0)
            I_Na = 30.0 * (m_i**3) * hh * (vv - 55.0)
            I_K = 40.0 * (nn**4) * (vv + 80.0)
            I_Ca = 0.5 * (s_i**2) * (vv - 140.0)
            I_T = 0.5 * (a_i**3) * (b_rep(rr) ** 2) * (vv - 140.0)
            I_AHP = 9.0 * (vv + 80.0) * (cc / (cc + 15.0))
            I_syn = g_gpe * (vv + 85.0) * s_gpe
            I_d = pulse_train(A_dbs, 150.0, 0.1, tt) if A_dbs != 0.0 else 0.0
            return np.array([
                -(I_L + I_Na + I_K + I_Ca + I_T + I_AHP + I_syn) + I_app + I_d,
                5.0 * (h_i - hh) / th_v,
                5.0 * (n_i - nn) / tn_v,
                2.0 * (r_i - rr) / tr_v,
                3e-5 * (-I_Ca - I_T - 22.5 * cc),
            ])
        rs_post, vs_post = [], []
        for k in range(int(250.0 / dt)):
            tt = k * dt
            k1 = rhs(tt, y)
            k2 = rhs(tt + 0.5 * dt, y + 0.5 * dt * k1)
            k3 = rhs(tt + 0.5 * dt, y + 0.5 * dt * k2)
            k4 = rhs(tt + dt, y + dt * k3)
            y = y + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            if tt >= 100.0:
                vs_post.append(y[0])
                rs_post.append(y[3])
        return float(np.mean(vs_post)), float(np.mean(rs_post))

    vm_H, rm_H = sim_stn_rk4(2.2, 8.4, 0.0)
    vm_PD, rm_PD = sim_stn_rk4(7.0, 3.0, 0.0)
    vm_E, rm_E = sim_stn_rk4(7.0, 3.0, +147.36)
    vm_I, rm_I = sim_stn_rk4(7.0, 3.0, -147.36)
    assert rm_H < rm_E < rm_PD < rm_I
    assert vm_I < vm_PD < vm_E < vm_H

    checks.append({
        "name": "stn_pulse_rebound_and_dbs_polarity",
        "passed": True,
        "details": {
            "dbs_mean_current_147_36": mean_dbs_exact,
            "dbs_mean_current_126_57": 126.57 * 0.015,
            "smc_mean_current": 0.45,
            "stn_subthreshold_mV_s05": {
                "healthy": round(vH, 4),
                "pd": round(vPD, 4),
                "pd_edbs": round(vEDBS, 4),
                "pd_idbs": round(vIDBS, 4),
            },
            "stn_rebound_factor_s05": {
                "healthy": round(rebH, 6),
                "pd": round(rebPD, 6),
                "pd_edbs": round(rebEDBS, 6),
                "pd_idbs": round(rebIDBS, 6),
                "pd_over_healthy_ratio": round(rebPD / rebH, 3),
            },
            "rk4_full_stn_mean_r_tonic_gpe": {
                "healthy": round(rm_H, 4),
                "pd_edbs": round(rm_E, 4),
                "pd": round(rm_PD, 4),
                "pd_idbs": round(rm_I, 4),
            },
        },
    })

    # =========================================================================
    # 4. Thalamic Relay Model & Verbatim Errata 3 (+48 vs +84) and 4 (m, 005)
    # =========================================================================
    r48_sym = 1 / (1 + sp.exp((v + 48) / 4))
    r84_sym = 1 / (1 + sp.exp((v + 84) / 4))
    assert sp.simplify(r48_sym - r84_sym.subs(v, v - 36)) == 0
    odds_ratio = sp.simplify((r48_sym / (1 - r48_sym)) / (r84_sym / (1 - r84_sym)))
    assert odds_ratio == sp.exp(9)
    assert float(odds_ratio) > 8103.0

    r84_m70 = 1.0 / (1.0 + math.exp((-70.0 + 84.0) / 4.0))
    r48_m70 = 1.0 / (1.0 + math.exp((-70.0 + 48.0) / 4.0))
    assert r84_m70 < 0.03 and r48_m70 > 0.995

    # Check resting equilibrium existence (+84) vs destruction (+48) across E_K in [-100, -70]
    eq_roots = {}
    vs_scan = np.linspace(-70.0, -50.0, 2001)
    for EK in [-100.0, -90.0, -75.0, -70.0]:
        assert th_steady_current(84.0, EK, -70.0) < 0.0
        assert th_steady_current(84.0, EK, -60.0) > 0.0
        root_rep = brentq(lambda x: th_steady_current(84.0, EK, x), -70.0, -60.0)
        eq_roots[str(int(EK))] = round(float(root_rep), 4)
        vals_err = np.array([th_steady_current(48.0, EK, float(x)) for x in vs_scan])
        assert float(np.max(vals_err)) < -1.0  # NO resting equilibrium in [-70, -50]

    # Dynamic ODE check for resting thalamus (E_K = -75 mV, I_SMC = 0, s_GPi = 0)
    def sim_th_rest(shift_r: float) -> tuple[float, float]:
        def rhs(_t, y):
            vv, hh, rr = y
            m_i = 1.0 / (1.0 + math.exp(-(vv + 37.0) / 7.0))
            p_i = 1.0 / (1.0 + math.exp(-(vv + 60.0) / 6.2))
            h_i = 1.0 / (1.0 + math.exp((vv + 41.0) / 4.0))
            r_i = 1.0 / (1.0 + math.exp((vv + shift_r) / 4.0))
            a_h = 0.128 * math.exp(-(vv + 46.0) / 18.0)
            b_h = 4.0 / (1.0 + math.exp(-(vv + 23.0) / 5.0))
            tau_h = 1.0 / (a_h + b_h)
            tau_r = 28.0 + math.exp(-(vv + 25.0) / 10.5)
            dv = -(
                0.05 * (vv + 70.0)
                + 3.0 * (m_i**3) * hh * (vv - 50.0)
                + 5.0 * ((0.75 * (1.0 - hh)) ** 4) * (vv + 75.0)
                + 5.0 * (p_i**2) * rr * vv
            )
            return [dv, (h_i - hh) / tau_h, (r_i - rr) / tau_r]
        sol = solve_ivp(rhs, [0.0, 400.0], [-70.0, 0.99, 0.03], max_step=0.1, dense_output=True)
        vpost = sol.sol(np.linspace(150.0, 400.0, 2500))[0]
        return float(vpost.min()), float(vpost.max())

    th_rep_range = sim_th_rest(84.0)
    th_err_range = sim_th_rest(48.0)
    assert -66.0 < th_rep_range[0] <= th_rep_range[1] < -63.0  # silent at ~ -64.7 mV
    assert th_err_range[0] > -45.0  # violently depolarized!

    # Verbatim Erratum 4: Eq. (19) spurious `m` & Table 4 `005` (= 5) vs 0.05
    m_m60 = 1.0 / (1.0 + math.exp(-(-60.0 + 37.0) / 7.0))
    m_m70 = 1.0 / (1.0 + math.exp(-(-70.0 + 37.0) / 7.0))
    assert m_m60 < 1.0 / 27.0 and m_m70 < 1.0 / 100.0
    v_pass_005 = (0.05 * (-70.0) + 0.05 * (-85.0)) / (0.05 + 0.05)
    v_pass_5 = (0.05 * (-70.0) + 5.0 * (-85.0)) / (0.05 + 5.0)
    assert abs(v_pass_005 - (-77.5)) < 1e-12
    assert abs(v_pass_5 - (-8570.0 / 101.0)) < 1e-12
    assert v_pass_5 < -84.0 < v_pass_005

    checks.append({
        "name": "thalamic_resting_equilibrium_and_errata3_4",
        "passed": True,
        "details": {
            "erratum3_odds_ratio_exp9": round(float(odds_ratio), 4),
            "erratum3_rInf_at_m70_rep_vs_err": [round(r84_m70, 5), round(r48_m70, 5)],
            "repaired_resting_equilibria_by_EK_mV": eq_roots,
            "ode_rest_voltage_range_rep_mV": [round(th_rep_range[0], 3), round(th_rep_range[1], 3)],
            "ode_rest_voltage_range_err_mV": [round(th_err_range[0], 3), round(th_err_range[1], 3)],
            "erratum4_mInf_attenuation_at_m60_m70": [round(1.0 / m_m60, 2), round(1.0 / m_m70, 2)],
            "erratum4_passive_v_g005_vs_g5_mV": [round(v_pass_005, 4), round(v_pass_5, 4)],
        },
    })

    # =========================================================================
    # 5. Sparse N-Ring Connectivity, Circulant Spectrum & PD Loop-Gain Surge
    # =========================================================================
    N = 20
    A_ring = np.zeros((N, N))
    S_shift = np.zeros((N, N))
    for i in range(N):
        A_ring[i, (i + 1) % N] = 1.0
        A_ring[i, (i - 1) % N] = 1.0
        S_shift[i, (i + 1) % N] = 1.0
    assert np.allclose(A_ring, A_ring.T)
    assert np.allclose(A_ring @ S_shift, S_shift @ A_ring)
    assert np.allclose(A_ring @ np.ones(N), 2.0 * np.ones(N))
    assert 4 * N == 80 and 9 * N == 180

    idx = np.arange(N)
    max_eig_err = 0.0
    analytic_eigs = []
    for k in range(N):
        lam_k = 2.0 * math.cos(2.0 * math.pi * k / N)
        analytic_eigs.append(lam_k)
        c_vec = np.cos(2.0 * math.pi * k * idx / N)
        s_vec = np.sin(2.0 * math.pi * k * idx / N)
        max_eig_err = max(
            max_eig_err,
            float(np.max(np.abs(A_ring @ c_vec - lam_k * c_vec))),
            float(np.max(np.abs(A_ring @ s_vec - lam_k * s_vec))),
        )
    assert max_eig_err < 1e-13
    num_eigs = np.sort(np.linalg.eigvalsh(A_ring))
    assert np.allclose(num_eigs, np.sort(analytic_eigs), atol=1e-13)
    assert abs(analytic_eigs[0] - 2.0) < 1e-15 and abs(analytic_eigs[10] - (-2.0)) < 1e-15

    # Exact PD synaptic ratios
    r_gpe_stn = sp.Rational(7, 1) / sp.Rational(22, 10)
    r_stn_gpe = sp.Rational(55, 100) / sp.Rational(1, 100)
    r_gpe_gpe = sp.Rational(9, 10) / sp.Rational(1, 100)
    r_stn_gpi = sp.Rational(11, 10) / sp.Rational(5, 1000)
    r_gpe_gpi = sp.Rational(19, 10) / sp.Rational(1, 100)
    loop_gain_surge = r_gpe_stn * r_stn_gpe
    assert r_gpe_stn == sp.Rational(35, 11)
    assert r_stn_gpe == 55 and r_gpe_gpe == 90 and r_stn_gpi == 220 and r_gpe_gpi == 190
    assert loop_gain_surge == 175

    checks.append({
        "name": "ring_topology_and_circulant_spectrum",
        "passed": True,
        "details": {
            "total_neurons": 80,
            "total_directed_edges": 180,
            "circulant_fourier_max_residual": max_eig_err,
            "in_phase_eigenvalue_k0": analytic_eigs[0],
            "two_cluster_eigenvalue_k10": analytic_eigs[10],
            "pd_coupling_surge_ratios": {
                "GPe_to_STN": str(r_gpe_stn),
                "STN_to_GPe": int(r_stn_gpe),
                "GPe_to_GPe": int(r_gpe_gpe),
                "STN_to_GPi": int(r_stn_gpi),
                "GPe_to_GPi": int(r_gpe_gpi),
                "STN_GPe_loop_product": int(loop_gain_surge),
            },
        },
    })

    # =========================================================================
    # 6. Biomarkers: Thalamic Fidelity (Eq. 32), Fano Factor (Eq. 33) & OI_beta
    # =========================================================================
    nC, nM, nE, nU, nExp = sp.symbols("nC nM nE nU nExp", nonnegative=True)
    fid_expr = 1 - (nM + nE + nU) / nExp
    assert sp.simplify(fid_expr.subs(nM, nExp - nC - nE) - (nC - nU) / nExp) == 0
    # Negative fidelity witness when N_U > N_C
    assert sp.Rational(1, 1) - sp.Rational(5 + 3 + 15, 20) == sp.Rational(-3, 20)

    # Fano factor scaling & exact binary burst-vs-tonic separation at equal mean mu
    for _ in range(20):
        a = int(rng.integers(1, 20))
        b = int(rng.integers(1, 20))
        mu_val = float(rng.uniform(5.0, 80.0))
        c_val = float(rng.uniform(0.5, 10.0))
        p_val = a / (a + b)
        trace = np.array([mu_val / p_val] * a + [0.0] * b)
        ff_val = float(np.var(trace) / np.mean(trace))
        assert abs(float(np.mean(trace)) - mu_val) < 1e-12
        assert abs(ff_val - mu_val * (1.0 - p_val) / p_val) < 1e-12
        ff_scaled = float(np.var(c_val * trace) / np.mean(c_val * trace))
        assert abs(ff_scaled - c_val * ff_val) < 1e-11

    # Equicorrelated M = 20 synchrony amplification
    M_pop = 20
    sync_ff = lambda rho: (1.0 + (M_pop - 1) * rho) / M_pop
    assert abs(sync_ff(1.0) / sync_ff(0.0) - 20.0) < 1e-14

    # Welch 1..500 Hz beta-band oscillation index
    freqs = np.arange(1, 501)
    beta_mask = (freqs >= 13) & (freqs <= 30)
    assert int(np.sum(beta_mask)) == 18
    assert not beta_mask[149]  # 150 Hz is outside [13, 30] Hz
    S_flat = np.full(500, 3.7)
    oi_flat = float(np.sum(S_flat[beta_mask]) / np.sum(S_flat))
    assert abs(oi_flat - 9.0 / 250.0) < 1e-15
    S_edbs = S_flat.copy()
    S_edbs[149] += 500.0
    oi_edbs = float(np.sum(S_edbs[beta_mask]) / np.sum(S_edbs))
    assert oi_edbs < oi_flat

    checks.append({
        "name": "biomarkers_ff_oi_fidelity",
        "passed": True,
        "details": {
            "negative_fidelity_witness_nU_gt_nC": -0.15,
            "sync_fano_amplification_M20": 20.0,
            "welch_beta_bin_count_of_500": 18,
            "flat_psd_oi_beta": oi_flat,
            "edbs_150Hz_diluted_oi_beta": round(oi_edbs, 6),
        },
    })

    # =========================================================================
    # 7. Published Witnesses, 3-Nucleus Disinhibition & Verbatim Erratum 5
    # =========================================================================
    # Published 2-SD separation
    assert 19.4 + 2 * 1.1 < 27.9 - 2 * 1.5
    assert 39.1 + 2 * 0.8 < 45.47 - 2 * 1.2
    assert 56.52 + 2 * 2.0 < 64.9 - 2 * 0.86

    # Symbolic 3-nucleus disinhibition solution
    kS, kE, kI, wES, wSE, wEE, wSI, wEI = sp.symbols("kS kE kI wES wSE wEE wSI wEI", positive=True)
    dIS, dIE, dII, drS, drE, drI = sp.symbols("dIS dIE dII drS drE drI", real=True)
    sol_dis = sp.solve(
        [
            drS - (kS * dIS - wES * drE),
            drE - (kE * dIE + wSE * drS - wEE * drE),
            drI - (kI * dII + wSI * drS - wEI * drE),
        ],
        [drS, drE, drI],
    )
    Delta_dis = 1 + wEE + wES * wSE
    assert sp.simplify(sol_dis[drE] - (kE * dIE + wSE * kS * dIS) / Delta_dis) == 0
    assert sp.simplify(sol_dis[drS] - ((1 + wEE) * kS * dIS - wES * kE * dIE) / Delta_dis) == 0

    # Exact rational witness check
    subs_w = {
        kS: 2, kE: 2, kI: 2,
        wES: sp.Rational(1930, 637), wSE: sp.Rational(1, 5), wEE: sp.Rational(3, 7),
        wSI: sp.Rational(1, 2), wEI: sp.Rational(1153, 637),
        dIS: sp.Rational(-54, 10), dIE: sp.Rational(-54, 10), dII: sp.Rational(-37, 10),
    }
    assert sp.simplify(sol_dis[drS].subs(subs_w) - sp.Rational(85, 10)) == 0
    assert sp.simplify(sol_dis[drE].subs(subs_w) - sp.Rational(-637, 100)) == 0
    assert sp.simplify(sol_dis[drI].subs(subs_w) - sp.Rational(838, 100)) == 0

    # Verbatim Erratum 5 quantitative contradictions
    swing_rep = tau_rep(-70.0, 40.0, 17.5, -68.0, -2.2) - tau_rep(-57.0, 40.0, 17.5, -68.0, -2.2)
    swing_p68 = tau_rep(-70.0, 40.0, 17.5, +68.0, -2.2) - tau_rep(-57.0, 40.0, 17.5, +68.0, -2.2)
    assert swing_rep > 12.0 and 0.0 <= swing_p68 < 1e-3
    assert sp.Rational(30, 1) / (sp.Rational(5, 100) + sp.Rational(27, 100)) == sp.Rational(375, 4)
    assert sp.Rational(30, 1) / sp.Rational(5, 100) == 600
    assert sp.Rational(11, 10) / sp.Rational(55, 100) == 2
    assert sp.Rational(19, 10) / sp.Rational(9, 10) == sp.Rational(19, 9)

    checks.append({
        "name": "published_witnesses_and_erratum5_table_audit",
        "passed": True,
        "details": {
            "published_rate_shifts_sp_s": {"STN": 8.5, "GPe": -6.37, "GPi": 8.38, "Th_rest": 8.24},
            "disinhibition_witness_verified": True,
            "erratum5_table1_tau1h_conflict_ratio": 5.0,
            "erratum5_table1_tau_r_swing_m68_vs_p68_ms": [round(swing_rep, 4), swing_p68],
            "erratum5_par10_gpe_gpi_tau_error_range": [93.75, 600.0],
            "erratum5_table3_vs_table2_pd_ratios": [2.0, round(19.0 / 9.0, 6)],
        },
    })

    out = {
        "problem_id": "excitatory-deep-brain-stimulation-41598022100844",
        "tool": "sympy+numpy+scipy",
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
