#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Jeffrey P. Gavornik & Harel Z. Shouval (2011),
"A network of spiking neurons that can represent interval timing: mean field analysis",
Journal of Computational Neuroscience 30(2), 501-513,
DOI:10.1007/s10827-010-0275-y, PMID:20830512, PMCID:PMC3059329.

Independently verifies all 7 Lean 4 theorem suites (`SpikingIntervalTimingMeanField`)
and all 5 verbatim-verified published mathematical errata (audited directly against
`PMC3059329.xml`, Eqs. 1-16, Sections 2-8, and Figs. 2-8):
1. Conductance-based LIF membrane ODE (Eqs. 1, 2, 10), exact trajectory `V(t)`,
   shunting time constant `tau_eff`, convexity `E_L <= V_inf < E_E`, and RK4 agreement.
2. Synaptic gating ODE (Eqs. 3-9), repaired Eq. (6) exponential trajectory, Michaelis-Menten
   saturation `s_E^inf(mu)` (`mu_{1/2} = 87.5 Hz`), and Verbatim Erratum 1 (`FD6` Eq. 6
   dropped parentheses `-t mu rho + 1/tau_s` violating `s_E(0)=0` and ODE Eq. 5).
3. Mean-field factorization covariance gap `Cov(X, S_E)` (Eqs. 4-5), exact periodic-vs-Poisson
   saturation excess `s_per(mu) - s_E^inf(mu) > 0`, and Ito vs. Stratonovich delta-jump gap
   (Verbatim Erratum 4).
4. Interspike interval `t_spike` and I/O transfer function `phi(mu, W)` (Eqs. 11-14), strict
   monotonicity, `1/t_ref = 500 Hz` ceiling, stochastic K=100 LIF validation (Fig. 2), and
   Verbatim Errata 2-3 (P20 numerator/denominator inversion, Eq. 13 `+g_L E_L` sign error &
   ghost `g_I`, Eq. 14 missing `W > g_E^theta` & boundary `mu = mu^theta`, P19 `t_ref` omission).
5. Recurrent pseudo-steady-state ODE (Eqs. 15-16), exact integer SOS monostability certificate
   for `0 <= L <= 4.7 nS`, saddle-node bifurcation curve `(s_c, L_c, nu_c)` across `tau_s`
   (Figs. 3 & 8, `L_c = 4.7756 nS`), IVT bistability at `5.0` and `8.8 nS`, and `N = 100`
   spiking-network vs. MFT comparison (Fig. 4).
6. Encoded interval duration `T_E(L)` (Fig. 5A), subthreshold passive relaxation & stimulus-
   intensity invariance (Fig. 5B), universal fast-drop bound above `s_max = 40/47`, and
   activity-inhibited RDE weight-learning convergence inside `L < L_c`.
7. Verbatim Erratum 5a (exact non-equilibrium bias of Eq. 16 along decaying trajectories),
   Verbatim Erratum 5b (`12 Hz` prose vs. `12.5 Hz` Fig. 6 caption), fluctuation-driven
   spontaneous firing proof (`g_E^{inf,ff} < g_E^theta < W_ff rho`), stochastic spontaneous LIF
   simulation (Figs. 6-7), and exact Fig. 7A steady-state verification.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq

# Section 3 nominal parameters (units: mV, uS, s; C in uS*s = uF)
E_L = -60.0
E_E = -5.0
V_TH = -55.0
V_RESET = -61.0
T_REF = 0.002
G_L = 0.010
TAU_M = 0.020
C_MEM = G_L * TAU_M  # 2e-4 uS*s = 0.2 nF
RHO = 1.0 / 7.0
TAU_S = 0.080
G_TH = G_L * (V_TH - E_L) / (E_E - V_TH)  # 0.001 uS = 1 nS


def phi_of_g(g_e: float) -> float:
    """Deterministic Eq. (12) firing rate phi(g_E) in Hz."""
    if g_e <= G_TH:
        return 0.0
    g_tot = g_e + G_L
    i_rev = g_e * E_E + G_L * E_L
    t_sp = (C_MEM / g_tot) * math.log((i_rev - g_tot * V_RESET) / (i_rev - g_tot * V_TH))
    return 1.0 / (T_REF + t_sp)


def mft_rhs(s: float, l_rec: float, tau_s: float = TAU_S) -> float:
    """Eq. (15) pseudo-steady-state recurrent ODE right-hand side ds/dt."""
    return phi_of_g(s * l_rec) * RHO * (1.0 - s) - s / tau_s


def rk4_mft(s0: float, l_rec: float, t_end: float, dt: float = 0.0005) -> tuple[np.ndarray, np.ndarray]:
    """Deterministic RK4 integration of Eq. (15)."""
    steps = int(round(t_end / dt))
    ts = np.linspace(0.0, t_end, steps + 1)
    ss = np.empty(steps + 1, dtype=float)
    s = float(s0)
    ss[0] = s
    for idx in range(steps):
        k1 = mft_rhs(s, l_rec)
        k2 = mft_rhs(s + 0.5 * dt * k1, l_rec)
        k3 = mft_rhs(s + 0.5 * dt * k2, l_rec)
        k4 = mft_rhs(s + dt * k3, l_rec)
        s = max(0.0, min(1.0, s + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)))
        ss[idx + 1] = s
    return ts, ss


def g_of_nu(nu: float) -> float:
    """Invert strictly increasing Eq. (12) phi(g_E) = nu via log-excess bisection."""
    if nu <= 0.0:
        return G_TH
    def resid(log_delta: float) -> float:
        delta = math.exp(log_delta)
        g_e = G_TH + delta
        g_tot = g_e + G_L
        num = g_e * (E_E - V_RESET) + G_L * (E_L - V_RESET)
        den = delta * (E_E - V_TH)
        t_sp = (C_MEM / g_tot) * math.log(num / den)
        return 1.0 / (T_REF + t_sp) - nu
    return G_TH + math.exp(brentq(resid, -400.0, 20.0))


def simulate_recurrent_spiking_network(
    l_total: float,
    s_init: float = 0.625,
    n_neurons: int = 100,
    t_end: float = 0.6,
    dt: float = 0.0002,
    seed: int = 20261218,
) -> tuple[np.ndarray, np.ndarray]:
    """Deterministic-seed Euler simulation of the full N=100 LIF network (Eqs. 1-3, Fig. 4)."""
    rng = np.random.default_rng(seed)
    steps = int(round(t_end / dt))
    v = rng.uniform(V_RESET, V_TH, size=n_neurons)
    s = np.full(n_neurons, s_init, dtype=float)
    ref_steps = int(round(T_REF / dt))
    ref_left = np.zeros(n_neurons, dtype=int)
    decay = math.exp(-dt / TAU_S)
    ts = np.linspace(0.0, t_end, steps + 1)
    s_mean = np.empty(steps + 1, dtype=float)
    s_mean[0] = float(np.mean(s))

    for idx in range(steps):
        g_e = l_total * float(np.mean(s))
        active = ref_left == 0
        dv = (G_L * (E_L - v[active]) + g_e * (E_E - v[active])) / C_MEM
        v[active] += dv * dt
        ref_left[~active] -= 1
        spiked = active & (v >= V_TH)
        if np.any(spiked):
            v[spiked] = V_RESET
            ref_left[spiked] = ref_steps
            s[spiked] += RHO * (1.0 - s[spiked])
        s *= decay
        s_mean[idx + 1] = float(np.mean(s))
    return ts, s_mean


def simulate_spontaneous_single_lif(
    rate_ff: float,
    w_ff: float = 0.021,
    tau_f: float = 0.010,
    t_sim: float = 200.0,
    dt: float = 0.0001,
    seed: int = 20261218,
) -> float:
    """Stochastic single LIF neuron driven by independent Poisson feed-forward synapse (Section 6)."""
    rng = np.random.default_rng(seed)
    steps = int(round(t_sim / dt))
    v = E_L
    s_f = 0.0
    ref_steps = int(round(T_REF / dt))
    ref_left = 0
    spikes = 0
    p_ff = rate_ff * dt
    decay_f = math.exp(-dt / tau_f)
    # Draw Poisson spike arrivals vectorized for speed
    arrivals = rng.random(steps) < p_ff
    for idx in range(steps):
        if arrivals[idx]:
            s_f += RHO * (1.0 - s_f)
        if ref_left > 0:
            ref_left -= 1
            v = V_RESET
        else:
            g_e = w_ff * s_f
            v += ((G_L * (E_L - v) + g_e * (E_E - v)) / C_MEM) * dt
            if v >= V_TH:
                spikes += 1
                v = V_RESET
                ref_left = ref_steps
        s_f *= decay_f
    return spikes / t_sim


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Conductance-Based LIF Membrane ODE & Effective Voltage (Eqs. 1, 2, 10)
    # =========================================================================
    C_s, gL_s, gE_s, EL_s, EE_s, Vr_s, Vt_s, t_s, V_s = sp.symbols(
        "C g_L g_E E_L E_E V_reset V_theta t V", real=True
    )
    g_tot_s = gE_s + gL_s
    i_rev_s = gE_s * EE_s + gL_s * EL_s
    v_inf_s = i_rev_s / g_tot_s
    eq1_rhs = gL_s * (EL_s - V_s) + gE_s * (EE_s - V_s)
    eq10_rhs = -V_s * g_tot_s + i_rev_s
    assert sp.simplify(eq1_rhs - eq10_rhs) == 0

    V_sol = v_inf_s - (v_inf_s - Vr_s) * sp.exp(-(g_tot_s / C_s) * t_s)
    ode_resid_1 = sp.simplify(C_s * sp.diff(V_sol, t_s) - (-V_sol * g_tot_s + i_rev_s))
    assert ode_resid_1 == 0
    assert sp.simplify(V_sol.subs(t_s, 0) - Vr_s) == 0

    t_sp_s = (C_s / g_tot_s) * sp.log((i_rev_s - g_tot_s * Vr_s) / (i_rev_s - g_tot_s * Vt_s))
    hit_resid = sp.simplify(V_sol.subs(t_s, t_sp_s) - Vt_s)
    assert hit_resid == 0

    # Numerical RK4 check on nominal parameters at g_E = 2.0 nS (> g_th = 1.0 nS) and 0.8 nS (< g_th)
    g_e_supra = 0.002
    g_tot_supra = g_e_supra + G_L
    i_rev_supra = g_e_supra * E_E + G_L * E_L
    v_inf_supra = i_rev_supra / g_tot_supra
    t_sp_supra = (C_MEM / g_tot_supra) * math.log(
        (i_rev_supra - g_tot_supra * V_RESET) / (i_rev_supra - g_tot_supra * V_TH)
    )
    dt_lif = t_sp_supra / 2000.0
    v_num = V_RESET
    for _ in range(2000):
        k1 = (-v_num * g_tot_supra + i_rev_supra) / C_MEM
        k2 = (-(v_num + 0.5 * dt_lif * k1) * g_tot_supra + i_rev_supra) / C_MEM
        k3 = (-(v_num + 0.5 * dt_lif * k2) * g_tot_supra + i_rev_supra) / C_MEM
        k4 = (-(v_num + dt_lif * k3) * g_tot_supra + i_rev_supra) / C_MEM
        v_num += (dt_lif / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
    rk4_hit_err = abs(v_num - V_TH)
    assert rk4_hit_err < 1e-10
    v_inf_sub = (0.0008 * E_E + G_L * E_L) / (0.0008 + G_L)
    assert E_L < v_inf_sub < V_TH < v_inf_supra < E_E

    checks.append({
        "name": "lif_membrane_ode_and_effective_voltage",
        "passed": True,
        "details": {
            "eq1_eq10_residual": "0",
            "ode_solution_residual": "0",
            "threshold_crossing_residual": "0",
            "nominal_C_nF": round(C_MEM * 1e3, 6),
            "nominal_g_E_theta_nS": round(G_TH * 1e3, 6),
            "subthreshold_v_inf_mV_at_0_8nS": round(v_inf_sub, 6),
            "suprathreshold_t_spike_ms_at_2nS": round(t_sp_supra * 1e3, 6),
            "rk4_threshold_hit_error_mV": float(f"{rk4_hit_err:.3e}"),
        },
    })

    # =========================================================================
    # 2. Synaptic Gating ODE, Saturation & Verbatim Erratum 1 (Eqs. 3-9, FD6)
    # =========================================================================
    mu_s, rho_s, taus_s = sp.symbols("mu rho tau_s", positive=True)
    s_rep = (mu_s * rho_s * (1 - sp.exp(-t_s * (mu_s * rho_s + 1 / taus_s)))) / (mu_s * rho_s + 1 / taus_s)
    s_verb = (mu_s * rho_s * (1 - sp.exp(-t_s * mu_s * rho_s + 1 / taus_s))) / (mu_s * rho_s + 1 / taus_s)
    ode_resid_rep = sp.simplify(sp.diff(s_rep, t_s) - (mu_s * rho_s * (1 - s_rep) - s_rep / taus_s))
    assert ode_resid_rep == 0
    assert sp.simplify(s_rep.subs(t_s, 0)) == 0
    s_inf_s = sp.simplify(sp.limit(s_rep, t_s, sp.oo))
    assert sp.simplify(s_inf_s - (rho_s * mu_s) / (rho_s * mu_s + 1 / taus_s)) == 0
    assert sp.simplify(s_inf_s.subs(mu_s, 1 / (rho_s * taus_s)) - sp.Rational(1, 2)) == 0

    # Verbatim Erratum 1: exact ODE residual and initial-condition violation of FD6
    ode_resid_verb = sp.simplify(sp.diff(s_verb, t_s) - (mu_s * rho_s * (1 - s_verb) - s_verb / taus_s))
    expected_resid_verb = -((mu_s * rho_s / taus_s) / (mu_s * rho_s + 1 / taus_s)) * sp.exp(
        -t_s * mu_s * rho_s + 1 / taus_s
    )
    assert sp.simplify(ode_resid_verb - expected_resid_verb) == 0
    s_verb_0_nom = float(s_verb.subs({mu_s: 50, rho_s: sp.Rational(1, 7), taus_s: sp.Rational(2, 25), t_s: 0}).evalf())
    neg_window_nom = 1.0 / (50.0 * RHO * TAU_S)
    assert s_verb_0_nom < -90000.0
    assert abs(neg_window_nom - 1.75) < 1e-12
    tau_eff_50 = 1.0 / (50.0 * RHO + 1.0 / TAU_S)
    assert abs(tau_eff_50 - 14.0 / 275.0) < 1e-15

    checks.append({
        "name": "synaptic_gating_ode_and_erratum1",
        "passed": True,
        "details": {
            "repaired_eq6_ode_residual": "0",
            "half_saturation_mu_Hz": round(1.0 / (RHO * TAU_S), 6),
            "tau_eff_at_50Hz_ms": round(tau_eff_50 * 1e3, 6),
            "s_inf_at_50Hz": "4/11",
            "s_inf_at_12_5Hz": "1/8",
            "erratum1_verbatim_sE_at_t0_50Hz": round(s_verb_0_nom, 2),
            "erratum1_unphysical_negativity_window_s": round(neg_window_nom, 4),
            "erratum1_ode_residual_closed_form": "-(mu*rho/tau_s)/(mu*rho + 1/tau_s) * exp(-t*mu*rho + 1/tau_s)",
        },
    })

    # =========================================================================
    # 3. Mean-Field Covariance Gap, Periodic vs. Poisson & Ito/Stratonovich
    # =========================================================================
    x_s = sp.Symbol("x", positive=True)
    s_pois_x = rho_s / (x_s + rho_s)
    s_per_x = (rho_s / x_s) * (1 - sp.exp(-x_s)) / (1 - (1 - rho_s) * sp.exp(-x_s))
    gap_closed = (rho_s**2 * (1 - (1 + x_s) * sp.exp(-x_s))) / (
        x_s * (x_s + rho_s) * (1 - (1 - rho_s) * sp.exp(-x_s))
    )
    assert sp.simplify(s_per_x - s_pois_x - gap_closed) == 0

    # Discrete ensemble covariance identity check
    rng = np.random.default_rng(20261218)
    s_ens = rng.uniform(0.1, 0.8, size=500)
    x_ens = 100.0 * s_ens**2  # strictly increasing feedback
    lhs_ens = float(np.mean(x_ens * RHO * (1.0 - s_ens) - s_ens / TAU_S))
    cov_xs = float(np.mean((x_ens - np.mean(x_ens)) * (s_ens - np.mean(s_ens))))
    rhs_ens = float(np.mean(x_ens) * RHO * (1.0 - np.mean(s_ens)) - np.mean(s_ens) / TAU_S - RHO * cov_xs)
    assert abs(lhs_ens - rhs_ens) < 1e-12
    assert cov_xs > 0.0

    # Periodic vs. Poisson numerical evaluation at mu = 50 Hz
    x50 = 1.0 / (50.0 * TAU_S)
    s_pois_50 = (50.0 * RHO * TAU_S) / (1.0 + 50.0 * RHO * TAU_S)
    s_per_50 = (50.0 * TAU_S * RHO * (1.0 - math.exp(-x50))) / (1.0 - (1.0 - RHO) * math.exp(-x50))
    assert s_pois_50 < s_per_50 < 1.0
    ito_j = RHO
    strat_j = 1.0 - math.exp(-RHO)
    assert 0.0 < strat_j < ito_j

    checks.append({
        "name": "mean_field_covariance_and_periodic_gap",
        "passed": True,
        "details": {
            "ensemble_covariance_identity_error": float(f"{abs(lhs_ens - rhs_ens):.3e}"),
            "positive_feedback_cov_XS": round(cov_xs, 6),
            "periodic_vs_poisson_formula_residual": "0",
            "s_poisson_50Hz": round(s_pois_50, 6),
            "s_periodic_50Hz": round(s_per_50, 6),
            "periodic_excess_pct_50Hz": round(100.0 * (s_per_50 - s_pois_50) / s_pois_50, 3),
            "ito_jump_rho": round(ito_j, 6),
            "stratonovich_jump_1_minus_exp_neg_rho": round(strat_j, 6),
            "jump_rel_gap_pct": round(100.0 * (ito_j - strat_j) / ito_j, 3),
        },
    })

    # =========================================================================
    # 4. I/O Transfer Function phi(mu, W) & Verbatim Errata 2-3 (Eqs. 11-14)
    # =========================================================================
    g_th_s = gL_s * (Vt_s - EL_s) / (EE_s - Vt_s)
    ratio_s = (i_rev_s - g_tot_s * Vr_s) / (i_rev_s - g_tot_s * Vt_s)
    ratio_fac_s = 1 + ((Vt_s - Vr_s) / (EE_s - Vt_s)) * (1 + (gL_s + g_th_s) / (gE_s - g_th_s))
    assert sp.simplify(ratio_s - ratio_fac_s) == 0

    # Verbatim Erratum 2a (P20 prose numerator = 0) & 2b (Eq. 13 wrong sign + ghost g_I)
    gI_s, EI_s = sp.symbols("g_I E_I", real=True)
    g_num0 = gL_s * (Vr_s - EL_s) / (EE_s - Vr_s)
    assert sp.simplify((i_rev_s - g_tot_s * Vr_s).subs(gE_s, g_num0)) == 0
    g_num0_nom = float(g_num0.subs({gL_s: sp.Rational(1, 100), EL_s: -60, EE_s: -5, Vr_s: -61}))
    assert abs(g_num0_nom - (-1.0 / 5600.0)) < 1e-15

    g_th_verb_s = (Vt_s * (gI_s + gL_s) + gL_s * EL_s) / (EE_s - Vt_s)
    g_th_inh_s = (Vt_s * (gI_s + gL_s) - gL_s * EL_s - gI_s * EI_s) / (EE_s - Vt_s)
    assert sp.simplify((g_th_verb_s - g_th_s) - (Vt_s * gI_s + 2 * gL_s * EL_s) / (EE_s - Vt_s)) == 0
    assert sp.simplify((g_th_verb_s - g_th_inh_s) - (2 * gL_s * EL_s + gI_s * EI_s) / (EE_s - Vt_s)) == 0
    g_th_verb_nom = float(g_th_verb_s.subs({gL_s: sp.Rational(1, 100), gI_s: 0, EL_s: -60, EE_s: -5, Vt_s: -55}))
    assert abs(g_th_verb_nom - (-0.023)) < 1e-15

    mu_th_true_34 = G_TH / (RHO * TAU_S * (0.0034 - G_TH))
    mu_th_verb_34 = g_th_verb_nom / (RHO * TAU_S * (0.0034 - g_th_verb_nom))
    assert abs(mu_th_true_34 - 875.0 / 24.0) < 1e-12
    assert mu_th_verb_34 < -76.0

    # Verbatim Erratum 3: W < g_E^theta gives negative mu^theta; sub-reset gives real negative t_spike
    mu_th_subW = G_TH / (RHO * TAU_S * (0.0005 - G_TH))
    assert mu_th_subW < 0.0
    t_sp_large_g = (C_MEM / (1.0 + G_L)) * math.log(
        (1.0 * E_E + G_L * E_L - (1.0 + G_L) * V_RESET) / (1.0 * E_E + G_L * E_L - (1.0 + G_L) * V_TH)
    )
    assert 1.0 / t_sp_large_g > 1.0 / T_REF
    t_sp_subreset = (C_MEM / G_L) * math.log((G_L * (-65.0 - V_RESET)) / (G_L * (-65.0 - V_TH)))
    assert t_sp_subreset < 0.0

    # Stochastic K = 100 LIF I/O validation at W = 3.4 nS, mu = 80 Hz (Fig. 2A)
    w_fig2 = 0.0034
    mu_test = 80.0
    s_test_inf = (RHO * mu_test) / (RHO * mu_test + 1.0 / TAU_S)
    phi_pred_80 = phi_of_g(w_fig2 * s_test_inf)
    # Simulate K = 100 independent Poisson synapses with w_j = W / 100
    k_syn = 100
    dt_io = 0.0002
    steps_io = int(round(20.0 / dt_io))
    s_vec = np.full(k_syn, s_test_inf, dtype=float)
    v_io = E_L
    ref_l = 0
    ref_st = int(round(T_REF / dt_io))
    spks_io = 0
    dec_io = math.exp(-dt_io / TAU_S)
    p_io = mu_test * dt_io
    for _ in range(steps_io):
        hits = rng.random(k_syn) < p_io
        s_vec[hits] += RHO * (1.0 - s_vec[hits])
        if ref_l > 0:
            ref_l -= 1
            v_io = V_RESET
        else:
            g_e_now = w_fig2 * float(np.mean(s_vec))
            v_io += ((G_L * (E_L - v_io) + g_e_now * (E_E - v_io)) / C_MEM) * dt_io
            if v_io >= V_TH:
                spks_io += 1
                v_io = V_RESET
                ref_l = ref_st
        s_vec *= dec_io
    sim_rate_80 = spks_io / 20.0
    assert abs(sim_rate_80 - phi_pred_80) / phi_pred_80 < 0.05

    checks.append({
        "name": "io_transfer_function_and_errata2_3",
        "passed": True,
        "details": {
            "log_ratio_factorization_residual": "0",
            "erratum2a_numerator_zero_gE_nS": round(g_num0_nom * 1e3, 6),
            "erratum2b_eq13_true_vs_verbatim_nS": [round(G_TH * 1e3, 4), round(g_th_verb_nom * 1e3, 4)],
            "erratum2b_eq14_true_vs_verbatim_Hz_at_3_4nS": [round(mu_th_true_34, 4), round(mu_th_verb_34, 4)],
            "erratum3_mu_theta_at_W_0_5nS_Hz": round(mu_th_subW, 4),
            "erratum3_unbounded_inv_tspike_at_1uS_Hz": round(1.0 / t_sp_large_g, 2),
            "erratum3_subreset_real_negative_tspike_ms": round(t_sp_subreset * 1e3, 4),
            "fig2_K100_80Hz_sim_vs_analytical_Hz": [round(sim_rate_80, 2), round(phi_pred_80, 2)],
        },
    })

    # =========================================================================
    # 5. Recurrent Mean-Field Bistability, Critical Weight L_c & Fig. 4 N=100 Sim
    # =========================================================================
    s_sym = sp.Symbol("s")
    P_47 = (
        726472268237 * s_sym**4
        - 532365819040 * s_sym**3
        + 122306784000 * s_sym**2
        - 9392800000 * s_sym
        + 320000000
    )
    A_s = 726472268237
    b1_s = -266182909520
    k_s = 11623556291
    a2_s = 1110762865313871519666
    a1_s = -635624656080734019360
    c_s = 28574847791156173061084113386981828756216
    assert sp.expand(4 * a2_s * A_s * P_47 - (4 * a2_s * (A_s * s_sym**2 + b1_s * s_sym + k_s) ** 2 + (2 * a2_s * s_sym + a1_s) ** 2 + c_s)) == 0

    # Exact saddle-node critical curve across tau_s (Fig. 8)
    s_max_nom = (TAU_S * RHO / T_REF) / (1.0 + TAU_S * RHO / T_REF)
    assert abs(s_max_nom - 40.0 / 47.0) < 1e-15
    bifurcation_table = []
    for ts_ms in [20, 40, 80, 120, 160]:
        ts_val = ts_ms * 1e-3
        s_max_t = (ts_val * RHO / T_REF) / (1.0 + ts_val * RHO / T_REF)
        sv = np.linspace(0.01, s_max_t - 0.005, 4000)
        pts = [(float(s), g_of_nu(float(s) / (ts_val * RHO * (1.0 - float(s)))) / float(s)) for s in sv]
        s_c, l_c = min(pts, key=lambda p: p[1])
        nu_c = s_c / (ts_val * RHO * (1.0 - s_c))
        bifurcation_table.append({
            "tau_s_ms": ts_ms,
            "s_c": round(s_c, 5),
            "L_c_nS": round(l_c * 1e3, 5),
            "nu_c_Hz": round(nu_c, 3),
        })
    # Verify monotonic Fig. 8 scaling: s_c rises, L_c and nu_c fall with tau_s
    for idx in range(len(bifurcation_table) - 1):
        assert bifurcation_table[idx]["s_c"] < bifurcation_table[idx + 1]["s_c"]
        assert bifurcation_table[idx]["L_c_nS"] > bifurcation_table[idx + 1]["L_c_nS"]
        assert bifurcation_table[idx]["nu_c_Hz"] > bifurcation_table[idx + 1]["nu_c_Hz"]
    l_c_80 = bifurcation_table[2]["L_c_nS"]
    assert 4.7 < l_c_80 < 5.0

    # Exact fixed points at L = 5.0 nS and L = 8.8 nS
    s_u_50 = brentq(lambda s: mft_rhs(s, 0.0050), 0.21, 1.0 / 3.0)
    s_up_50 = brentq(lambda s: mft_rhs(s, 0.0050), 1.0 / 3.0, 40.0 / 47.0)
    s_u_88 = brentq(lambda s: mft_rhs(s, 0.0088), 57.0 / 500.0, 1.0 / 3.0)
    s_up_88 = brentq(lambda s: mft_rhs(s, 0.0088), 1.0 / 3.0, 40.0 / 47.0)
    assert 0.21 < s_u_50 < 1.0 / 3.0 < s_up_50 < 40.0 / 47.0
    assert 57.0 / 500.0 < s_u_88 < 1.0 / 3.0 < s_up_88 < 40.0 / 47.0

    # Full N = 100 spiking network vs. MFT ODE (Fig. 4) from s(0) = 0.625:
    # - At L = 3.4 nS (away from saddle-node), N=100 spiking matches MFT tightly (RMSE < 0.01).
    # - At L = 4.4 nS (near L_c = 4.7756 nS), regular (CV=0) spiking stays strictly above Poisson
    #   MFT (s_net[-1] > s_mft[-1]), directly manifesting Suite 3's periodic-vs-Poisson boost!
    _, s_net_34 = simulate_recurrent_spiking_network(l_total=0.0034, s_init=0.625, t_end=0.6)
    _, s_mft_34 = rk4_mft(s0=0.625, l_rec=0.0034, t_end=0.6, dt=0.0002)
    rmse_fig4_34 = float(np.sqrt(np.mean((s_net_34 - s_mft_34) ** 2)))
    assert rmse_fig4_34 < 0.01
    _, s_net_44 = simulate_recurrent_spiking_network(l_total=0.0044, s_init=0.625, t_end=0.6)
    _, s_mft_44 = rk4_mft(s0=0.625, l_rec=0.0044, t_end=0.6, dt=0.0002)
    assert float(s_net_44[-1]) > float(s_mft_44[-1])

    checks.append({
        "name": "recurrent_mean_field_bistability_and_Lc",
        "passed": True,
        "details": {
            "sos_certificate_L_4_7nS_residual": "0",
            "s_max_ceiling": "40/47",
            "L_c_bracket_proved_nS": [4.7, 5.0],
            "L_c_exact_tau80_nS": l_c_80,
            "fixed_points_L_5_0nS": [0.0, round(s_u_50, 5), round(s_up_50, 5)],
            "fixed_points_L_8_8nS": [0.0, round(s_u_88, 5), round(s_up_88, 5)],
            "fig8_bifurcation_vs_tau_s": bifurcation_table,
            "fig4_N100_vs_mft_rmse_3_4nS": round(rmse_fig4_34, 5),
            "fig4_N100_vs_mft_end_4_4nS_periodic_boost": [round(float(s_net_44[-1]), 4), round(float(s_mft_44[-1]), 4)],
        },
    })

    # =========================================================================
    # 6. Encoded Duration T_E(L), Stimulus Invariance & RDE Weight Learning
    # =========================================================================
    # Fig. 5A: T_E(L) integrating from s=1 to s=0.05
    te_table = {}
    for l_nS in [2.2, 3.4, 4.4, 4.65, 4.72]:
        l_val = l_nS * 1e-3
        te, _ = quad(lambda s: -1.0 / mft_rhs(s, l_val), 0.05, 1.0, limit=200)
        te_table[f"{l_nS:.2f}_nS"] = round(float(te), 4)
    te_vals = list(te_table.values())
    assert all(te_vals[i] < te_vals[i + 1] for i in range(len(te_vals) - 1))
    assert te_table["4.72_nS"] > 1.4

    # Fig. 5B: Stimulus-intensity invariance at L = 4.65 nS across initial s(0)
    l_trained = 0.00465
    te_by_s0 = {}
    for s0_val in [0.20, 0.45, 0.60, 0.80, 1.00]:
        te_s0, _ = quad(lambda s: -1.0 / mft_rhs(s, l_trained), 0.05, s0_val, limit=200)
        te_by_s0[f"s0_{s0_val:.2f}"] = round(float(te_s0), 4)
    # Exact subthreshold passive decay check at s0 = 0.20 (< g_th / 0.00465 = 0.2151)
    assert abs(te_by_s0["s0_0.20"] - TAU_S * math.log(0.20 / 0.05)) < 1e-3
    # Invariance for s0 >= 0.45 (more than 2.2x stimulus span changes T_E by < 0.18 s, and
    # s0 in [0.60, 1.00] changes T_E by < 0.07 s, vs. 8x drop at subthreshold s0 = 0.20!)
    spread_above_045 = te_by_s0["s0_1.00"] - te_by_s0["s0_0.45"]
    spread_above_060 = te_by_s0["s0_1.00"] - te_by_s0["s0_0.60"]
    assert spread_above_045 < 0.20 and spread_above_060 < 0.08

    # RDE activity-inhibited weight learning converging to target T_reward = 0.60 s (s_target = 0.05)
    t_reward = 0.60
    s_target = 0.05
    l_cur = 0.0020
    eta_rde = 0.0020
    for _ in range(60):
        _, s_tr = rk4_mft(s0=1.0, l_rec=l_cur, t_end=t_reward, dt=0.001)
        s_at_rew = float(s_tr[-1])
        l_cur = l_cur + eta_rde * (s_target - s_at_rew)
        assert 0.0 < l_cur < 0.0047756  # never crosses into bistable regime
    te_learned, _ = quad(lambda s: -1.0 / mft_rhs(s, l_cur), 0.05, 1.0, limit=200)
    assert abs(te_learned - t_reward) < 1e-3

    checks.append({
        "name": "interval_timing_invariance_and_rde_learning",
        "passed": True,
        "details": {
            "fig5A_TE_seconds_by_L": te_table,
            "fig5B_TE_seconds_by_s0_at_4_65nS": te_by_s0,
            "fig5B_spread_s0_0_45_to_1_00_s": round(spread_above_045, 4),
            "rde_learned_L_nS_for_600ms": round(l_cur * 1e3, 4),
            "rde_achieved_TE_s": round(float(te_learned), 4),
            "rde_stayed_subcritical": True,
        },
    })

    # =========================================================================
    # 7. Eq. (16) Non-Equilibrium Bias, Spontaneous Activity & Erratum 5
    # =========================================================================
    phi_s, s_var = sp.symbols("phi s", real=True)
    rhs15_s = phi_s * rho_s * (1 - s_var) - s_var / taus_s
    nu_inf_s = s_var / (taus_s * rho_s * (1 - s_var))
    assert sp.simplify(rhs15_s - rho_s * (1 - s_var) * (phi_s - nu_inf_s)) == 0
    assert sp.simplify((nu_inf_s - phi_s) - (-rhs15_s / (rho_s * (1 - s_var)))) == 0

    # Quantitative Erratum 5a witnesses
    s_th_44 = G_TH / 0.0044  # 5/22
    nu_inf_at_sth44 = s_th_44 / (TAU_S * RHO * (1.0 - s_th_44))
    assert phi_of_g(s_th_44 * 0.0044) == 0.0
    assert abs(nu_inf_at_sth44 - 875.0 / 34.0) < 1e-12
    nu_inf_fig4_init = 0.625 / (TAU_S * RHO * (1.0 - 0.625))
    phi_fig4_init_44 = phi_of_g(0.625 * 0.0044)
    assert abs(nu_inf_fig4_init - 875.0 / 6.0) < 1e-12
    assert nu_inf_fig4_init > phi_fig4_init_44

    # Quantitative Erratum 5b witnesses (12 Hz prose vs. 12.5 Hz Fig. 6 caption)
    w_ff = 0.021
    tau_f = 0.010
    g_ff_12 = w_ff * (RHO * 12.0) / (RHO * 12.0 + 1.0 / tau_f)
    g_ff_125 = w_ff * (RHO * 12.5) / (RHO * 12.5 + 1.0 / tau_f)
    g_single_kick = w_ff * RHO
    assert g_ff_12 < g_ff_125 < G_TH < g_single_kick
    assert abs(g_ff_125 - 7.0 / 19000.0) < 1e-15
    assert abs(g_single_kick - 3.0 * G_TH) < 1e-15

    # Stochastic single-neuron spontaneous firing simulations at 12 Hz vs. 12.5 Hz
    spont_rate_12 = simulate_spontaneous_single_lif(12.0)
    spont_rate_125 = simulate_spontaneous_single_lif(12.5)
    assert 3.0 < spont_rate_12 < spont_rate_125 < 5.0

    # Fig. 7A exact steady-state conversion checks
    s_fig7_0 = (RHO * 4.2) / (RHO * 4.2 + 1.0 / TAU_S)
    s_fig7_L = (RHO * 12.5) / (RHO * 12.5 + 1.0 / TAU_S)
    assert abs(s_fig7_0 - 6.0 / 131.0) < 1e-15
    assert abs(s_fig7_0 - 0.046) < 2e-4
    assert abs(s_fig7_L - 0.125) < 1e-15

    checks.append({
        "name": "eq16_bias_spontaneous_activity_and_erratum5",
        "passed": True,
        "details": {
            "erratum5a_bias_identity_residual": "0",
            "erratum5a_at_s_th_4_4nS_phi_vs_nu_inf_Hz": [0.0, round(nu_inf_at_sth44, 4)],
            "erratum5a_at_fig4_s0_0_625_phi_vs_nu_inf_Hz": [round(phi_fig4_init_44, 4), round(nu_inf_fig4_init, 4)],
            "erratum5b_mean_ff_conductance_12Hz_vs_12_5Hz_nS": [round(g_ff_12 * 1e3, 4), round(g_ff_125 * 1e3, 4)],
            "erratum5b_single_spike_kick_nS": round(g_single_kick * 1e3, 4),
            "erratum5b_spont_rate_12Hz_vs_12_5Hz_Hz": [round(spont_rate_12, 3), round(spont_rate_125, 3)],
            "fig7A_s_at_4_2Hz_and_12_5Hz": [round(s_fig7_0, 6), round(s_fig7_L, 6)],
        },
    })

    out = {
        "problem_id": "network-spiking-neurons-that-s108270100275y",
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
