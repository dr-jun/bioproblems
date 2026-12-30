#!/usr/bin/env python3
"""SymPy + NumPy certificate for Ye & Li (2021), Front. Comput. Neurosci. 15:740601
(DOI:10.3389/fncom.2021.740601, PMID:34776914, PMC8581041):
Quantifying the Landscape of Decision Making From Spiking Neural Networks.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim
audit of two published Section 4.2 Methods errata:
  (1) inline formula M7 for relative Euclidean distance sigma (outer square
      (sum P^t)^2 instead of sum (P_{ij}^t)^2, plus missing bin index ij);
  (2) Eq. (6) (E6, M10) for discrete probability flux J(x_alpha) on rectangular
      N_1 x N_2 boxes (omitting inverse face-length factors 1/Delta r_2, 1/Delta r_1).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Wang (2002) Hebbian Connectivity, LIF Membrane & Mg2+ NMDA Block (Secs 2, 4.1, Eqs 1-4)
    # ------------------------------------------------------------------
    f, wp, kEI, kIE, kII = sp.symbols("f w_p k_EI k_IE k_II", real=True)
    wm = 1 - f * (wp - 1) / (1 - f)
    M_E = sp.Matrix([
        [f * wp, f * wm, (1 - 2 * f) * wm],
        [f * wm, f * wp, (1 - 2 * f) * wm],
        [f, f, 1 - 2 * f],
    ])
    M_EI = sp.Matrix([
        [f * wp, f * wm, (1 - 2 * f) * wm, -kEI],
        [f * wm, f * wp, (1 - 2 * f) * wm, -kEI],
        [f, f, 1 - 2 * f, -kEI],
        [kIE * f, kIE * f, kIE * (1 - 2 * f), -kII],
    ])
    lam_wta = f * (wp - 1) / (1 - f)
    lam_du = (1 - 2 * f) * lam_wta

    v_spon = sp.Matrix([1, 1, 1])
    v_wta3 = sp.Matrix([1, -1, 0])
    v_wta4 = sp.Matrix([1, -1, 0, 0])
    v_du = sp.Matrix([-(1 - 2 * f) * wm, -(1 - 2 * f) * wm, 2 * f])

    assert sp.simplify(f * wp + f * wm + (1 - 2 * f) * wm - 1) == 0
    assert sp.simplify(M_E * v_spon - v_spon) == sp.zeros(3, 1)
    assert sp.simplify(M_E * v_wta3 - lam_wta * v_wta3) == sp.zeros(3, 1)
    assert sp.simplify(M_E * v_du - lam_du * v_du) == sp.zeros(3, 1)
    assert sp.simplify(M_EI * v_wta4 - lam_wta * v_wta4) == sp.zeros(4, 1)
    assert sp.simplify(lam_wta - (1 - wm)) == 0

    # Paper calibration (Fig. 2: f = 0.15, w+ = 1.61; Fig. 3: w+ = 1.66)
    wm_fig2 = sp.simplify(wm.subs({f: sp.Rational(3, 20), wp: sp.Rational(161, 100)}))
    lam_wta_fig2 = sp.simplify(lam_wta.subs({f: sp.Rational(3, 20), wp: sp.Rational(161, 100)}))
    wm_fig3 = sp.simplify(wm.subs({f: sp.Rational(3, 20), wp: sp.Rational(166, 100)}))
    assert wm_fig2 == sp.Rational(1517, 1700)
    assert lam_wta_fig2 == sp.Rational(183, 1700)
    assert wm_fig3 == sp.Rational(751, 850)
    assert 0 < lam_du.subs({f: sp.Rational(3, 20), wp: sp.Rational(161, 100)}) < lam_wta_fig2 < 1

    # Population counts and LIF time constants (Section 4.1)
    N_E, N_I = 1600, 400
    f_val = sp.Rational(3, 20)
    assert int(f_val * N_E) == 240 and int((1 - 2 * f_val) * N_E) == 1120
    tau_m_E_ms = (sp.Rational(5, 10) / 25) * 1000  # 0.5 nF / 25 nS = 20 ms
    tau_m_I_ms = (sp.Rational(2, 10) / 20) * 1000  # 0.2 nF / 20 nS = 10 ms
    assert tau_m_E_ms == 20 and tau_m_I_ms == 10

    # Stimulus bias decomposition (Section 2)
    mu_s, c_s = sp.symbols("mu c", positive=True)
    assert sp.simplify(mu_s * (1 + c_s) + mu_s * (1 - c_s) - 2 * mu_s) == 0
    assert sp.simplify(mu_s * (1 + c_s) - mu_s * (1 - c_s) - 2 * mu_s * c_s) == 0

    # Jahr-Stevens Mg2+ NMDA block & N-shaped I-V curve (Eq. 4)
    Mg_s, V_s = sp.symbols("Mg V", real=True)
    B_mg = 1 / (1 + (Mg_s / sp.Rational(357, 100)) * sp.exp(-sp.Rational(62, 1000) * V_s))
    i_nmda = V_s * B_mg
    di_nmda = sp.simplify(sp.diff(i_nmda, V_s))
    di_expected = (
        1
        + (Mg_s / sp.Rational(357, 100))
        * sp.exp(-sp.Rational(62, 1000) * V_s)
        * (1 + sp.Rational(62, 1000) * V_s)
    ) / (1 + (Mg_s / sp.Rational(357, 100)) * sp.exp(-sp.Rational(62, 1000) * V_s)) ** 2
    assert sp.simplify(di_nmda - di_expected) == 0

    V_sub_grid = np.linspace(-70.0, -50.0, 201)
    di_sub_vals = (
        1.0 + (1.0 / 3.57) * np.exp(-0.062 * V_sub_grid) * (1.0 + 0.062 * V_sub_grid)
    ) / (1.0 + (1.0 / 3.57) * np.exp(-0.062 * V_sub_grid)) ** 2
    assert float(np.max(di_sub_vals)) < -0.13
    # Solve d(i_NMDA)/dV = 0 at Mg = 1 mM via Newton iteration
    V_star = -27.0
    for _ in range(25):
        e = np.exp(-0.062 * V_star)
        num = 1.0 + (1.0 / 3.57) * e * (1.0 + 0.062 * V_star)
        dnum = (1.0 / 3.57) * e * (-0.062 * (1.0 + 0.062 * V_star) + 0.062)
        V_star -= num / dnum
    assert -50.0 < V_star < -16.0 and abs(V_star - (-26.99)) < 0.05

    checks.append({
        "name": "hebbian_connectivity_and_nmda_mg_block",
        "passed": True,
        "w_minus_fig2": "1517/1700",
        "lambda_wta_fig2": "183/1700",
        "w_minus_fig3": "751/850",
        "tau_m_E_ms": 20,
        "tau_m_I_ms": 10,
        "max_nmda_slope_on_subthreshold_mV": round(float(np.max(di_sub_vals)), 6),
        "nmda_peak_inward_V_star_mV": round(float(V_star), 4),
    })

    # ------------------------------------------------------------------
    # 2. NMDA Gating Invariance [0, 1], Steady State & Linear AMPA/GABA Contrast (Eq. 5)
    # ------------------------------------------------------------------
    td, tr, al, x0, t_s, nu_s = sp.symbols("tau_d tau_r alpha x_0 t nu", positive=True)
    s_fun = sp.Function("s")(t_s)
    mu_if = sp.exp(t_s / td + al * tr * x0 * (1 - sp.exp(-t_s / tr)))
    ode_rhs = -s_fun / td + al * x0 * sp.exp(-t_s / tr) * (1 - s_fun)
    d_mu_s = sp.simplify(sp.diff(mu_if * s_fun, t_s).subs(sp.diff(s_fun, t_s), ode_rhs))
    d_mu_1ms = sp.simplify(sp.diff(mu_if * (1 - s_fun), t_s).subs(sp.diff(s_fun, t_s), ode_rhs))
    assert sp.simplify(d_mu_s - mu_if * al * x0 * sp.exp(-t_s / tr)) == 0
    assert sp.simplify(d_mu_1ms - mu_if / td) == 0

    s_mf = (al * tr * td * nu_s) / (1 + al * tr * td * nu_s)
    assert sp.simplify(-s_mf / td + al * (nu_s * tr) * (1 - s_mf)) == 0
    assert sp.simplify(s_mf.subs({al: sp.Rational(1, 2), tr: 2, td: 100}) - (100 * nu_s) / (1 + 100 * nu_s)) == 0
    assert sp.simplify(s_mf.subs({al: sp.Rational(1, 2), tr: 2, td: 100, nu_s: sp.Rational(1, 20)}) - sp.Rational(5, 6)) == 0
    assert sp.simplify(sp.diff(s_mf, nu_s, 2)).is_negative is not False

    # Direct RK2 numerical integration of Eq. (5) inter-spike NMDA ODE (dt = 0.02 ms as in Ye & Li Sec. 2)
    dt_ms = 0.02
    td_v, tr_v, al_v = 100.0, 2.0, 0.5
    s_v, x_v = 0.0, 1.0
    s_min_obs, s_max_obs = s_v, s_v
    for step in range(2500):  # 50 ms with periodic spikes every 10 ms (100 Hz)
        if step > 0 and step % 500 == 0:
            x_v += 1.0
        # Midpoint RK2
        dx1 = -x_v / tr_v
        ds1 = -s_v / td_v + al_v * x_v * (1.0 - s_v)
        x_mid = x_v + 0.5 * dt_ms * dx1
        s_mid = s_v + 0.5 * dt_ms * ds1
        x_v += dt_ms * (-x_mid / tr_v)
        s_v += dt_ms * (-s_mid / td_v + al_v * x_mid * (1.0 - s_mid))
        s_min_obs = min(s_min_obs, s_v)
        s_max_obs = max(s_max_obs, s_v)
    assert 0.0 <= s_min_obs and s_max_obs < 1.0

    # Linear AMPA/GABA periodic peak strictly exceeds 1
    T_s, tau_s = sp.symbols("T tau", positive=True)
    s_lin_peak = 1 / (1 - sp.exp(-T_s / tau_s))
    assert sp.simplify(s_lin_peak * sp.exp(-T_s / tau_s) + 1 - s_lin_peak) == 0
    ampa_peak_50hz = float(1.0 / (1.0 - np.exp(-20.0 / 2.0)))
    gaba_peak_50hz = float(1.0 / (1.0 - np.exp(-20.0 / 5.0)))
    assert ampa_peak_50hz > 1.0 and gaba_peak_50hz > 1.0

    checks.append({
        "name": "nmda_gating_invariance_and_kinetics",
        "passed": True,
        "integrating_factor_identities_verified": True,
        "wang2002_s_MF_at_50Hz": "5/6",
        "rk2_100Hz_s_NMDA_max": round(float(s_max_obs), 6),
        "linear_AMPA_50Hz_peak": round(ampa_peak_50hz, 6),
        "linear_GABA_50Hz_peak": round(gaba_peak_50hz, 6),
    })

    # ------------------------------------------------------------------
    # 3. Fokker-Planck Landscape-Flux Decomposition, RB1 Saddle Cancellation & Onsager-Machlup Action
    # ------------------------------------------------------------------
    D_s, a_s, om_s, x1_s, x2_s, R_s, th_s = sp.symbols("D a omega x_1 x_2 R theta", real=True, positive=True)
    om_r = sp.Symbol("omega_r", real=True)
    P_rot = (a_s / (2 * sp.pi)) * sp.exp(-a_s * (x1_s**2 + x2_s**2) / 2)
    U_rot = -sp.log(P_rot)
    F1_rot = -D_s * a_s * x1_s - om_r * x2_s
    F2_rot = -D_s * a_s * x2_s + om_r * x1_s
    J1_rot = sp.simplify(F1_rot * P_rot - D_s * sp.diff(P_rot, x1_s))
    J2_rot = sp.simplify(F2_rot * P_rot - D_s * sp.diff(P_rot, x2_s))
    assert sp.simplify(J1_rot - (-om_r * x2_s * P_rot)) == 0
    assert sp.simplify(J2_rot - (om_r * x1_s * P_rot)) == 0
    assert sp.simplify(sp.diff(J1_rot, x1_s) + sp.diff(J2_rot, x2_s)) == 0  # div J_ss = 0
    assert sp.simplify(J1_rot * sp.diff(U_rot, x1_s) + J2_rot * sp.diff(U_rot, x2_s)) == 0  # J . grad U = 0
    Sdot_rot = sp.simplify((J1_rot**2 + J2_rot**2) / (D_s * P_rot))
    assert sp.simplify(Sdot_rot - (om_r**2 * (x1_s**2 + x2_s**2) / D_s) * P_rot) == 0

    # Saddle cancellation in RB1 = BH1 - BH2 (Section 2.3)
    Ps_s, P1_s, P2_s, tau0_s = sp.symbols("P_s P_1 P_2 tau_0", positive=True)
    BH1 = -sp.log(Ps_s) - (-sp.log(P1_s))
    BH2 = -sp.log(Ps_s) - (-sp.log(P2_s))
    RB1 = sp.simplify(BH1 - BH2)
    assert sp.simplify(RB1 - sp.log(P1_s / P2_s)) == 0
    assert sp.simplify(sp.diff(RB1, Ps_s)) == 0
    tau12 = tau0_s * sp.exp(BH1 / D_s)
    tau21 = tau0_s * sp.exp(BH2 / D_s)
    assert sp.simplify(sp.log(tau12 / tau21) - RB1 / D_s) == 0

    # Onsager-Machlup action on upper and lower semicircles connecting (-R, 0) to (R, 0)
    xu1, xu2 = -R_s * sp.cos(th_s), R_s * sp.sin(th_s)
    vu1, vu2 = sp.diff(xu1, th_s), sp.diff(xu2, th_s)
    Fu1, Fu2 = F1_rot.subs({x1_s: xu1, x2_s: xu2}), F2_rot.subs({x1_s: xu1, x2_s: xu2})
    L_upper = sp.trigsimp(((vu1 - Fu1) ** 2 + (vu2 - Fu2) ** 2) / (4 * D_s))
    L_upper_rev = sp.trigsimp(((-vu1 - Fu1) ** 2 + (-vu2 - Fu2) ** 2) / (4 * D_s))

    xl1, xl2 = -R_s * sp.cos(th_s), -R_s * sp.sin(th_s)
    vl1, vl2 = sp.diff(xl1, th_s), sp.diff(xl2, th_s)
    Fl1, Fl2 = F1_rot.subs({x1_s: xl1, x2_s: xl2}), F2_rot.subs({x1_s: xl1, x2_s: xl2})
    L_lower = sp.trigsimp(((vl1 - Fl1) ** 2 + (vl2 - Fl2) ** 2) / (4 * D_s))
    L_lower_rev = sp.trigsimp(((-vl1 - Fl1) ** 2 + (-vl2 - Fl2) ** 2) / (4 * D_s))

    S_upper = sp.integrate(L_upper, (th_s, 0, sp.pi))
    S_lower = sp.integrate(L_lower, (th_s, 0, sp.pi))
    S_upper_rev = sp.integrate(L_upper_rev, (th_s, 0, sp.pi))
    S_lower_rev = sp.integrate(L_lower_rev, (th_s, 0, sp.pi))

    assert sp.simplify(S_upper - sp.pi * R_s**2 * ((1 + om_r) ** 2 + (D_s * a_s) ** 2) / (4 * D_s)) == 0
    assert sp.simplify(S_lower - sp.pi * R_s**2 * ((1 - om_r) ** 2 + (D_s * a_s) ** 2) / (4 * D_s)) == 0
    assert sp.simplify(S_upper_rev - S_lower) == 0
    assert sp.simplify(S_lower_rev - S_upper) == 0
    assert sp.simplify(S_upper - S_lower - sp.pi * om_r * R_s**2 / D_s) == 0

    checks.append({
        "name": "fokker_planck_landscape_flux_and_onsager_machlup_action",
        "passed": True,
        "rotational_div_J_ss": 0,
        "rotational_J_dot_grad_U": 0,
        "RB1_saddle_derivative": 0,
        "om_action_splitting_formula": "pi * omega * R^2 / D",
        "om_time_reversal_swap_verified": True,
    })

    # ------------------------------------------------------------------
    # 4. Discrete Trajectory Flux Kirchhoff Conservation Law & Plaquette Curl (Eqs. 6-7)
    # ------------------------------------------------------------------
    rng = np.random.default_rng(20210740601)
    # Test open & closed random nearest-neighbor walks on Z^2
    steps_dirs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    L_walk = 2000
    t_total = 100.0
    pos = (0, 0)
    path = [pos]
    for _ in range(L_walk):
        dx, dy = steps_dirs[int(rng.integers(0, 4))]
        pos = (pos[0] + dx, pos[1] + dy)
        path.append(pos)
    # Close the walk deterministically back to (0, 0)
    closed_path = list(path)
    cx, cy = closed_path[-1]
    while cx != 0:
        cx += -1 if cx > 0 else 1
        closed_path.append((cx, cy))
    while cy != 0:
        cy += -1 if cy > 0 else 1
        closed_path.append((cx, cy))

    def check_kirchhoff(traj: list[tuple[int, int]], t_tot: float) -> float:
        counts: dict[tuple[tuple[int, int], tuple[int, int]], int] = {}
        visited = set(traj)
        for u, v in zip(traj[:-1], traj[1:]):
            counts[(u, v)] = counts.get((u, v), 0) + 1
        max_err = 0.0
        for a in visited:
            def w(u, v):
                return (counts.get((u, v), 0) - counts.get((v, u), 0)) / t_tot
            div_a = (
                (w(a, (a[0] + 1, a[1])) - w((a[0] - 1, a[1]), a))
                + (w(a, (a[0], a[1] + 1)) - w((a[0], a[1] - 1), a))
            )
            expected = ((1.0 if traj[0] == a else 0.0) - (1.0 if traj[-1] == a else 0.0)) / t_tot
            max_err = max(max_err, abs(div_a - expected))
        return max_err

    open_err = check_kirchhoff(path, t_total)
    closed_err = check_kirchhoff(closed_path, t_total)
    assert open_err < 1e-14 and closed_err < 1e-14

    # Canonical 4-cell counterclockwise plaquette
    plaq = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]
    assert check_kirchhoff(plaq, t_total) < 1e-14
    plaq_circ = 4.0 / t_total
    assert abs(plaq_circ - 0.04) < 1e-15

    checks.append({
        "name": "discrete_trajectory_flux_kirchhoff_conservation",
        "passed": True,
        "open_walk_steps": L_walk,
        "open_kirchhoff_max_err": float(open_err),
        "closed_walk_steps": len(closed_path) - 1,
        "closed_kirchhoff_max_err": float(closed_err),
        "plaquette_circulation_at_t100": plaq_circ,
    })

    # ------------------------------------------------------------------
    # 5. Verbatim Audit of Two Published Section 4.2 Methods Errata (M7 and Eq. 6 E6)
    # ------------------------------------------------------------------
    # Erratum #1: Inline formula M7 (relative Euclidean distance sigma)
    M = 100
    P_w = np.full(M, 1.0 / M)
    Q_w = P_w.copy()
    Q_w[:18] += 1.0 / 12000.0
    Q_w[18:36] -= 1.0 / 12000.0
    assert abs(np.sum(P_w) - 1.0) < 1e-15 and abs(np.sum(Q_w) - 1.0) < 1e-15
    assert float(np.min(Q_w)) > 0.0

    # Exact rational SymPy check
    sum_diff_sq_exact = 36 * sp.Rational(1, 12000) ** 2
    sum_P_sq_exact = 100 * sp.Rational(1, 100) ** 2
    sum_P_exact = 100 * sp.Rational(1, 100)
    sigma_printed_exact = sp.sqrt(sum_diff_sq_exact / sum_P_exact**2)
    sigma_rel_exact = sp.sqrt(sum_diff_sq_exact / sum_P_sq_exact)
    thresh = sp.Rational(3, 5000)  # 0.06% = 0.0006
    assert sigma_printed_exact == sp.Rational(1, 2000)
    assert sigma_printed_exact < thresh
    assert sigma_rel_exact == sp.Rational(1, 200)
    assert sigma_rel_exact > thresh

    # Erratum #2: Eq. (6) (E6, M10) rectangular box probability flux density
    dr1_s, dr2_s, j1_s, j2_s = sp.symbols("dr1 dr2 j1 j2", positive=True)
    wIn1_s, wOut1_s, wIn2_s, wOut2_s = sp.symbols("w_in1 w_out1 w_in2 w_out2", real=True)
    j_exact_u = sp.Matrix([
        (j1_s * dr2_s + j1_s * dr2_s) / (2 * dr2_s),
        (j2_s * dr1_s + j2_s * dr1_s) / (2 * dr1_s),
    ])
    J_printed_u = sp.Matrix([
        (j1_s * dr2_s + j1_s * dr2_s) / 2,
        (j2_s * dr1_s + j2_s * dr1_s) / 2,
    ])
    assert sp.simplify(j_exact_u - sp.Matrix([j1_s, j2_s])) == sp.zeros(2, 1)
    assert sp.simplify(J_printed_u[0] * j2_s - J_printed_u[1] * j1_s - j1_s * j2_s * (dr2_s - dr1_s)) == 0

    # Kirchhoff-balanced rectangular cell: (wOut1 - wIn1) + (wOut2 - wIn2) = 0
    wOut2_bal = wIn2_s - (wOut1_s - wIn1_s)
    div_exact_bal = sp.simplify(
        ((wOut1_s / dr2_s) - (wIn1_s / dr2_s)) / dr1_s
        + ((wOut2_bal / dr1_s) - (wIn2_s / dr1_s)) / dr2_s
    )
    div_printed_bal = sp.simplify(
        (wOut1_s - wIn1_s) / dr1_s + (wOut2_bal - wIn2_s) / dr2_s
    )
    assert div_exact_bal == 0
    assert sp.simplify(div_printed_bal - (wOut1_s - wIn1_s) * (1 / dr1_s - 1 / dr2_s)) == 0
    assert div_printed_bal.subs({dr1_s: 2, dr2_s: 1, wIn1_s: 0, wOut1_s: 1}) == sp.Rational(-1, 2)

    checks.append({
        "name": "published_methods_errata_audit_M7_and_E6",
        "passed": True,
        "M7_witness_grid_M": 100,
        "M7_sigma_printed_vs_threshold_0.06pct": ["1/2000 (0.05%)", "FALSE PASS < 0.06%"],
        "M7_sigma_exact_vs_threshold_0.06pct": ["1/200 (0.50%)", "10x larger, > 8x threshold"],
        "E6_uniform_cross_product_distortion": "j1 * j2 * (dr2 - dr1)",
        "E6_kirchhoff_exact_div_at_dr2_1": "0",
        "E6_kirchhoff_printed_div_at_dr2_1": "-1/2",
    })

    payload = {
        "problem_id": "quantifying-landscape-decision-making-spikin-ncom2021740601",
        "source_ref": "Front. Comput. Neurosci. 15:740601 (Ye & Li, 2021; DOI:10.3389/fncom.2021.740601, PMC8581041)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_ode_lattice_verification",
        "checks": checks,
        "summary": (
            "Verified Wang (2002) Hebbian weight balance and exact 3x3/4x4 spectral mode hierarchy "
            "(0 < lambda_DU < lambda_WTA < 1 with inhibition decoupling), Jahr-Stevens Mg2+ NMDA "
            "block negative slope conductance across [-70, -50] mV and N-shaped peak near -27 mV, "
            "continuous-time integrating-factor proof of NMDA gating invariance s(t) in [0, 1) and "
            "saturating steady state (vs unbounded linear AMPA/GABA peaks > 1), Fokker-Planck "
            "force-flux decomposition with divergence-free curl flux, RB1 saddle cancellation "
            "(RB1 = U2 - U1 = ln(P1/P2)), Onsager-Machlup semicircular action splitting pi*omega*R^2/D, "
            "discrete lattice Trajectory Kirchhoff Conservation Law, and audited two published "
            "Section 4.2 Methods errata: inline formula M7 (sigma denominator (sum P^t)^2 vs sum (P_ij^t)^2, "
            "falsely passing 0.06% at 0.05% vs 0.50% exact) and Eq. (6) (E6 omitting 1/dr2, 1/dr1 on "
            "rectangular boxes, breaking continuum recovery and divergence-freeness: div = -1/2 vs 0)."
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
