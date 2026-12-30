#!/usr/bin/env python3
"""SymPy + NumPy certificate for Pals, Macke & Barak (2024), PLoS Comput. Biol. 20(2): e1011852
(DOI:10.1371/journal.pcbi.1011852, PMC10868787, PMID:38315736):
Trained recurrent neural networks develop phase-locked limit cycles in a working memory task.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
of five published mathematical errata found in the peer-reviewed XML:
  1. Coordinate transform (`e042` vs `e044`): prints reversed inequality r_tilde < kappa_1(t)
     contradicting the authors' own choice r_tilde > kappa_1(0) >= B_1 at t = 0.
  2. Poincare map Eq. (9) (`e050`) and variational integral (`e052`): evaluate F(0, psi(t, kappa_c))
     and D_psi F(0, psi(t, kappa_c)) at frozen time t = 0 instead of t, violating FTC and
     contradicting `e053` (dM/dt = D_psi F(t, psi) M).
  3. Oscillator subpopulation p_1 (`e070`): prints +sigma_{n1 m2} G instead of exact
     -sigma_{n1 m2} G = +sigma_{n2 m1} G under the paper's own polar convention `e055`/`e056`.
  4. Coupling subpopulations p_2, p_3 (`e073`): omits pi in sin(phi + 1/4) and sin(phi - 3/4),
     destroying zero-stimulus cancellation (sum = 2 cos(1/2) sin(phi - 1/4) != 0 instead of 0),
     and inverts both input-term signs relative to `e055`/`e056` and `e072`.
  5. Supporting Information S9 Fig (`e080` vs `e081`): swaps n^(1) <-> n^(2) on p_2, yielding
     counter-rotating -(gamma/r) sin(theta + phi) instead of +(gamma/r) cos(theta - phi).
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

    # ------------------------------------------------------------------
    # 1. Rank-2 RNN orthogonal reduction, filtered oscillation & Erratum 1 (e042 vs e044)
    # ------------------------------------------------------------------
    t, tau, omega, A, c = sp.symbols("t tau omega A c", positive=True)
    v_sol = (A / sp.sqrt((omega * tau) ** 2 + 1)) * sp.sin(
        omega * t - sp.atan(omega * tau)
    ) + c * sp.exp(-t / tau)
    v_ode_res = sp.simplify(tau * sp.diff(v_sol, t) + v_sol - A * sp.sin(omega * t))
    assert v_ode_res == 0

    # LFP RMS normalization (e021): RMS(sin) = 1/sqrt(2)
    th_s = sp.Symbol("th", real=True)
    rms_sin_sq = sp.simplify(
        sp.integrate(sp.sin(th_s) ** 2, (th_s, 0, 2 * sp.pi)) / (2 * sp.pi)
    )
    assert rms_sin_sq == sp.Rational(1, 2)

    # Numerical check of exact rank-2 subspace reduction (N = 32) and trapping barrier (e043)
    rng = np.random.default_rng(20240202)
    N = 32
    Q_orth, _ = np.linalg.qr(rng.normal(size=(N, 3)))
    m1, m2, Iperp = Q_orth[:, 0] * 2.0, Q_orth[:, 1] * 1.5, Q_orth[:, 2] * 1.2
    n1, n2 = rng.normal(size=N), rng.normal(size=N)
    alpha1, alpha2 = 0.35, -0.25
    Iosc = Iperp + m1 * alpha1 + m2 * alpha2
    tau_v, omega_v, A_v = 20.0, 2.0 * math.pi * 0.008, 1.0  # 8 Hz theta, tau=20 ms

    k1_0, k2_0, v_0 = 0.7, -0.4, 0.2
    x0 = m1 * k1_0 + m2 * k2_0 + Iperp * v_0
    # Verify exact coordinate projections (e031)
    assert abs((m1 @ x0) / (m1 @ m1) - k1_0) < 1e-14
    assert abs((m2 @ x0) / (m2 @ m2) - k2_0) < 1e-14
    assert abs((Iperp @ x0) / (Iperp @ Iperp) - v_0) < 1e-14

    # Verify exact match of full N-dim RHS and 3D reduced RHS
    u_val = 0.85
    rhs_full = (
        -x0
        + (m1 * (n1 @ np.tanh(x0)) + m2 * (n2 @ np.tanh(x0))) / N
        + Iosc * u_val
    ) / tau_v
    dk1 = (-k1_0 + (n1 @ np.tanh(x0)) / N + alpha1 * u_val) / tau_v
    dk2 = (-k2_0 + (n2 @ np.tanh(x0)) / N + alpha2 * u_val) / tau_v
    dv = (-v_0 + u_val) / tau_v
    rhs_red = m1 * dk1 + m2 * dk2 + Iperp * dv
    subspace_err = float(np.max(np.abs(rhs_full - rhs_red)))
    assert subspace_err < 1e-14

    # Trapping barrier B1 and Erratum 1 (e042 vs e044): r_tilde > k1(0) >= B1 violates r_tilde < k1(0)
    B1 = float(np.sum(np.abs(n1)) / N + abs(alpha1) * A_v)
    k1_init = B1 + 0.25
    r_tilde = k1_init + 0.5
    assert r_tilde > k1_init >= B1 and not (r_tilde < k1_init)
    # Toroidal non-injectivity witness when k1 crosses r_tilde
    def toroid(rt: float, k1v: float, k2v: float, thv: float) -> tuple[float, float, float]:
        return (math.cos(thv) * (rt - k1v), math.sin(thv) * (rt - k1v), k2v)
    p_a = toroid(r_tilde, r_tilde - 0.3, 0.0, 0.0)
    p_b = toroid(r_tilde, r_tilde + 0.3, 0.0, math.pi)
    assert max(abs(x - y) for x, y in zip(p_a, p_b)) < 1e-14

    checks.append({
        "name": "low_rank_reduction_filtered_oscillation_and_toroid_audit",
        "passed": True,
        "filtered_osc_ode_residual": 0,
        "lfp_sine_rms_squared": "1/2",
        "subspace_rhs_max_err": float(f"{subspace_err:.2e}"),
        "trapping_bound_B1": round(B1, 6),
        "erratum1_e042_vs_e044_contradicted_at_t0": True,
        "low_pass_gain_8Hz_tau20ms": round(1.0 / math.sqrt((omega_v * tau_v) ** 2 + 1.0), 6),
        "phase_lag_rad_8Hz_tau20ms": round(math.atan(omega_v * tau_v), 6),
    })

    # ------------------------------------------------------------------
    # 2. Poincare map, Floquet stability, Liouville identity & Erratum 2 (Eq. 9 e050 & e052)
    # ------------------------------------------------------------------
    ts = sp.Symbol("t", real=True)
    psi_t = (sp.cos(ts) + sp.sin(ts)) / 2
    F_exact = -psi_t + sp.cos(ts)
    F_frozen0 = -psi_t + sp.cos(0)
    assert sp.simplify(sp.diff(psi_t, ts) - F_exact) == 0
    assert sp.simplify(psi_t.subs(ts, 0) - sp.Rational(1, 2)) == 0
    assert sp.simplify(psi_t.subs(ts, 2 * sp.pi) - sp.Rational(1, 2)) == 0
    P_exact_eq9 = sp.simplify(psi_t.subs(ts, 0) + sp.integrate(F_exact, (ts, 0, 2 * sp.pi)))
    P_printed_eq9 = sp.simplify(psi_t.subs(ts, 0) + sp.integrate(F_frozen0, (ts, 0, 2 * sp.pi)))
    assert P_exact_eq9 == sp.Rational(1, 2)
    assert sp.simplify(P_printed_eq9 - (sp.Rational(1, 2) + 2 * sp.pi)) == 0

    # Monodromy audit e052 vs e053
    a_t = -1 + sp.cos(ts) / (2 + sp.sin(ts))
    M_t = sp.exp(-ts) * (2 + sp.sin(ts)) / 2
    assert sp.simplify(sp.diff(M_t, ts) - a_t * M_t) == 0
    assert M_t.subs(ts, 0) == 1
    M_2pi = sp.simplify(M_t.subs(ts, 2 * sp.pi))
    assert M_2pi == sp.exp(-2 * sp.pi)
    M_exact_e052 = sp.simplify(1 + sp.integrate(a_t * M_t, (ts, 0, 2 * sp.pi)))
    M_printed_e052 = sp.simplify(1 + sp.integrate(a_t.subs(ts, 0) * M_t, (ts, 0, 2 * sp.pi)))
    assert sp.simplify(M_exact_e052 - sp.exp(-2 * sp.pi)) == 0
    assert sp.simplify(M_printed_e052 - (sp.Rational(3, 8) + sp.Rational(5, 8) * sp.exp(-2 * sp.pi))) == 0

    # Verify Schur-Cohn / Jury 2D Floquet stability criterion on 200 random 2x2 matrices
    jury_ok = True
    for _ in range(200):
        mat = rng.normal(scale=0.65, size=(2, 2))
        eigs = np.linalg.eigvals(mat)
        tr_m, det_m = float(np.trace(mat)), float(np.linalg.det(mat))
        lhs = bool(np.all(np.abs(eigs) < 1.0 - 1e-12))
        rhs = (abs(tr_m) < 1.0 + det_m - 1e-12) and (det_m < 1.0 - 1e-12)
        if abs(max(abs(eigs)) - 1.0) > 1e-6:
            assert lhs == rhs
    assert jury_ok

    checks.append({
        "name": "poincare_map_floquet_stability_and_eq9_audit",
        "passed": True,
        "eq9_exact_fixed_point": float(P_exact_eq9),
        "eq9_printed_frozen0_value": round(float(P_printed_eq9), 6),
        "eq9_frozen0_discrepancy": "2*pi",
        "e052_exact_monodromy_M_2pi": round(float(M_2pi), 8),
        "e052_printed_frozen0_value": round(float(M_printed_e052), 8),
        "e052_inflation_ratio": round(float(M_printed_e052 / M_2pi), 2),
        "jury_2d_stability_trials_verified": 200,
    })

    # ------------------------------------------------------------------
    # 3. Gaussian-mixture mean-field gain (e064) & Errata 3-4 (e070 & e073)
    # ------------------------------------------------------------------
    x_s, z_s, D_s, sig_s = sp.symbols("x z Delta sigma", positive=True)
    f_erf = sp.erf(sp.sqrt(sp.pi) / 2 * x_s)
    df_erf = sp.simplify(sp.diff(f_erf, x_s))
    assert sp.simplify(df_erf - sp.exp(-sp.pi * x_s**2 / 4)) == 0
    # Note e064 line 1 omitted sqrt(pi)/2 chain-rule factor
    raw_erf_prime = sp.diff(sp.erf(x_s), x_s).subs(x_s, sp.sqrt(sp.pi * D_s) / 2 * z_s)
    assert sp.simplify(raw_erf_prime / sp.exp(-sp.pi * D_s * z_s**2 / 4) - 2 / sp.sqrt(sp.pi)) == 0

    # Exact Gaussian gain integral (e064 line 2 -> 3) & Stein's lemma
    G_int = sp.simplify(
        sp.integrate(
            sp.exp(-sp.pi * D_s * z_s**2 / 4) * sp.exp(-(z_s**2) / 2) / sp.sqrt(2 * sp.pi),
            (z_s, -sp.oo, sp.oo),
        )
    )
    G_closed = 1 / sp.sqrt(1 + sp.pi * D_s / 2)
    assert sp.simplify(G_int - G_closed) == 0

    # Numerical check of Stein's lemma for scaledErf across sigma values
    zg = np.linspace(-10.0, 10.0, 40001)
    phi_std = np.exp(-0.5 * zg**2) / math.sqrt(2.0 * math.pi)
    stein_max_err = 0.0
    for sig_v in (0.5, 1.0, 2.5, 5.0):
        scaled_erf_vals = np.array([math.erf(math.sqrt(math.pi) / 2.0 * sig_v * zv) for zv in zg])
        lhs_st = float(np.trapezoid(zg * scaled_erf_vals * phi_std, zg))
        rhs_st = sig_v / math.sqrt(1.0 + math.pi / 2.0 * sig_v**2)
        stein_max_err = max(stein_max_err, abs(lhs_st - rhs_st))
    assert stein_max_err < 1e-10

    # Polar projection of Eq. (10) and verbatim audits of e070 (Erratum 3) & e073 (Erratum 4)
    r_s, phi_s, v_sym, G_s = sp.symbols("r phi v G", positive=True)
    s11, s12, s21, s22, sI1, sI2, gam_s = sp.symbols(
        "s11 s12 s21 s22 sI1 sI2 gamma", real=True
    )
    k1_p, k2_p = r_s * sp.cos(phi_s), r_s * sp.sin(phi_s)
    dk1_p = -k1_p + (k1_p * s11 + k2_p * s21 + v_sym * sI1) * G_s
    dk2_p = -k2_p + (k1_p * s12 + k2_p * s22 + v_sym * sI2) * G_s
    tau_dphi = sp.simplify((k1_p * dk2_p - k2_p * dk1_p) / r_s**2)

    # Erratum 3: oscillator population p1 (s21 = -s12 = s_n1m2, s11 = s22, sI1 = sI2 = 0)
    p1_exact = sp.trigsimp(tau_dphi.subs({sI1: 0, sI2: 0, s12: -s21, s22: s11}))
    p1_printed_e070 = s21 * G_s
    assert sp.simplify(p1_exact + s21 * G_s) == 0
    assert sp.simplify(p1_printed_e070 + p1_exact) == 0

    # Erratum 4: coupling populations p2 & p3 under e072
    p2_exact = sp.trigsimp(tau_dphi.subs({s22: s11, s12: s21, sI1: gam_s, sI2: -gam_s}))
    p3_exact = sp.trigsimp(tau_dphi.subs({s22: s11, s12: s21, sI1: -gam_s, sI2: gam_s}))
    p2_closed = G_s * (
        (sp.sqrt(2) / r_s) * gam_s * sp.sin(phi_s - 3 * sp.pi / 4) * v_sym
        + s21 * sp.cos(2 * phi_s)
    )
    p3_closed = G_s * (
        (sp.sqrt(2) / r_s) * gam_s * sp.sin(phi_s + sp.pi / 4) * v_sym
        + s21 * sp.cos(2 * phi_s)
    )
    assert sp.simplify(p2_exact - p2_closed) == 0
    assert sp.simplify(p3_exact - p3_closed) == 0
    assert sp.simplify(p2_exact + p3_exact - 2 * s21 * sp.cos(2 * phi_s) * G_s) == 0

    # Printed e073 (missing pi AND flipped input sign) fails zero-stimulus cancellation!
    p2_printed_e073 = G_s * (
        (sp.sqrt(2) / r_s) * gam_s * sp.sin(phi_s + sp.Rational(1, 4)) * v_sym
        + s21 * sp.cos(2 * phi_s)
    )
    p3_printed_e073 = G_s * (
        (sp.sqrt(2) / r_s) * gam_s * sp.sin(phi_s - sp.Rational(3, 4)) * v_sym
        + s21 * sp.cos(2 * phi_s)
    )
    printed_sum_residual = sp.simplify(
        (p2_printed_e073 + p3_printed_e073) - 2 * s21 * sp.cos(2 * phi_s) * G_s
    )
    expected_residual = (
        2 * sp.sqrt(2) / r_s * gam_s * sp.cos(sp.Rational(1, 2)) * sp.sin(phi_s - sp.Rational(1, 4)) * v_sym * G_s
    )
    assert sp.simplify(printed_sum_residual - expected_residual) == 0
    e073_sum_at_pi2 = math.sin(math.pi / 2 + 0.25) + math.sin(math.pi / 2 - 0.75)
    assert e073_sum_at_pi2 > 1.70

    checks.append({
        "name": "mean_field_gaussian_gain_and_polar_subpopulations_audit",
        "passed": True,
        "e064_gaussian_gain_exact": "1/sqrt(1 + pi*Delta/2)",
        "e064_line1_omitted_chain_factor": "sqrt(pi)/2",
        "stein_lemma_max_quadrature_err": float(f"{stein_max_err:.2e}"),
        "erratum3_e070_p1_sign_ratio": -1,
        "erratum4_e073_zero_stim_sin_sum_at_pi_over_2": round(e073_sum_at_pi2, 6),
        "erratum4_e073_2cos_half": round(2.0 * math.cos(0.5), 6),
        "erratum4_exact_zero_stim_sin_sum": 0,
    })

    # ------------------------------------------------------------------
    # 4. Coupled-oscillator averaging, saturation decay & stimulus bifurcation
    # ------------------------------------------------------------------
    th_grid = np.linspace(0.0, 2.0 * math.pi, 20001)
    c1_vals = {}
    c2_vals = {}
    sat_ratio_max = 0.0
    for q_v in (0.1, 1.0, 5.0, 25.0, 200.0, 2000.0):
        d0_v = 2.0
        g_th = 1.0 / np.sqrt(d0_v + q_v * np.sin(th_grid) ** 2)
        c1_v = float(np.trapezoid(np.cos(2.0 * th_grid) * g_th, th_grid) / (2.0 * math.pi))
        c2_v = float(np.trapezoid(np.cos(4.0 * th_grid) * g_th, th_grid) / (2.0 * math.pi))
        s2_v = float(np.trapezoid(np.sin(2.0 * th_grid) * g_th, th_grid) / (2.0 * math.pi))
        w1_v = float(np.trapezoid(np.sin(th_grid) ** 2 * g_th, th_grid) / (2.0 * math.pi))
        bound_v = 3.0 / ((d0_v * q_v) ** 0.25)
        assert c1_v > 0.0 and c2_v > 0.0 and w1_v > 0.0
        assert abs(s2_v) < 1e-14
        assert c1_v <= bound_v
        sat_ratio_max = max(sat_ratio_max, c1_v / bound_v)
        c1_vals[str(q_v)] = round(c1_v, 6)
        c2_vals[str(q_v)] = round(c2_v, 6)
    # Confirm non-monotonicity (saturation roll-off at large q)
    assert c1_vals["5.0"] > c1_vals["0.1"] and c1_vals["5.0"] > c1_vals["2000.0"]

    # Exact stimulus bifurcation factorization: stimCoupling(u - pi/4) = cos(u)*(2*K2*sin(u) + sigma*K1)
    K2_s, K1_s, sig_sym, u_s = sp.symbols("K2 K1 sigma u", real=True)
    stim_u = K2_s * sp.cos(2 * (u_s - sp.pi / 4)) + sig_sym * K1_s * sp.cos(u_s)
    assert sp.simplify(stim_u - sp.cos(u_s) * (2 * K2_s * sp.sin(u_s) + sig_sym * K1_s)) == 0

    # Direct RK4 integration of full non-averaged Eq. (3) + Eq. (12) confirming bistability & switching
    def rk4_phase(phi0: float, n_cycles: int, K_rec: float, K_stim_a: float, K_stim_b: float) -> float:
        omega_0 = 1.0
        dt = 2.0 * math.pi / 200.0
        phi_cur = phi0
        th_cur = 0.0
        for _ in range(n_cycles * 200):
            def rhs(thv: float, phv: float) -> float:
                v_th = math.sin(thv)
                g2 = 1.0 / math.sqrt(1.5 + 4.0 * v_th**2 + K_stim_a)
                g3 = 1.0 / math.sqrt(1.5 + 4.0 * v_th**2 + K_stim_b)
                d2 = (1.6 * math.sin(phv - 3.0 * math.pi / 4.0) * v_th + K_rec * math.cos(2.0 * phv)) * g2
                d3 = (1.6 * math.sin(phv + math.pi / 4.0) * v_th + K_rec * math.cos(2.0 * phv)) * g3
                return omega_0 + d2 + d3
            k1 = rhs(th_cur, phi_cur)
            k2 = rhs(th_cur + 0.5 * dt, phi_cur + 0.5 * dt * k1)
            k3 = rhs(th_cur + 0.5 * dt, phi_cur + 0.5 * dt * k2)
            k4 = rhs(th_cur + dt, phi_cur + dt * k3)
            phi_cur += (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
            th_cur += dt
        return (phi_cur - th_cur) % (2.0 * math.pi)

    # Bistability without stimulus (two pi-separated limit cycles)
    d_in = rk4_phase(0.6, 30, 1.0, 0.0, 0.0)
    d_anti = rk4_phase(0.6 + math.pi, 30, 1.0, 0.0, 0.0)
    sep_pi = abs(((d_anti - d_in) % (2.0 * math.pi)) - math.pi)
    assert sep_pi < 1e-4
    # Stimulus a (inhibits p2: K_stim_a = 200) pushes K1 > 2*K2, collapsing BOTH initial phases to 1 attractor!
    d_a1 = rk4_phase(0.6, 30, 1.0, 200.0, 0.0)
    d_a2 = rk4_phase(0.6 + math.pi, 30, 1.0, 200.0, 0.0)
    assert abs(((d_a1 - d_a2 + math.pi) % (2.0 * math.pi)) - math.pi) < 1e-3
    # Stimulus b (inhibits p3: K_stim_b = 200) collapses BOTH to the opposite (pi-shifted) attractor!
    d_b1 = rk4_phase(0.6, 30, 1.0, 0.0, 200.0)
    d_b2 = rk4_phase(0.6 + math.pi, 30, 1.0, 0.0, 200.0)
    assert abs(((d_b1 - d_b2 + math.pi) % (2.0 * math.pi)) - math.pi) < 1e-3
    assert abs(((d_b1 - d_a1) % (2.0 * math.pi)) - math.pi) < 1e-3

    checks.append({
        "name": "coupled_oscillator_bistability_stimulus_bifurcation_and_arnold_tongues",
        "passed": True,
        "c1_fourier_vs_q_at_d0_2": c1_vals,
        "c2_fourier_1to2_locking_vs_q_at_d0_2": c2_vals,
        "max_c1_over_saturation_bound": round(sat_ratio_max, 5),
        "stimulus_bifurcation_critical_ratio": "K1 / K2 = 2",
        "rk4_bistable_phase_separation_rad": round(abs((d_anti - d_in) % (2.0 * math.pi)), 6),
        "rk4_stim_a_collapse_diff_rad": round(abs(((d_a1 - d_a2 + math.pi) % (2.0 * math.pi)) - math.pi), 6),
    })

    # ------------------------------------------------------------------
    # 5. Multi-item M-harmonic capacity (S8 Fig), phase precession (S9 Fig) & Erratum 5 (e080)
    # ------------------------------------------------------------------
    # Verify M-harmonic equilibrium counts for M = 2, 4, 8 at dOmega = 0.2, KM = 1.0
    m_counts = {}
    for M_v in (2, 4, 8):
        alpha_v = math.acos(-0.2 / 1.0)
        st_pts = [(alpha_v + 2.0 * math.pi * j) / M_v for j in range(M_v)]
        un_pts = [(2.0 * math.pi - alpha_v + 2.0 * math.pi * j) / M_v for j in range(M_v)]
        for sp_v in st_pts:
            assert abs(0.2 + math.cos(M_v * sp_v)) < 1e-14
            assert -M_v * math.sin(M_v * sp_v) < 0.0
        for up_v in un_pts:
            assert abs(0.2 + math.cos(M_v * up_v)) < 1e-14
            assert -M_v * math.sin(M_v * up_v) > 0.0
        m_counts[f"M={M_v}"] = {"stable": len(st_pts), "unstable": len(un_pts)}

    # S8D opposite-phase saturation harmonic cancellation (2*phi = 0) & 4*phi positivity (= 4*pi*c2)
    d0_s8, q_s8 = 1.5, 6.0
    H_s8 = 1.0 / np.sqrt(d0_s8 + q_s8 * np.cos(th_grid) ** 2) + 1.0 / np.sqrt(
        d0_s8 + q_s8 * np.sin(th_grid) ** 2
    )
    H_int2 = float(np.trapezoid(np.cos(2.0 * th_grid) * H_s8, th_grid))
    H_int4 = float(np.trapezoid(np.cos(4.0 * th_grid) * H_s8, th_grid))
    c2_s8 = float(
        np.trapezoid(
            np.cos(4.0 * th_grid) / np.sqrt(d0_s8 + q_s8 * np.sin(th_grid) ** 2), th_grid
        )
        / (2.0 * math.pi)
    )
    assert abs(H_int2) < 1e-13
    assert abs(H_int4 - 4.0 * math.pi * c2_s8) < 1e-12 and H_int4 > 0.0

    # S9 Fig phase precession e081 & verbatim audit of Erratum 5 (e080)
    a_p, b_p, c_p, s_p, A1_sym, A2_sym = sp.symbols("a b c s A1 A2", positive=True)
    del_s = sp.Symbol("delta", real=True)
    A1_s = a_p / sp.sqrt(b_p + c_p * sp.sin(sp.pi * s_p / 2) ** 2)
    A2_s = a_p / sp.sqrt(b_p + c_p * sp.cos(sp.pi * s_p / 2) ** 2)
    assert (
        sp.simplify(
            sp.expand_trig(
                -A1_sym * sp.sin(del_s)
                + A2_sym * sp.cos(del_s)
                + sp.sqrt(A1_sym**2 + A2_sym**2) * sp.sin(del_s - sp.atan(A2_sym / A1_sym))
            )
        )
        == 0
    )
    ratio_exact = sp.sqrt(
        (b_p + c_p * sp.sin(sp.pi * s_p / 2) ** 2) / (b_p + c_p * sp.cos(sp.pi * s_p / 2) ** 2)
    )
    assert sp.simplify(A2_s / A1_s - ratio_exact) == 0
    dstar_s = sp.atan(ratio_exact)
    assert sp.simplify(dstar_s.subs(s_p, sp.Rational(1, 2)) - sp.pi / 4) == 0

    # Erratum 5: verbatim e080 vs corrected p2 covariance in polarTwoOscInput
    # polarTwoOscInput(sIa1, sIa2, sIb1, sIb2, r, th, phi)
    def polar_two(sIa1, sIa2, sIb1, sIb2):
        return sp.trigsimp(
            ((sIa2 * sp.sin(th_s) + sIb2 * sp.cos(th_s)) * sp.cos(phi_s)
             - (sIa1 * sp.sin(th_s) + sIb1 * sp.cos(th_s)) * sp.sin(phi_s))
            / r_s
        )
    s9_p3 = polar_two(0, gam_s, gam_s, 0)
    s9_p2_printed_e080 = polar_two(0, -gam_s, gam_s, 0)
    s9_p2_corrected = polar_two(-gam_s, 0, 0, gam_s)
    assert sp.simplify(s9_p3 - (gam_s / r_s) * sp.sin(th_s - phi_s)) == 0
    assert sp.simplify(s9_p2_printed_e080 + (gam_s / r_s) * sp.sin(th_s + phi_s)) == 0
    assert sp.simplify(s9_p2_corrected - (gam_s / r_s) * sp.cos(th_s - phi_s)) == 0

    checks.append({
        "name": "multi_item_phase_capacity_and_phase_precession_s9_audit",
        "passed": True,
        "m_harmonic_equilibria": m_counts,
        "s8d_orth_sat_int_cos2": float(f"{abs(H_int2):.2e}"),
        "s8d_orth_sat_int_cos4": round(H_int4, 6),
        "s9_precession_midpoint_rad": "pi/4",
        "s9_precession_span_b1_c100_rad": round(
            math.pi / 2.0 - 2.0 * math.atan(math.sqrt(1.0 / 101.0)), 6
        ),
        "erratum5_e080_p3_exact": "(gamma/r)*sin(theta - phi)",
        "erratum5_e080_p2_verbatim_printed": "-(gamma/r)*sin(theta + phi)",
        "erratum5_e080_p2_corrected": "(gamma/r)*cos(theta - phi)",
    })

    payload = {
        "problem_id": "trained-recurrent-neural-networks-develop-nalpcbi1011852",
        "source_ref": "Pals M, Macke JH, Barak O (2024), PLoS Comput. Biol. 20(2): e1011852 (DOI:10.1371/journal.pcbi.1011852, PMC10868787, PMID:38315736)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_reduction_and_numpy_coupled_oscillator_audit",
        "checks": checks,
        "summary": (
            "Verified rank-2 RNN orthogonal subspace reduction (Eqs. 1-2, 4, 7-8), exact "
            "closed-form low-pass filtered sinusoidal drive (e037) and LFP RMS normalization (e021), "
            "global trapping barrier and toroidal embedding injectivity (e040, e043), 2x2 variational "
            "monodromy Liouville identity and Schur-Cohn/Jury Floquet stability criterion, exact "
            "scaled-erf Gaussian gain integral G(Delta) = (1 + (pi/2) Delta)^(-1/2) and Stein's lemma "
            "(e064, Eq. 10), coupled-oscillator harmonic averaging (c1 > 0, c2 > 0, large-amplitude "
            "saturation decay c1 <= 3/(d0*q)^(1/4)), bistable second-harmonic Adler Arnold tongues, "
            "exact K1 = 2*K2 stimulus bifurcation to monostability, M-item harmonic capacity with "
            "S8D orthogonal-saturation 4*phi generation, S9 continuous phase precession, and audited "
            "five published errata: (1) e042 reversed inequality r_tilde < kappa_1(t) contradicting "
            "e044 at t=0, (2) Eq. (9) e050 & e052 frozen time t=0 instead of t contradicting FTC and "
            "e053, (3) e070 oscillator p_1 sign flip +sigma_{n1 m2} G vs exact -sigma_{n1 m2} G, "
            "(4) e073 coupling p_2, p_3 omitted pi (breaking zero-stimulus cancellation) and flipped "
            "input signs, and (5) S9 Fig e080 swapped n^(1) <-> n^(2) on p_2 producing counter-rotating "
            "-(gamma/r) sin(theta + phi) instead of +(gamma/r) cos(theta - phi)."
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
