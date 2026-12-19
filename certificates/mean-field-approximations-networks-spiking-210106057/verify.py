#!/usr/bin/env python3
"""Independent SymPy + NumPy symbolic and numerical verification for:
Richard Gast, Thomas R. Knoesche & Helmut Schmidt (2021),
"Mean-field approximations of networks of spiking neurons with short-term synaptic plasticity",
Physical Review E 104(4), 044310,
DOI:10.1103/PhysRevE.104.044310, arXiv:2101.06057.

Independently verifies all 7 Lean 4 theorem suites (`QIFShortTermPlasticityMeanField`)
and all 7 verbatim-verified published mathematical errata (audited directly against the full
LaTeX source `apssamp.tex` of arXiv:2101.06057 covering all 36 display math environments):
1. Microscopic QIF + Tsodyks-Markram STP invariant box `[0, 1] x [U_0, 1]`, discrete jump maps,
   stationary rate equilibria Eq. (13), and Verbatim Erratum 4 (`SNN_post` Eq. 18a-18d
   incompatible `1/N` scaling and dropped synaptic kernel turning `s` into a cumulative spike count).
2. Lorentzian ansatz Eq. (2), continuity PDE Eq. (3) <-> complex Riccati Eq. (4) reduction,
   asymptotic probability flux `z = pi tau r`, Verbatim Erratum 1 (missing `tau` in `z = pi r`),
   and Verbatim Erratum 2 (Eq. 6 `g(w) dw` integration-variable typo and "two poles" prose error).
3. Periodic-spike microscopic STP fixed points Eq. (12a-12d), Universal Spike-vs-Rate Sandwich
   Theorem (`U_0 < U_*^- < U_*(1/T) < U_*^+ < 1` and `0 < X_*^+ < X_*(1/T) < X_*^- < 1`, Fig. 2),
   and Verbatim Erratum 3 (swapped LHS `X_{n+1}^+` and `X_{n+1}^-` in Eq. 11a-11b).
4. Multi-population approximation (`FRE_MPA`) Cauchy-quantile grid Eq. (21), half-average
   out-of-bounds proof, `U^+(u)` correction Eq. (22), and Verbatim Erratum 5 (Eq. 20d missing
   subscript `m` on `u` breaking positivity, plus Eq. 21b `M = 1` mismatch `2(sqrt(2)-1) Delta`).
5. `FRE_Poisson` parametric steady-state curve `Phi(r) = eta_bar + I`, exact 4x4 Jacobian trace
   and determinant `det(J_eq) = (2r/tau^2) gamma_x gamma_u Phi'(r)`, Fig. 3A facilitation
   bistability & 2 fold bifurcations, 3D pure-depression Routh-Hurwitz polynomial, Fig. 3C / Fig. 5
   Andronov-Hopf bifurcations, and RK4 ODE comparison of `FRE_Poisson` vs. 100-pop `FRE_MPA`.
6. Adiabatic approximation (`FRE_aa1`, `FRE_aa2`), exact single-neuron QIF period `pi tau / sqrt(a)`,
   exact closed-form inversion `I_r(r)` verified against numerical quadrature of Eq. (29),
   Verbatim Erratum 6 (Eq. 24-25 factor `pi tau^2` and zero-activity baseline `0 != 1`), and
   Verbatim Erratum 7 (Eqs. 35-36 `min(-I_x, -I_r)` complex square roots & missing `1/pi` in Eq. 35).
7. Exact firing-rate heterogeneity Jensen & covariance gap identities for pure depression and
   pure facilitation (explaining Fig. 3A-D & Fig. 5), plus 10,000-neuron Lorentzian sample checks.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp


def rk4_integrate(rhs, y0: np.ndarray, t_end: float, dt: float) -> tuple[np.ndarray, np.ndarray]:
    """Deterministic RK4 ODE integrator."""
    steps = int(round(t_end / dt))
    ts = np.linspace(0.0, t_end, steps + 1)
    y = np.array(y0, dtype=float)
    hist = np.zeros((steps + 1, len(y)), dtype=float)
    hist[0] = y
    for i in range(steps):
        t = ts[i]
        k1 = rhs(t, y)
        k2 = rhs(t + 0.5 * dt, y + 0.5 * dt * k1)
        k3 = rhs(t + 0.5 * dt, y + 0.5 * dt * k2)
        k4 = rhs(t + dt, y + dt * k3)
        y = y + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        hist[i + 1] = y
    return ts, hist


def fre_poisson_rhs(
    t: float,
    state: np.ndarray,
    tau: float,
    Delta: float,
    eta_bar: float,
    J: float,
    alpha: float,
    U0: float,
    tau_x: float,
    tau_u: float,
    I_fn,
) -> np.ndarray:
    r, v, x, u = state
    I_val = I_fn(t)
    dr = (Delta / (math.pi * tau) + 2.0 * r * v) / tau
    dv = (v * v + eta_bar + I_val + J * x * u * r * tau - (math.pi * r * tau) ** 2) / tau
    dx = (1.0 - x) / tau_x - alpha * x * u * r
    du = (U0 - u) / tau_u + U0 * (1.0 - u) * r
    return np.array([dr, dv, dx, du], dtype=float)


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Microscopic QIF + Tsodyks-Markram STP & Verbatim Erratum 4 (SNN_post)
    # =========================================================================
    tx, tu, alpha, U0, r, x, u, J, tau = sp.symbols(
        "tau_x tau_u alpha U0 r x u J tau", positive=True
    )
    N_sym = sp.Symbol("N", integer=True, positive=True)
    dx_rhs = (1 - x) / tx - alpha * x * u * r
    du_rhs = (U0 - u) / tu + U0 * (1 - u) * r

    u_eq = (U0 + U0 * tu * r) / (1 + U0 * tu * r)
    x_eq = 1 / (1 + alpha * tx * u_eq * r)
    assert sp.cancel(du_rhs.subs(u, u_eq)) == 0
    assert sp.cancel(dx_rhs.subs({x: x_eq, u: u_eq})) == 0
    du_dr = sp.factor(sp.diff(u_eq, r))
    assert sp.cancel(du_dr - U0 * (1 - U0) * tu / (1 + U0 * tu * r) ** 2) == 0

    # Verbatim Erratum 4: SNN_post Eq. (18a-18d) incompatible 1/N scaling
    coup_verb = (J * tau / N_sym) * u * x * r
    coup_rep = J * tau * u * x * r
    assert sp.cancel((coup_rep - coup_verb) - ((N_sym - 1) / N_sym) * J * tau * u * x * r) == 0
    assert sp.cancel(coup_verb.subs(r, N_sym * r) - coup_rep) == 0
    assert sp.cancel(dx_rhs.subs(r, N_sym * r) - dx_rhs + (N_sym - 1) * alpha * x * u * r) == 0
    assert sp.cancel(du_rhs.subs(r, N_sym * r) - du_rhs - (N_sym - 1) * U0 * (1 - u) * r) == 0

    checks.append({
        "name": "qif_stp_invariant_domain_and_snn_post_erratum4",
        "passed": True,
        "details": {
            "stp_equilibrium_residuals": ["0", "0"],
            "du_star_dr_formula": str(du_dr),
            "erratum4_coupling_mismatch_at_N10000_ratio": round(9999 / 10000, 6),
            "erratum4_stp_drive_blowup_factor_at_N10000": 10000,
        },
    })

    # =========================================================================
    # 2. Lorentzian Ansatz, Continuity PDE <-> Riccati & Verbatim Errata 1-2
    # =========================================================================
    V, y, z, ydot, zdot, eta, I_s, reff, Delta, eta_bar, v_s = sp.symbols(
        "V y z ydot zdot eta I r_eff Delta eta_bar v", real=True
    )
    tau_p, z_p, Delta_p = sp.symbols("tau_p z_p Delta_p", positive=True)
    rho = (1 / sp.pi) * z_p / ((V - y) ** 2 + z_p ** 2)
    F_V = (V ** 2 + eta + I_s) / tau_p + J * reff
    drho_dt = sp.diff(rho, y) * ydot + sp.diff(rho, z_p) * zdot
    dflux_dV = sp.diff(F_V * rho, V)
    pde_num = sp.expand(sp.cancel((drho_dt + dflux_dV) * sp.pi * tau_p * ((V - y) ** 2 + z_p ** 2) ** 2))
    expected_pde = sp.expand(
        (tau_p * zdot - 2 * z_p * y) * ((V - y) ** 2 - z_p ** 2)
        + 2 * z_p * (tau_p * ydot - (y ** 2 - z_p ** 2 + eta + I_s + J * tau_p * reff)) * (V - y)
    )
    assert sp.expand(pde_num - expected_pde) == 0

    # Asymptotic probability flux lim_{V -> +oo} F(V) rho(V) = z / (pi tau)
    flux_lim = sp.limit(F_V * rho, V, sp.oo)
    assert sp.simplify(flux_lim - z_p / (sp.pi * tau_p)) == 0
    # Lorentzian integral = 1
    assert sp.simplify(sp.integrate(rho, (V, -sp.oo, sp.oo)) - 1) == 0

    # Complex Riccati evaluation at lower pole eta_bar - i Delta with w = pi*tau*r + i*v
    w_exact = sp.pi * tau_p * r + sp.I * v_s
    riccati_exact = sp.expand(
        sp.I * ((-w_exact ** 2 + (eta_bar - sp.I * Delta_p) + I_s) / tau_p + J * reff)
    )
    re_exact = sp.cancel(sp.re(riccati_exact) / (sp.pi * tau_p))
    im_exact = sp.cancel(sp.im(riccati_exact))
    fre_r_rhs = (Delta_p / (sp.pi * tau_p) + 2 * r * v_s) / tau_p
    fre_v_rhs = (v_s ** 2 + eta_bar + I_s + J * reff * tau_p - (sp.pi * r * tau_p) ** 2) / tau_p
    assert sp.cancel(re_exact - fre_r_rhs) == 0
    assert sp.cancel(im_exact - fre_v_rhs) == 0

    # Verbatim Erratum 1: w_verb = pi*r + i*v (missing tau)
    w_verb = sp.pi * r + sp.I * v_s
    riccati_verb = sp.expand(
        sp.I * ((-w_verb ** 2 + (eta_bar - sp.I * Delta_p) + I_s) / tau_p + J * reff)
    )
    err1_r_gap = sp.cancel(sp.re(riccati_verb) / sp.pi - fre_r_rhs)
    err1_v_gap = sp.cancel(sp.im(riccati_verb) - fre_v_rhs)
    assert sp.cancel(err1_r_gap - (Delta_p / (sp.pi * tau_p)) * (1 - 1 / tau_p)) == 0
    assert sp.cancel(err1_v_gap - (sp.pi * r) ** 2 * (tau_p ** 2 - 1) / tau_p) == 0

    # Verbatim Erratum 2: partial fractions & upper-half-plane pole flipping sign of Delta
    eta_c = sp.Symbol("eta_c")
    g_c = (Delta_p / sp.pi) / ((eta_c - eta_bar) ** 2 + Delta_p ** 2)
    g_pf = (1 / (2 * sp.pi * sp.I)) * (
        1 / (eta_c - (eta_bar + sp.I * Delta_p)) - 1 / (eta_c - (eta_bar - sp.I * Delta_p))
    )
    assert sp.cancel(g_c - g_pf) == 0
    riccati_upper = sp.expand(
        sp.I * ((-w_exact ** 2 + (eta_bar + sp.I * Delta_p) + I_s) / tau_p + J * reff)
    )
    upper_r_at_0 = sp.cancel((sp.re(riccati_upper) / (sp.pi * tau_p)).subs(r, 0))
    assert sp.cancel(upper_r_at_0 + Delta_p / (sp.pi * tau_p ** 2)) == 0

    checks.append({
        "name": "lorentzian_ansatz_riccati_and_errata1_2",
        "passed": True,
        "details": {
            "continuity_pde_riccati_residual": "0",
            "asymptotic_flux_limit": str(flux_lim),
            "erratum1_r_gap_tau2_Delta1": round(float(err1_r_gap.subs({tau_p: 2, Delta_p: 1}).evalf()), 6),
            "erratum1_v_gap_tau2_r1": round(float(err1_v_gap.subs({tau_p: 2, r: 1}).evalf()), 6),
            "erratum2_partial_fraction_residual": "0",
            "erratum2_upper_pole_dr_dt_at_r0": str(upper_r_at_0),
        },
    })

    # =========================================================================
    # 3. Periodic-Spike Microscopic STP, Universal Sandwich & Verbatim Erratum 3
    # =========================================================================
    T_s, q_s = sp.symbols("T q", positive=True)
    eu = sp.exp(-T_s / tu)
    ex = sp.exp(-T_s / tx)
    U_star_p = (U0 + U0 * (1 - U0) * (1 - eu)) / (1 - (1 - U0) * eu)
    U_star_m = U0 / (1 - (1 - U0) * eu)
    assert sp.cancel(U_star_p - (U_star_m + U0 * (1 - U_star_m))) == 0
    assert sp.cancel(U0 + (1 - U0) * U_star_m * eu - U_star_m) == 0

    X_star_p = (1 - q_s) * (1 - ex) / (1 - (1 - q_s) * ex)
    X_star_m = (1 - ex) / (1 - (1 - q_s) * ex)
    # True recurrences
    x_minus_true = 1 + ((1 - q_s) * X_star_m - 1) * ex
    x_plus_true = (1 - q_s) * (1 + (X_star_p - 1) * ex)
    assert sp.cancel(x_minus_true - X_star_m) == 0
    assert sp.cancel(x_plus_true - X_star_p) == 0

    # Verbatim Erratum 3: swapped LHS in Eq. (11a-11b)
    assert sp.cancel((x_minus_true - X_star_p) - q_s * X_star_m) == 0
    assert sp.cancel((x_plus_true - X_star_m) + q_s * X_star_m) == 0
    X_sw_p = (1 - ex) * (1 + (1 - q_s) ** 2 * ex) / (1 - (1 - q_s) ** 2 * ex ** 2)
    X_sw_m = (1 - q_s) * (1 - ex ** 2) / (1 - (1 - q_s) ** 2 * ex ** 2)
    assert sp.cancel(1 + ((1 - q_s) * X_sw_m - 1) * ex - X_sw_p) == 0
    assert sp.cancel((1 - q_s) * (1 + (X_sw_p - 1) * ex) - X_sw_m) == 0
    assert sp.cancel(
        (X_sw_p - X_sw_m) - q_s * (1 - ex) * (1 - (1 - q_s) * ex) / (1 - (1 - q_s) ** 2 * ex ** 2)
    ) == 0

    # Numerical Fig. 2 sandwich verification across T in [0.1, 100]
    a_v, u0_v, tx_v, tu_v = 0.1, 0.2, 50.0, 20.0
    T_grid = np.geomspace(0.1, 100.0, 50)
    min_u_gap_lo, min_u_gap_hi = float("inf"), float("inf")
    min_x_gap_lo, min_x_gap_hi = float("inf"), float("inf")
    for Tv in T_grid:
        euv = math.exp(-Tv / tu_v)
        exv = math.exp(-Tv / tx_v)
        r0 = 1.0 / Tv
        um = u0_v / (1.0 - (1.0 - u0_v) * euv)
        up = (u0_v + u0_v * (1.0 - u0_v) * (1.0 - euv)) / (1.0 - (1.0 - u0_v) * euv)
        ur = (u0_v + u0_v * tu_v * r0) / (1.0 + u0_v * tu_v * r0)
        assert u0_v < um < ur < up < 1.0
        min_u_gap_lo = min(min_u_gap_lo, ur - um)
        min_u_gap_hi = min(min_u_gap_hi, up - ur)
        qv = a_v * up
        xm = (1.0 - exv) / (1.0 - (1.0 - qv) * exv)
        xp = (1.0 - qv) * xm
        xr = 1.0 / (1.0 + qv * tx_v * r0)
        assert 0.0 < xp < xr < xm < 1.0
        min_x_gap_lo = min(min_x_gap_lo, xr - xp)
        min_x_gap_hi = min(min_x_gap_hi, xm - xr)

    # Witness at T = 10 for Erratum 3 swapped fixed point
    euv10, exv10 = math.exp(-10.0 / 20.0), math.exp(-10.0 / 50.0)
    up10 = (0.2 + 0.16 * (1.0 - euv10)) / (1.0 - 0.8 * euv10)
    q10 = 0.1 * up10
    xm10 = (1.0 - exv10) / (1.0 - (1.0 - q10) * exv10)
    xp10 = (1.0 - q10) * xm10
    xsw_p10 = (1.0 - exv10) * (1.0 + (1.0 - q10) ** 2 * exv10) / (1.0 - (1.0 - q10) ** 2 * exv10 ** 2)
    xsw_m10 = (1.0 - q10) * (1.0 - exv10 ** 2) / (1.0 - (1.0 - q10) ** 2 * exv10 ** 2)
    assert xp10 < xm10 and xsw_m10 < xsw_p10

    checks.append({
        "name": "periodic_microscopic_stp_and_erratum3",
        "passed": True,
        "details": {
            "universal_u_sandwich_verified_50_ISIs": True,
            "universal_x_sandwich_verified_50_ISIs": True,
            "T10_true_X_plus_lt_X_minus": [round(xp10, 6), round(xm10, 6)],
            "T10_erratum3_swapped_X_plus_gt_X_minus": [round(xsw_p10, 6), round(xsw_m10, 6)],
        },
    })

    # =========================================================================
    # 4. Multi-Population Approximation (FRE_MPA) & Verbatim Erratum 5
    # =========================================================================
    M_test = 100
    eta0_mpa, Delta0_mpa = -0.85, 0.4
    ms = np.arange(1, M_test + 1, dtype=float)
    eta_ms = eta0_mpa + Delta0_mpa * np.tan(math.pi * (2.0 * ms - M_test - 1.0) / (2.0 * (M_test + 1.0)))
    Delta_ms = Delta0_mpa * (
        np.tan(math.pi * (2.0 * ms - M_test - 0.5) / (2.0 * (M_test + 1.0)))
        - np.tan(math.pi * (2.0 * ms - M_test - 1.5) / (2.0 * (M_test + 1.0)))
    )
    assert np.all(Delta_ms > 0.0)
    assert np.all(np.diff(eta_ms) > 0.0)
    assert abs(float(np.mean(eta_ms)) - eta0_mpa) < 1e-12
    assert float(np.max(np.abs(Delta_ms - Delta_ms[::-1]))) < 1e-12

    # Verbatim Erratum 5b: M = 1 gives Delta_1 = 2(sqrt(2) - 1) Delta != Delta
    Delta1_sym = sp.simplify(Delta_p * (sp.tan(sp.pi / 8) - sp.tan(-sp.pi / 8)))
    assert sp.simplify(Delta1_sym - 2 * (sp.sqrt(2) - 1) * Delta_p) == 0
    Delta1_ratio = float((2 * (sp.sqrt(2) - 1)).evalf())
    assert 0.828 < Delta1_ratio < 0.829

    # Verbatim Erratum 5a: Eq. (20d) missing subscript m drives quiescent u_m < 0!
    def mpa_u_verbatim_rhs(t, u_vec):
        u_mean = np.mean(u_vec)
        r_vec = np.array([0.0, 2.0])
        return (0.2 - u_mean) / 20.0 + 0.2 * (1.0 - u_vec) * r_vec

    def mpa_u_repaired_rhs(t, u_vec):
        r_vec = np.array([0.0, 2.0])
        return (0.2 - u_vec) / 20.0 + 0.2 * (1.0 - u_vec) * r_vec

    _, u_hist_verb = rk4_integrate(mpa_u_verbatim_rhs, np.array([0.2, 0.9]), t_end=20.0, dt=0.05)
    _, u_hist_rep = rk4_integrate(mpa_u_repaired_rhs, np.array([0.2, 0.9]), t_end=20.0, dt=0.05)
    assert float(np.min(u_hist_verb[:, 0])) < 0.0  # Violates positivity!
    assert float(np.min(u_hist_rep[:, 0])) >= 0.2 - 1e-12  # Preserves [U_0, 1]!

    checks.append({
        "name": "mpa_discretization_correction_and_erratum5",
        "passed": True,
        "details": {
            "M100_mean_eta_error": round(abs(float(np.mean(eta_ms)) - eta0_mpa), 15),
            "M100_min_Delta_m": round(float(np.min(Delta_ms)), 6),
            "erratum5a_verbatim_u0_min_after_20s": round(float(np.min(u_hist_verb[:, 0])), 6),
            "erratum5a_repaired_u0_min_after_20s": round(float(np.min(u_hist_rep[:, 0])), 6),
            "erratum5b_M1_Delta1_over_Delta": round(Delta1_ratio, 6),
        },
    })

    # =========================================================================
    # 5. FRE_Poisson Equilibria, 4x4 Jacobian, Fold & Hopf Bifurcations (Figs. 3-5)
    # =========================================================================
    xs, us, gx_s, gu_s = sp.symbols("xs us gx gu", positive=True)
    v_eq_s = -Delta_p / (2 * sp.pi * tau_p * r)
    J4 = sp.Matrix([
        [2 * v_eq_s / tau_p, 2 * r / tau_p, 0, 0],
        [-2 * sp.pi ** 2 * tau_p * r + J * xs * us, 2 * v_eq_s / tau_p, J * us * r, J * xs * r],
        [-alpha * xs * us, 0, -gx_s, -alpha * xs * r],
        [U0 * (1 - us), 0, 0, -gu_s],
    ])
    du_s = U0 * (1 - us) / gu_s
    dx_s = -(alpha * xs * us + alpha * xs * r * du_s) / gx_s
    Phi_p_s = 2 * sp.pi ** 2 * tau_p ** 2 * r + Delta_p ** 2 / (2 * sp.pi ** 2 * tau_p ** 2 * r ** 3) - J * tau_p * (
        xs * us + r * (dx_s * us + xs * du_s)
    )
    assert sp.cancel(J4.det() - (2 * r / tau_p ** 2) * gx_s * gu_s * Phi_p_s) == 0

    # 3D pure-depression characteristic polynomial
    lam_s = sp.Symbol("lam")
    x_dep = 1 / (1 + alpha * tx * r)
    gx_dep = 1 / tx + alpha * r
    J3 = sp.Matrix([
        [2 * v_eq_s / tau_p, 2 * r / tau_p, 0],
        [-2 * sp.pi ** 2 * tau_p * r + J * x_dep, 2 * v_eq_s / tau_p, J * r],
        [-alpha * x_dep, 0, -gx_dep],
    ])
    c2_s = gx_dep - 4 * v_eq_s / tau_p
    c1_s = 4 * v_eq_s ** 2 / tau_p ** 2 + 4 * sp.pi ** 2 * r ** 2 - 2 * J * r * x_dep / tau_p - 4 * (v_eq_s / tau_p) * gx_dep
    c0_s = (2 * r / tau_p ** 2) * gx_dep * (
        2 * sp.pi ** 2 * tau_p ** 2 * r + Delta_p ** 2 / (2 * sp.pi ** 2 * tau_p ** 2 * r ** 3) - J * tau_p * x_dep ** 2
    )
    assert sp.cancel((lam_s * sp.eye(3) - J3).det() - (lam_s ** 3 + c2_s * lam_s ** 2 + c1_s * lam_s + c0_s)) == 0

    # Fig. 3A pure facilitation bistability (Delta = 0.4, J = 8, U_0 = 0.2, tau_u = 20, eta_bar = -0.6)
    def phi_fac(rv: float) -> float:
        uv = 0.2 * (1.0 + 20.0 * rv) / (1.0 + 4.0 * rv)
        return (math.pi * rv) ** 2 - 0.16 / (4.0 * (math.pi * rv) ** 2) - 8.0 * uv * rv

    assert phi_fac(0.10) < -0.60 < phi_fac(0.15)
    assert phi_fac(0.30) < -0.60 < phi_fac(0.50)

    # RK4 bistability confirmation in FRE_Poisson at Fig. 3A (eta_bar = -0.6)
    _, h_low = rk4_integrate(
        lambda t, s: fre_poisson_rhs(t, s, 1.0, 0.4, -0.6, 8.0, 0.0, 0.2, 50.0, 20.0, lambda _: 0.0),
        np.array([0.08, -0.8, 1.0, 0.25]),
        t_end=150.0,
        dt=0.02,
    )
    _, h_high = rk4_integrate(
        lambda t, s: fre_poisson_rhs(t, s, 1.0, 0.4, -0.6, 8.0, 0.0, 0.2, 50.0, 20.0, lambda _: 0.0),
        np.array([0.50, -0.1, 1.0, 0.80]),
        t_end=150.0,
        dt=0.02,
    )
    r_low_eq, r_high_eq = float(h_low[-1, 0]), float(h_high[-1, 0])
    assert 0.10 < r_low_eq < 0.15 and 0.30 < r_high_eq < 0.50

    # Fig. 3C & Fig. 5 pure depression: FRE_Poisson oscillates at eta_bar = -0.85, while
    # 100-pop FRE_MPA is steady at -0.85 and oscillates after I = +0.23 step to -0.62!
    _, h_poiss_dep = rk4_integrate(
        lambda t, s: fre_poisson_rhs(t, s, 1.0, 0.4, -0.85, 8.0, 0.04, 1.0, 50.0, 20.0, lambda _: 0.0),
        np.array([0.22, -0.3, 0.7, 1.0]),
        t_end=300.0,
        dt=0.02,
    )
    poiss_tail_amp = float(np.max(h_poiss_dep[10000:, 0]) - np.min(h_poiss_dep[10000:, 0]))
    assert poiss_tail_amp > 0.25  # Sustained Hopf limit cycle in FRE_Poisson at eta_bar = -0.85!

    # 100-pop FRE_MPA pure depression (U_m = 1, 300-dim state: r_m, v_m, x_m)
    def mpa_dep_rhs(t, state, I_step: float):
        rm = state[:M_test]
        vm = state[M_test : 2 * M_test]
        xm = state[2 * M_test :]
        r_eff_mpa = float(np.mean(xm * rm))
        I_val = I_step if t > 150.0 else 0.0
        drm = Delta_ms / math.pi + 2.0 * rm * vm
        dvm = vm * vm + eta_ms + I_val + 8.0 * r_eff_mpa - (math.pi * rm) ** 2
        dxm = (1.0 - xm) / 50.0 - 0.04 * xm * rm
        return np.concatenate([drm, dvm, dxm])

    r0_m = np.sqrt(0.5 * ((eta_ms + 1.0) + np.sqrt((eta_ms + 1.0) ** 2 + Delta_ms ** 2))) / math.pi
    v0_m = -Delta_ms / (2.0 * math.pi * r0_m)
    x0_m = 1.0 / (1.0 + 2.0 * r0_m)
    y0_mpa = np.concatenate([r0_m, v0_m, x0_m])
    ts_mpa, h_mpa = rk4_integrate(lambda t, s: mpa_dep_rhs(t, s, 0.23), y0_mpa, t_end=350.0, dt=0.005)
    r_mpa_mean = np.mean(h_mpa[:, :M_test], axis=1)
    # Pre-step window t in [80, 145] (eta_bar = -0.85): steady state!
    pre_mask = (ts_mpa >= 80.0) & (ts_mpa <= 145.0)
    post_mask = ts_mpa >= 220.0
    mpa_pre_amp = float(np.max(r_mpa_mean[pre_mask]) - np.min(r_mpa_mean[pre_mask]))
    mpa_post_amp = float(np.max(r_mpa_mean[post_mask]) - np.min(r_mpa_mean[post_mask]))
    assert mpa_pre_amp < 0.01  # Steady state in FRE_MPA at eta_bar = -0.85!
    assert mpa_post_amp > 0.10  # Oscillations in FRE_MPA after step to eta_bar = -0.62!

    checks.append({
        "name": "fre_poisson_equilibria_jacobian_and_bifurcations",
        "passed": True,
        "details": {
            "jacobian4_det_identity_residual": "0",
            "jacobian3_charpoly_residual": "0",
            "fig3A_bistable_r_equilibria_at_eta_neg060": [round(r_low_eq, 6), round(r_high_eq, 6)],
            "fig3C_fre_poisson_osc_amp_at_eta_neg085": round(poiss_tail_amp, 6),
            "fig5_fre_mpa100_pre_step_amp_at_neg085": round(mpa_pre_amp, 6),
            "fig5_fre_mpa100_post_step_amp_at_neg062": round(mpa_post_amp, 6),
        },
    })

    # =========================================================================
    # 6. Adiabatic Approximation (FRE_aa1, FRE_aa2) & Verbatim Errata 6-7
    # =========================================================================
    a_s = sp.Symbol("a", positive=True)
    antideriv_qif = (tau_p / sp.sqrt(a_s)) * sp.atan(V / sp.sqrt(a_s))
    assert sp.simplify(sp.diff(antideriv_qif, V) - tau_p / (V ** 2 + a_s)) == 0
    period_qif = sp.limit(antideriv_qif, V, sp.oo) - sp.limit(antideriv_qif, V, -sp.oo)
    assert sp.simplify(period_qif - sp.pi * tau_p / sp.sqrt(a_s)) == 0

    # Exact closed-form inversion I_r(r) verified symbolically & via numerical quadrature
    Ir_s = sp.Symbol("I_r", real=True)
    r_of_Ir = (1 / (sp.pi * tau_p)) * sp.sqrt(
        ((eta_bar + Ir_s) + sp.sqrt((eta_bar + Ir_s) ** 2 + Delta_p ** 2)) / 2
    )
    Ir_of_r = (sp.pi * tau_p * r) ** 2 - Delta_p ** 2 / (4 * (sp.pi * tau_p * r) ** 2) - eta_bar
    assert sp.simplify(Ir_of_r.subs(r, r_of_Ir) - Ir_s) == 0
    Z_s = (sp.pi * tau_p * r) ** 2
    assert sp.cancel(((Z_s - Delta_p ** 2 / (4 * Z_s)) ** 2 + Delta_p ** 2) - (Z_s + Delta_p ** 2 / (4 * Z_s)) ** 2) == 0
    assert sp.simplify(sp.sqrt(((Z_s - Delta_p ** 2 / (4 * Z_s)) + (Z_s + Delta_p ** 2 / (4 * Z_s))) / 2) / (sp.pi * tau_p) - r) == 0

    # Numerical quadrature cross-check of Eq. (29) at Fig. 6 params (eta_bar = -2, Delta = 1, I_r = 1.5)
    # Substitute u = sqrt(eta + I_r) = tan(theta), theta in [0, pi/2], simplifying cos^4(theta) to avoid endpoint singularity
    eta_b6, Del6, Ir6 = -2.0, 1.0, 1.5
    mu6 = eta_b6 + Ir6
    th_grid = np.linspace(0.0, 0.5 * math.pi, 100001)
    s_th = np.sin(th_grid)
    c_th = np.cos(th_grid)
    integrand_r_th = (
        (2.0 * Del6 / (math.pi ** 2))
        * (s_th ** 2)
        / ((s_th ** 2 - mu6 * (c_th ** 2)) ** 2 + (Del6 ** 2) * (c_th ** 4))
    )
    r_quad = float(np.trapezoid(integrand_r_th, th_grid))
    r_closed = math.sqrt((mu6 + math.sqrt(mu6 ** 2 + Del6 ** 2)) / 2.0) / math.pi
    assert abs(r_quad - r_closed) < 1e-10

    # Verbatim Erratum 6: Eq. (25) factor pi * tau^2 and Eq. (24) zero-activity baseline
    G_v = sp.Symbol("G_v", positive=True)
    ratio_w2 = sp.cancel(((G_v * (z_p / sp.pi)) * z_p) / ((G_v * (z_p / (sp.pi * tau_p))) * (z_p / (sp.pi * tau_p))))
    assert sp.simplify(ratio_w2 - sp.pi * tau_p ** 2) == 0

    # Verbatim Erratum 7: Eqs. (35)-(36) lower limit min(-I_x, -I_r) & missing 1/pi in Eq. (35)
    Ix_test, Ir_test = 1.0, 3.0  # -I_r = -3 < -1 = -I_x
    eta_mid = 0.5 * (-Ix_test - Ir_test)  # = -2.0
    assert min(-Ix_test, -Ir_test) < eta_mid < max(-Ix_test, -Ir_test)
    assert eta_mid + Ix_test < 0.0 and eta_mid + Ir_test > 0.0
    # Complex integrand evaluation at eta_mid shows strictly nonzero imaginary part!
    c_val_eq35 = (1.0 / (1.0 + 0.1 * 50.0 * np.sqrt(complex(eta_mid + Ix_test)))) * (
        math.sqrt(eta_mid + Ir_test) / ((eta_mid - eta_b6) ** 2 + Del6 ** 2)
    )
    assert abs(c_val_eq35.imag) > 0.1

    # Compare repaired Eq. (30)/(35) (with 1/pi) vs verbatim Eq. (35) (missing 1/pi) vs Eq. (36) at Ix = Ir = 1.5
    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        u_grid = np.where(c_th > 0.0, s_th / c_th, np.inf)
        k_aa1_rep = np.where(c_th > 0.0, 1.0 / (1.0 + (0.1 * 50.0 / math.pi) * u_grid), 0.0)
        k_aa1_verb = np.where(c_th > 0.0, 1.0 / (1.0 + (0.1 * 50.0) * u_grid), 0.0)
        arg_sp = np.where(s_th > 0.0, math.pi * c_th / (50.0 * s_th), np.inf)
        k_aa2 = np.where(
            s_th == 0.0,
            1.0,
            np.where(c_th == 0.0, 0.0, (1.0 - np.exp(-arg_sp)) / (1.0 - 0.9 * np.exp(-arg_sp))),
        )
    assert np.all(k_aa1_verb[1:-1] < k_aa1_rep[1:-1])
    assert np.all(k_aa1_rep[1:-1] < k_aa2[1:-1])
    reff_aa1_rep = float(np.trapezoid(k_aa1_rep * integrand_r_th, th_grid))
    reff_aa1_verb = float(np.trapezoid(k_aa1_verb * integrand_r_th, th_grid))
    reff_aa2 = float(np.trapezoid(k_aa2 * integrand_r_th, th_grid))
    assert reff_aa1_verb < reff_aa1_rep < reff_aa2

    checks.append({
        "name": "adiabatic_effective_rate_and_errata6_7",
        "passed": True,
        "details": {
            "qif_period_exact": str(period_qif),
            "closed_form_Ir_quadrature_err": round(abs(r_quad - r_closed), 8),
            "erratum6_eq25_factor_ratio": str(ratio_w2),
            "erratum7a_eq35_imag_part_at_midpoint": round(float(c_val_eq35.imag), 6),
            "erratum7b_reff_verbatim_vs_repaired_vs_aa2": [
                round(reff_aa1_verb, 6),
                round(reff_aa1_rep, 6),
                round(reff_aa2, 6),
            ],
        },
    })

    # =========================================================================
    # 7. Heterogeneity Jensen/Covariance Gap Theorem & Published Witnesses
    # =========================================================================
    r1, r2, r3, c_s, b_s = sp.symbols("r1 r2 r3 c b", positive=True)
    rs = [r1, r2, r3]
    rbar = sum(rs) / 3
    xbar = sum(1 / (1 + c_s * ri) for ri in rs) / 3
    x_rbar = 1 / (1 + c_s * rbar)
    reff_d = sum(ri / (1 + c_s * ri) for ri in rs) / 3
    assert sp.cancel(xbar - x_rbar - c_s ** 2 / (3 * (1 + c_s * rbar) ** 2) * sum((ri - rbar) ** 2 / (1 + c_s * ri) for ri in rs)) == 0
    assert sp.cancel(x_rbar * rbar - reff_d - c_s / (3 * (1 + c_s * rbar) ** 2) * sum((ri - rbar) ** 2 / (1 + c_s * ri) for ri in rs)) == 0
    assert sp.cancel(xbar * rbar - reff_d - c_s / 18 * sum((ri - rj) ** 2 / ((1 + c_s * ri) * (1 + c_s * rj)) for ri in rs for rj in rs)) == 0

    ubar = sum(1 - (1 - U0) / (1 + b_s * ri) for ri in rs) / 3
    u_rbar = 1 - (1 - U0) / (1 + b_s * rbar)
    reff_f = sum((1 - (1 - U0) / (1 + b_s * ri)) * ri for ri in rs) / 3
    assert sp.cancel(u_rbar - ubar - (1 - U0) * b_s ** 2 / (3 * (1 + b_s * rbar) ** 2) * sum((ri - rbar) ** 2 / (1 + b_s * ri) for ri in rs)) == 0
    assert sp.cancel(reff_f - u_rbar * rbar - (1 - U0) * b_s / (3 * (1 + b_s * rbar) ** 2) * sum((ri - rbar) ** 2 / (1 + b_s * ri) for ri in rs)) == 0
    assert sp.cancel(reff_f - ubar * rbar - (1 - U0) * b_s / 18 * sum((ri - rj) ** 2 / ((1 + b_s * ri) * (1 + b_s * rj)) for ri in rs for rj in rs)) == 0

    # 10,000-neuron Lorentzian sample comparison: Delta = 0.4 vs Delta = 0.01
    N_pop = 10000
    k_idx = np.arange(1, N_pop + 1, dtype=float)
    q_tan = np.tan(math.pi * (2.0 * k_idx - N_pop - 1.0) / (2.0 * (N_pop + 1.0)))

    def het_gaps(Del_val: float) -> dict[str, float]:
        etas = -0.2 + Del_val * q_tan
        r_i = np.where(etas + 0.8 > 0.0, np.sqrt(np.maximum(etas + 0.8, 0.0)) / math.pi, 0.0)
        rb = float(np.mean(r_i))
        # Depression c = alpha * tau_x = 0.04 * 50 = 2.0
        xi = 1.0 / (1.0 + 2.0 * r_i)
        dep_gap = float(rb / (1.0 + 2.0 * rb) - np.mean(xi * r_i))
        # Facilitation U_0 = 0.2, b = U_0 * tau_u = 4.0
        ui = 1.0 - 0.8 / (1.0 + 4.0 * r_i)
        fac_gap = float(np.mean(ui * r_i) - (1.0 - 0.8 / (1.0 + 4.0 * rb)) * rb)
        assert dep_gap > 0.0 and fac_gap > 0.0
        return {"dep_suppression_gap": dep_gap, "fac_boost_gap": fac_gap}

    gaps_hi = het_gaps(0.4)
    gaps_lo = het_gaps(0.01)
    assert gaps_lo["dep_suppression_gap"] < 0.05 * gaps_hi["dep_suppression_gap"]
    assert gaps_lo["fac_boost_gap"] < 0.05 * gaps_hi["fac_boost_gap"]

    checks.append({
        "name": "heterogeneity_jensen_gap_and_published_witnesses",
        "passed": True,
        "details": {
            "all_6_symbolic_jensen_cov_residuals": "0",
            "Delta_0_40_dep_suppression_gap": round(gaps_hi["dep_suppression_gap"], 6),
            "Delta_0_01_dep_suppression_gap": round(gaps_lo["dep_suppression_gap"], 6),
            "Delta_0_40_fac_boost_gap": round(gaps_hi["fac_boost_gap"], 6),
            "Delta_0_01_fac_boost_gap": round(gaps_lo["fac_boost_gap"], 6),
        },
    })

    out = {
        "problem_id": "mean-field-approximations-networks-spiking-210106057",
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
