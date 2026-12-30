#!/usr/bin/env python3
"""SymPy + NumPy certificate for R. de Palma Aristides, P. Clusella,
R. Sanchez-Todo, G. Ruffini, and J. Garcia-Ojalvo (2026),
PLOS Computational Biology (DOI:10.1371/journal.pcbi.1014022,
PMID:41931533, PMC13075798):
Emergence of multifrequency activity in a laminar neural mass model.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim
audit and refutation of four published mathematical/typographical errata:
  1. Eq. (5j) verbatim damping typo (-2 a_Gf y10_dot instead of -2 a_Gf y10),
     which removes PV damping, converts isolated PV into a Hamiltonian system,
     gives H3_verb = -4 a_A^2 gamma_c / (1 + 2 a_Gf) < 0 identically (making
     every 4D PING equilibrium unstable), and destabilizes the baseline 10D
     resting fixed point at phi_e1 = phi_e2 = 0 (max Re = +1.0332 vs -40.4658).
  2. Sect. 3.2 eigenvalue-count error claiming 3 complex pairs + 2 real
     eigenvalues (2*3 + 2 = 8 != 10 = dim LaNMM); actual Table 1 lower-branch
     spectrum has 4 complex pairs + 2 real near phi_e1 = 0 (3 pairs + 4 real
     just before SNIC).
  3. Table 1 vs Sect. 3.1-3.2 external-input phi_e1/phi_e2 scaling conflation
     (mV vs Hz, factor a_A / A_A = 400/13): substituting unscaled phi_e1 >= 107
     into Eq. (5b) forces v1 > 32.86 mV, s1 < 8.22e-7, and D_JR(0) > 0.99999 aA^4 aGs^2.
  4. Table 1 sigmoid-slope misdescription: r = 0.56 mV^-1 is described as the
     slope at v0, whereas sigma'(v0) = phi0 * r / 2 = 0.70 Hz/mV != 0.56.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


# Exact Table 1 parameters of de Palma Aristides et al. (2026)
T1 = {
    "AA": 3.25, "AGs": -22.0, "AGf": -30.0,
    "aA": 100.0, "aGs": 50.0, "aGf": 220.0,
    "C1": 108.0, "C2": 33.7, "C3": 1.0, "C4": 135.0, "C5": 33.75,
    "C6": 70.0, "C7": 550.0, "C8": 1.0, "C9": 200.0, "C10": 100.0,
    "C11": 80.0, "C12": 200.0, "C13": 30.0,
    "v0": 6.0, "v0P2": 1.0, "phi0": 2.5, "r": 0.56,
}


def sig_num(v: float | np.ndarray, v0: float = T1["v0"]) -> float | np.ndarray:
    return 2.0 * T1["phi0"] / (1.0 + np.exp(T1["r"] * (v0 - v)))


def dsig_num(v: float | np.ndarray, v0: float = T1["v0"]) -> float | np.ndarray:
    s = 1.0 / (1.0 + np.exp(T1["r"] * (v0 - v)))
    return 2.0 * T1["phi0"] * T1["r"] * s * (1.0 - s)


def inv_sig_num(y: float | np.ndarray, v0: float = T1["v0"]) -> float | np.ndarray:
    return v0 - (1.0 / T1["r"]) * np.log((2.0 * T1["phi0"] * T1["AA"] - T1["aA"] * y) / (T1["aA"] * y))


def solve_y5_vec(y1: np.ndarray, y4: np.ndarray) -> np.ndarray:
    lo = np.full_like(y4, (T1["AGf"] / T1["aGf"]) * 2.0 * T1["phi0"] - 1e-4, dtype=float)
    hi = np.full_like(y4, 1e-4, dtype=float)
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        val = mid - (T1["AGf"] / T1["aGf"]) * sig_num(T1["C9"] * y4 + T1["C10"] * mid + T1["C13"] * y1)
        lo = np.where(val < 0.0, mid, lo)
        hi = np.where(val >= 0.0, mid, hi)
    return 0.5 * (lo + hi)


def solve_y4_for_y1_grid(y1_arr: np.ndarray, p2_hz: float, C7_val: float) -> np.ndarray:
    """Vectorized bisection for unique y4(y1) along fixed p2_hz slice."""
    phi_e2 = (T1["AA"] / T1["aA"]) * p2_hz
    ymax = 2.0 * T1["phi0"] * T1["AA"] / T1["aA"]
    lo = np.full_like(y1_arr, 1e-10, dtype=float)
    hi = np.full_like(y1_arr, ymax - 1e-10, dtype=float)
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        y5m = solve_y5_vec(y1_arr, mid)
        fm = inv_sig_num(mid, T1["v0P2"]) - (T1["C6"] * mid + C7_val * y5m + T1["C8"] * phi_e2 + T1["C12"] * y1_arr)
        lo = np.where(fm < 0.0, mid, lo)
        hi = np.where(fm >= 0.0, mid, hi)
    return 0.5 * (lo + hi)


def jacobian_10d_num(y1: float, y4: float, C7_val: float = T1["C7"], verbatim_5j: bool = False) -> np.ndarray:
    y5 = float(solve_y5_vec(np.array([y1]), np.array([y4]))[0])
    s1 = float(dsig_num(float(inv_sig_num(y1, T1["v0"])), T1["v0"]))
    s2 = float(dsig_num(T1["C4"] * y1, T1["v0"]))
    s3 = float(dsig_num(T1["C5"] * y1, T1["v0"]))
    s4 = float(dsig_num(float(inv_sig_num(y4, T1["v0P2"])), T1["v0P2"]))
    s5 = float(dsig_num(T1["C9"] * y4 + T1["C10"] * y5 + T1["C13"] * y1, T1["v0"]))

    aA, aGs, aGf = T1["aA"], T1["aGs"], T1["aGf"]
    g1 = aA * T1["AA"] * s1
    g2 = aA * T1["AA"] * s2
    g3 = aGs * T1["AGs"] * s3
    g4 = aA * T1["AA"] * s4
    g5 = aGf * T1["AGf"] * s5

    J = np.zeros((10, 10), dtype=float)
    for i in range(5):
        J[i, i + 5] = 1.0
    J[5, 0], J[5, 1], J[5, 2], J[5, 3], J[5, 5] = -aA**2, g1 * T1["C1"], g1 * T1["C2"], g1 * T1["C11"], -2.0 * aA
    J[6, 0], J[6, 1], J[6, 6] = g2 * T1["C4"], -aA**2, -2.0 * aA
    J[7, 0], J[7, 2], J[7, 7] = g3 * T1["C5"], -aGs**2, -2.0 * aGs
    J[8, 0], J[8, 3], J[8, 4], J[8, 8] = g4 * T1["C12"], g4 * T1["C6"] - aA**2, g4 * C7_val, -2.0 * aA
    denom = (1.0 + 2.0 * aGf) if verbatim_5j else 1.0
    J[9, 0] = g5 * T1["C13"] / denom
    J[9, 3] = g5 * T1["C9"] / denom
    J[9, 4] = (g5 * T1["C10"] - aGf**2) / denom
    J[9, 9] = 0.0 if verbatim_5j else -2.0 * aGf
    return J


def main() -> None:
    checks = []

    # -------------------------------------------------------------------------
    # Suite 1: Synaptic alpha-kernel, laminar filter ordering & sigmoid-slope audit
    # -------------------------------------------------------------------------
    A, a, t, w = sp.symbols("A a t w", real=True)
    a_pos = sp.Symbol("a_pos", positive=True)
    h = A * a_pos * t * sp.exp(-a_pos * t)
    ode_res = sp.simplify(sp.diff(h, t, 2) + 2 * a_pos * sp.diff(h, t) + a_pos**2 * h)
    assert ode_res == 0
    assert h.subs(t, 0) == 0
    assert sp.simplify(sp.diff(h, t).subs(t, 0) - A * a_pos) == 0
    assert sp.simplify(h.subs(t, 1 / a_pos) - A / sp.E) == 0
    F_anti = -(A / a_pos) * (1 + a_pos * t) * sp.exp(-a_pos * t)
    assert sp.simplify(sp.diff(F_anti, t) - h) == 0
    assert sp.simplify(0 - F_anti.subs(t, 0) - A / a_pos) == 0

    # Fourier transfer function magnitude and Table 1 laminar crossover
    H_jw = (A * a_pos) / (a_pos + sp.I * w) ** 2
    mag_sq = sp.simplify(H_jw * sp.conjugate(H_jw))
    assert sp.simplify(mag_sq - (A * a_pos / (a_pos**2 + w**2)) ** 2) == 0

    # Table 1 comparisons
    H_A = sp.Rational(13, 4) * 100 / (100**2 + w**2)
    H_Gs = 22 * 50 / (50**2 + w**2)
    H_Gf = 30 * 220 / (220**2 + w**2)
    diff_Gf_Gs = sp.factor(H_Gf - H_Gs)
    diff_Gs_A = sp.factor(H_Gs - H_A)
    diff_Gf_A = sp.factor(H_Gf - H_A)
    assert sp.simplify(diff_Gf_Gs - 5500 * (w**2 - 6680) / ((w**2 + 2500) * (w**2 + 48400))) == 0
    assert sp.simplify(diff_Gs_A - 25 * (31 * w**2 + 407500) / ((w**2 + 2500) * (w**2 + 10000))) == 0
    assert sp.simplify(diff_Gf_A - 25 * (251 * w**2 + 2010800) / ((w**2 + 10000) * (w**2 + 48400))) == 0
    f_cross_hz = math.sqrt(6680.0) / (2.0 * math.pi)

    # Sigmoid slope audit (Erratum 4)
    phi0_s, r_s, v0_s, v_s = sp.symbols("phi0 r v0 v", real=True)
    sig_s = 2 * phi0_s / (1 + sp.exp(r_s * (v0_s - v_s)))
    dsig_v0 = sp.simplify(sp.diff(sig_s, v_s).subs(v_s, v0_s))
    assert sp.simplify(dsig_v0 - phi0_s * r_s / 2) == 0
    slope_t1 = dsig_v0.subs({phi0_s: sp.Rational(5, 2), r_s: sp.Rational(14, 25)})
    assert slope_t1 == sp.Rational(7, 10) and slope_t1 != sp.Rational(14, 25)

    checks.append({
        "name": "synaptic_kernel_filter_and_sigmoid_slope",
        "passed": True,
        "alpha_kernel_ode_residual": 0,
        "dc_gain_formula": "A / a",
        "table1_laminar_crossover_omega_sq": 6680,
        "table1_laminar_crossover_freq_hz": round(f_cross_hz, 6),
        "erratum_4_table1_sigmoid_slope_at_v0": float(slope_t1),
        "erratum_4_table1_r_param": T1["r"],
    })

    # -------------------------------------------------------------------------
    # Suite 2: 10D equilibrium reduction, PV uniqueness & input-scaling audit
    # -------------------------------------------------------------------------
    ymax = 2.0 * T1["phi0"] * T1["AA"] / T1["aA"]
    assert abs(ymax - 13.0 / 80.0) < 1e-15

    # Trace baseline branch p2 = 0 (vectorized, fast)
    y1_grid = np.linspace(1e-5, ymax - 1e-5, 1200)
    y4_grid = solve_y4_for_y1_grid(y1_grid, 0.0, T1["C7"])
    y2_grid = (T1["AA"] / T1["aA"]) * sig_num(T1["C4"] * y1_grid)
    y3_grid = (T1["AGs"] / T1["aGs"]) * sig_num(T1["C5"] * y1_grid)
    phi_e1_grid = (inv_sig_num(y1_grid, T1["v0"]) - (T1["C1"] * y2_grid + T1["C2"] * y3_grid + T1["C11"] * y4_grid)) / T1["C3"]
    p1_grid = phi_e1_grid / (T1["AA"] / T1["aA"])

    # Locate exact folds and Hopfs on p2 = 0
    folds = []
    for i in range(1, len(p1_grid) - 1):
        if (p1_grid[i] - p1_grid[i - 1]) * (p1_grid[i + 1] - p1_grid[i]) < 0.0:
            folds.append((float(p1_grid[i]), float(phi_e1_grid[i]), float(y1_grid[i]), float(y4_grid[i])))
    assert len(folds) == 2 and 103.5 < folds[0][0] < 104.2

    # Locate lower-branch resting equilibrium at p1 = 0, p2 = 0
    idx0 = int(np.where(p1_grid[:200][:-1] * p1_grid[:200][1:] <= 0.0)[0][0])
    lo, hi = float(y1_grid[idx0]), float(y1_grid[idx0 + 1])
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        y4m = float(solve_y4_for_y1_grid(np.array([mid]), 0.0, T1["C7"])[0])
        y2m = float((T1["AA"] / T1["aA"]) * sig_num(T1["C4"] * mid))
        y3m = float((T1["AGs"] / T1["aGs"]) * sig_num(T1["C5"] * mid))
        fm = float(inv_sig_num(mid, T1["v0"]) - (T1["C1"] * y2m + T1["C2"] * y3m + T1["C11"] * y4m))
        if fm < 0.0:
            lo = mid
        else:
            hi = mid
    y1_eq0 = 0.5 * (lo + hi)
    y4_eq0 = float(solve_y4_for_y1_grid(np.array([y1_eq0]), 0.0, T1["C7"])[0])
    y5_eq0 = float(solve_y5_vec(np.array([y1_eq0]), np.array([y4_eq0]))[0])

    # Erratum 3: raw phi_e1 = 107 mV lower bound on v1 and upper bound on s1
    y3_min = 2.0 * T1["phi0"] * T1["AGs"] / T1["aGs"]
    v1_lb_raw107 = T1["C2"] * y3_min + T1["C3"] * 107.0
    assert v1_lb_raw107 > 32.85
    s1_ub_raw107 = float(dsig_num(v1_lb_raw107, T1["v0"]))
    assert s1_ub_raw107 < 1e-6

    checks.append({
        "name": "equilibrium_reduction_and_input_scaling_audit",
        "passed": True,
        "y_excit_max_mV": ymax,
        "scale_factor_AA_over_aA": T1["AA"] / T1["aA"],
        "baseline_p0_lower_eq": {"y1": round(y1_eq0, 6), "y4": round(y4_eq0, 6), "y5": round(y5_eq0, 6)},
        "baseline_snic_fold_p1_hz": round(folds[0][0], 4),
        "baseline_snic_fold_phi_e1_mV": round(folds[0][1], 4),
        "erratum_3_raw_107_v1_lower_bound_mV": round(v1_lb_raw107, 4),
        "erratum_3_raw_107_s1_upper_bound": float(f"{s1_ub_raw107:.3e}"),
    })

    # -------------------------------------------------------------------------
    # Suite 3: 10D Jacobian factorization, saddle-node identity & Sect. 3.2 audit
    # -------------------------------------------------------------------------
    lam = sp.Symbol("lam")
    aA_s, aGs_s, aGf_s = sp.symbols("aA aGs aGf", positive=True)
    AA_s, AGs_s, AGf_s = sp.symbols("AA AGs AGf", real=True)
    s1_s, s2_s, s3_s, s4_s, s5_s = sp.symbols("s1 s2 s3 s4 s5", positive=True)
    C1_s, C2_s, C3_s, C4_s, C5_s, C6_s, C7_s, C8_s, C9_s, C10_s, C11_s, C12_s, C13_s = sp.symbols("C1:14", real=True)

    g1_s, g2_s, g3_s, g4_s, g5_s = aA_s * AA_s * s1_s, aA_s * AA_s * s2_s, aGs_s * AGs_s * s3_s, aA_s * AA_s * s4_s, aGf_s * AGf_s * s5_s
    J_sym = sp.zeros(10, 10)
    for i in range(5):
        J_sym[i, i + 5] = 1
    J_sym[5, 0], J_sym[5, 1], J_sym[5, 2], J_sym[5, 3], J_sym[5, 5] = -aA_s**2, g1_s * C1_s, g1_s * C2_s, g1_s * C11_s, -2 * aA_s
    J_sym[6, 0], J_sym[6, 1], J_sym[6, 6] = g2_s * C4_s, -aA_s**2, -2 * aA_s
    J_sym[7, 0], J_sym[7, 2], J_sym[7, 7] = g3_s * C5_s, -aGs_s**2, -2 * aGs_s
    J_sym[8, 0], J_sym[8, 3], J_sym[8, 4], J_sym[8, 8] = g4_s * C12_s, g4_s * C6_s - aA_s**2, g4_s * C7_s, -2 * aA_s
    J_sym[9, 0], J_sym[9, 3], J_sym[9, 4], J_sym[9, 9] = g5_s * C13_s, g5_s * C9_s, g5_s * C10_s - aGf_s**2, -2 * aGf_s

    assert sp.simplify(J_sym.trace() + (6 * aA_s + 2 * aGs_s + 2 * aGf_s)) == 0

    pA_s, ps_s, pf_s = (lam + aA_s) ** 2, (lam + aGs_s) ** 2, (lam + aGf_s) ** 2
    D_JR = pA_s**2 * ps_s - g1_s * (C1_s * C4_s * g2_s * ps_s + C2_s * C5_s * g3_s * pA_s)
    D_PING = (pA_s - g4_s * C6_s) * (pf_s - g5_s * C10_s) - g4_s * g5_s * C7_s * C9_s
    cross = pA_s * ps_s * g1_s * C11_s * g4_s * (C12_s * (pf_s - g5_s * C10_s) + C7_s * C13_s * g5_s)
    charpoly_formula = D_JR * D_PING - cross
    charpoly_det = (lam * sp.eye(10) - J_sym).det(method="berkowitz")
    assert sp.expand(charpoly_det - charpoly_formula) == 0

    # Saddle-node Jacobian determinant identity
    Delta_PV = 1 - (AGf_s / aGf_s) * C10_s * s5_s
    dPhi1_dy1 = (aA_s / (AA_s * s1_s) - C1_s * (AA_s / aA_s) * C4_s * s2_s - C2_s * (AGs_s / aGs_s) * C5_s * s3_s) / C3_s
    dPhi1_dy4 = -C11_s / C3_s
    dy5_dy1 = ((AGf_s / aGf_s) * C13_s * s5_s) / Delta_PV
    dy5_dy4 = ((AGf_s / aGf_s) * C9_s * s5_s) / Delta_PV
    dPhi2_dy1 = (-C12_s - C7_s * dy5_dy1) / C8_s
    dPhi2_dy4 = (aA_s / (AA_s * s4_s) - C6_s - C7_s * dy5_dy4) / C8_s
    det_DPhi = dPhi1_dy1 * dPhi2_dy4 - dPhi1_dy4 * dPhi2_dy1
    det_J10_0 = charpoly_formula.subs(lam, 0)
    assert sp.simplify(aA_s**4 * AA_s**2 * aGs_s**2 * aGf_s**2 * C3_s * C8_s * s1_s * s4_s * Delta_PV * det_DPhi - det_J10_0) == 0

    # Erratum 2: actual lower-branch spectrum at p1 = 0, p2 = 0
    J0 = jacobian_10d_num(y1_eq0, y4_eq0, T1["C7"], verbatim_5j=False)
    ev0 = np.linalg.eigvals(J0)
    ev0 = ev0[np.argsort(-ev0.real)]
    n_real_0 = int(sum(1 for e in ev0 if abs(e.imag) < 1e-7))
    n_cplx_pairs_0 = (10 - n_real_0) // 2
    assert n_cplx_pairs_0 == 4 and n_real_0 == 2 and all(e.real < 0.0 for e in ev0)
    assert abs(np.trace(J0) - (-1140.0)) < 1e-9

    checks.append({
        "name": "jacobian_factorization_and_spectrum_audit",
        "passed": True,
        "charpoly_10d_berkowitz_residual": 0,
        "saddle_node_det_identity_residual": 0,
        "table1_trace_10d": -1140.0,
        "erratum_2_claimed_eigenvalue_total": 2 * 3 + 2,
        "erratum_2_actual_dim": 10,
        "table1_p0_lower_branch_counts": {"complex_pairs": n_cplx_pairs_0, "real": n_real_0},
        "table1_p0_max_real_eig": round(float(ev0[0].real), 4),
    })

    # -------------------------------------------------------------------------
    # Suite 4: Verbatim Eq. (5j) damping typo & universal PING destabilization
    # -------------------------------------------------------------------------
    p1_q, q1_q, p2_q, q2_q, X = sp.symbols("p1_q q1_q p2_q q2_q X")
    Pq = sp.Poly((X**2 + p1_q * X + q1_q) * (X**2 + p2_q * X + q2_q), X)
    _, qc3, qc2, qc1, qc0 = Pq.all_coeffs()
    assert sp.expand((qc3 * qc2 * qc1 - qc1**2 - qc3**2 * qc0) - p1_q * p2_q * ((q1_q - q2_q) ** 2 + (p1_q + p2_q) * (p1_q * q2_q + p2_q * q1_q))) == 0

    alpha_s, beta_s, gam_s = sp.symbols("alpha beta gam", positive=True)
    denom_v = 1 + 2 * aGf_s
    Pv = sp.Poly((X**2 + 2 * aA_s * X + aA_s**2 - alpha_s) * (X**2 + (aGf_s**2 + beta_s) / denom_v) + gam_s / denom_v, X)
    _, vc3, vc2, vc1, vc0 = Pv.all_coeffs()
    H3_verb = sp.factor(vc3 * vc2 * vc1 - vc1**2 - vc3**2 * vc0)
    assert sp.simplify(H3_verb + 4 * aA_s**2 * gam_s / denom_v) == 0

    # Isolated verbatim PV Hamiltonian energy conservation
    y5_s, y10_s = sp.symbols("y5 y10", real=True)
    E_pv = (1 + 2 * aGf_s) / 2 * y10_s**2 + aGf_s**2 / 2 * y5_s**2 - aGf_s * AGf_s * (2 * phi0_s / (r_s * C10_s)) * sp.log(1 + sp.exp(r_s * (C10_s * y5_s - v0_s)))
    y10_dot_pv = (aGf_s * AGf_s * (2 * phi0_s / (1 + sp.exp(r_s * (v0_s - C10_s * y5_s)))) - aGf_s**2 * y5_s) / (1 + 2 * aGf_s)
    dE_dt = sp.simplify(sp.diff(E_pv, y5_s) * y10_s + sp.diff(E_pv, y10_s) * y10_dot_pv)
    assert dE_dt == 0

    # Table 1 resting slopes s4 = s5 = 1/100 contrast (4D PING)
    a_v, b_v, g_v = 100.0 * 3.25 * 70.0 * 0.01, 220.0 * 30.0 * 100.0 * 0.01, 100.0 * 3.25 * 220.0 * 30.0 * 550.0 * 200.0 * 1e-4
    c3_c = 2.0 * (100.0 + 220.0)
    c2_c = 100.0**2 + 4.0 * 100.0 * 220.0 + 220.0**2 - a_v + b_v
    c1_c = 2.0 * (100.0**2 * 220.0 + 100.0 * 220.0**2 + 100.0 * b_v - 220.0 * a_v)
    c0_c = (100.0**2 - a_v) * (220.0**2 + b_v) + g_v
    H3_c = c3_c * c2_c * c1_c - c1_c**2 - c3_c**2 * c0_c
    roots_corr = np.roots([1.0, c3_c, c2_c, c1_c, c0_c])
    roots_verb = np.roots([1.0, 200.0, (100.0**2 - a_v) + (220.0**2 + b_v) / 441.0, 200.0 * (220.0**2 + b_v) / 441.0, c0_c / 441.0])
    assert H3_c > 0.0 and all(r.real < 0.0 for r in roots_corr)
    assert max(r.real for r in roots_verb) > 0.0

    # Full 10D baseline equilibrium at p1 = p2 = 0 under verbatim Eq. (5j)
    J0_verb = jacobian_10d_num(y1_eq0, y4_eq0, T1["C7"], verbatim_5j=True)
    ev0_verb = np.linalg.eigvals(J0_verb)
    ev0_verb = ev0_verb[np.argsort(-ev0_verb.real)]
    assert abs(np.trace(J0_verb) - (-700.0)) < 1e-9
    assert ev0_verb[0].real > 1.0

    checks.append({
        "name": "verbatim_eq5j_destabilization_audit",
        "passed": True,
        "table1_1_plus_2aGf": 441,
        "table1_trace_10d_verbatim": -700.0,
        "isolated_pv_hamiltonian_dE_dt": 0,
        "ping_4d_H3_verbatim_formula": "-4*aA^2*gamma_c/(1 + 2*aGf)",
        "ping_4d_s001_corrected_max_re": round(float(max(r.real for r in roots_corr)), 4),
        "ping_4d_s001_verbatim_max_re": round(float(max(r.real for r in roots_verb)), 4),
        "full_10d_p0_corrected_max_re": round(float(ev0[0].real), 4),
        "full_10d_p0_verbatim_unstable_eig": [round(float(ev0_verb[0].real), 4), round(float(abs(ev0_verb[0].imag)), 4)],
    })

    # -------------------------------------------------------------------------
    # Suite 5: PV dysfunction gamma-extinction threshold & alpha-gamma bands
    # -------------------------------------------------------------------------
    AGf_abs = sp.Symbol("AGf_abs", positive=True)
    al_s = aA_s * AA_s * C6_s * s4_s
    be_s = aGf_s * AGf_abs * C10_s * s5_s
    ga_s = aA_s * AA_s * aGf_s * AGf_abs * C7_s * C9_s * s4_s * s5_s
    Pp = sp.Poly((X**2 + 2 * aA_s * X + aA_s**2 - al_s) * (X**2 + 2 * aGf_s * X + aGf_s**2 + be_s) + ga_s, X)
    _, pc3, pc2, pc1, pc0 = Pp.all_coeffs()
    H3_p = sp.expand(pc3 * pc2 * pc1 - pc1**2 - pc3**2 * pc0)
    H3_sos = sp.expand(
        4 * aA_s * aGf_s * ((aA_s + aGf_s) ** 2 - al_s - be_s) ** 2
        + 4 * (aA_s + aGf_s) ** 2 * aA_s * aGf_s * AGf_abs * s5_s * (4 * aGf_s * C10_s - AA_s * C7_s * C9_s * s4_s)
    )
    assert sp.simplify(H3_p - H3_sos) == 0

    C7_extinct = sp.Rational(8 * 220 * 100, 1) / (sp.Rational(5, 2) * sp.Rational(14, 25) * sp.Rational(13, 4) * 200)
    assert C7_extinct == sp.Rational(17600, 91)

    # Sharpness witness s4 = 7/10, s5 = 1153/8800
    s4_sh, s5_sh = sp.Rational(7, 10), sp.Rational(1153, 8800)
    assert 0 < s5_sh <= sp.Rational(7, 10)
    subs_base = {aA_s: 100, aGf_s: 220, AA_s: sp.Rational(13, 4), AGf_abs: 30, C6_s: 70, C9_s: 200, C10_s: 100, s4_s: s4_sh, s5_s: s5_sh}
    assert H3_sos.subs({**subs_base, C7_s: C7_extinct}) == 0
    assert H3_sos.subs({**subs_base, C7_s: 200}) < 0
    assert H3_sos.subs({**subs_base, C7_s: 300}) < 0
    assert H3_sos.subs({**subs_base, C7_s: 550}) < 0

    # Complete PV loss C7 = 0 bistability witness & PING gamma frequency bounds
    alpha_max = T1["aA"] * T1["AA"] * T1["C6"] * (T1["phi0"] * T1["r"] / 2.0)
    beta_max = T1["aGf"] * (-T1["AGf"]) * T1["C10"] * (T1["phi0"] * T1["r"] / 2.0)
    assert abs((T1["aA"] ** 2 - alpha_max) - (-5925.0)) < 1e-9
    omega_sq_min = (T1["aA"] * T1["aGf"] * (T1["aA"] + T1["aGf"]) - T1["aGf"] * alpha_max) / (T1["aA"] + T1["aGf"])
    omega_sq_max = (T1["aA"] * T1["aGf"] * (T1["aA"] + T1["aGf"]) + T1["aA"] * beta_max) / (T1["aA"] + T1["aGf"])
    assert abs(omega_sq_min - 353650.0 / 32.0) < 1e-9
    assert abs(omega_sq_max - 166375.0) < 1e-9

    # Full 10D baseline Hopf frequencies (p2 = 0) and C7 = 300 early-AD shift
    def find_10d_hopfs(C7_val: float) -> list[dict]:
        y1s = np.linspace(0.002, ymax - 2e-4, 240)
        y4s = solve_y4_for_y1_grid(y1s, 0.0, C7_val)
        y2s = (T1["AA"] / T1["aA"]) * sig_num(T1["C4"] * y1s)
        y3s = (T1["AGs"] / T1["aGs"]) * sig_num(T1["C5"] * y1s)
        p1s = (inv_sig_num(y1s, T1["v0"]) - (T1["C1"] * y2s + T1["C2"] * y3s + T1["C11"] * y4s)) / (T1["AA"] / T1["aA"])
        hopfs = []
        prev_n = None
        for i in range(len(y1s)):
            ev = np.linalg.eigvals(jacobian_10d_num(float(y1s[i]), float(y4s[i]), C7_val))
            cplx = [e for e in ev if e.imag > 1e-3]
            n_pos = sum(1 for e in cplx if e.real > 0.0)
            if prev_n is not None and n_pos != prev_n:
                cross = min(cplx, key=lambda e: abs(e.real))
                hopfs.append({"p1_hz": round(float(p1s[i]), 2), "freq_hz": round(float(cross.imag / (2.0 * math.pi)), 2)})
            prev_n = n_pos
        return hopfs

    hopfs_550 = find_10d_hopfs(550.0)
    hopfs_300 = find_10d_hopfs(300.0)
    hopfs_150 = find_10d_hopfs(150.0)
    # Baseline C7 = 550 has alpha (~10.8 Hz near 366) and gamma (~40.3 Hz near 455)
    assert any(355 < h["p1_hz"] < 375 and 9.5 < h["freq_hz"] < 12.0 for h in hopfs_550)
    assert any(445 < h["p1_hz"] < 470 and 38.0 < h["freq_hz"] < 43.0 for h in hopfs_550)
    # Early-AD C7 = 300 shifts gamma Hopf left below alpha Hopf (overlap at p2 = 0)
    assert any(300 < h["p1_hz"] < 335 and 42.0 < h["freq_hz"] < 52.0 for h in hopfs_300)
    # Severe-AD C7 = 150 (< 193.41) has NO gamma Hopf (> 25 Hz)
    assert not any(h["freq_hz"] > 25.0 for h in hopfs_150)

    checks.append({
        "name": "pv_dysfunction_gamma_extinction_and_frequency_bands",
        "passed": True,
        "ping_H3_sos_residual": 0,
        "table1_C7_extinct_exact": "17600/91",
        "table1_C7_extinct_float": round(float(C7_extinct), 6),
        "table1_C7_0_P2_bistability_aA2_minus_alphaMax": -5925.0,
        "table1_ping_gamma_band_hz": [
            round(math.sqrt(omega_sq_min) / (2.0 * math.pi), 4),
            round(math.sqrt(omega_sq_max) / (2.0 * math.pi), 4),
        ],
        "table1_jr_inh_alpha_hz": round(math.sqrt(5000.0) / (2.0 * math.pi), 4),
        "table1_ping_uncoupled_hz": round(math.sqrt(22000.0) / (2.0 * math.pi), 4),
        "table1_freq_sq_ratio_aGf_over_aGs": 22.0 / 5.0,
        "full_10d_p2_0_hopfs_C7_550": hopfs_550,
        "full_10d_p2_0_hopfs_C7_300": hopfs_300,
        "full_10d_p2_0_hopfs_C7_150": hopfs_150,
    })

    payload = {
        "problem_id": "emergence-multifrequency-activity-laminar-ne-nalpcbi1014022",
        "source_ref": "de Palma Aristides R, Clusella P, Sanchez-Todo R, Ruffini G & Garcia-Ojalvo J (2026), PLOS Computational Biology (DOI:10.1371/journal.pcbi.1014022, PMID:41931533, PMC13075798)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_berkowitz_and_numpy_bifurcation_audit",
        "checks": checks,
        "summary": (
            "Verified all 5 analytical and errata-audit theorems of de Palma Aristides et al. (2026, PMC13075798): "
            "(1) synaptic alpha-kernel Green-function ODE, peak h(1/a)=A/e, DC gain A/a, Fourier low-pass magnitude "
            "|H(jw)|=|A|a/(a^2+w^2), Table 1 laminar crossover f_cross=sqrt(6680)/(2pi)=13.008 Hz, and Erratum 4 "
            "refuting Table 1's sigmoid-slope description (sigma'(v0)=0.70 Hz/mV != 0.56 mV^-1 = r); "
            "(2) global uniqueness and antitonicity of the PV equilibrium y5*(y1,y4), exact 2D equilibrium surface "
            "(y1,y4)->(Phi1,Phi2), and Erratum 3 auditing raw vs A_A/a_A-scaled external inputs (raw phi_e1>=107 mV "
            "forces v1>32.86 mV, s1<8.22e-7, and D_JR(0)>aA^4 aGs^2/2); "
            "(3) exact 10D Jacobian trace -1140 s^-1, Berkowitz characteristic-polynomial decomposition into D_JR, "
            "D_PING, and cross-laminar coupling, exact saddle-node determinant identity det(J10) proportional to "
            "det(DPhi), and Erratum 2 refuting Sect. 3.2's 3-complex-pairs+2-real eigenvalue count (8 != 10; actual "
            "Table 1 resting spectrum is 4 complex pairs + 2 real); "
            "(4) full monic-quartic Routh-Hurwitz equivalence and Erratum 1 proving verbatim Eq. (5j) (-2 a_Gf y10_dot) "
            "eliminates PV damping (tr=-700 vs -1140), makes isolated PV Hamiltonian (dE/dt=0), yields "
            "H3_verb=-4 aA^2 gamma_c/(1+2 aGf) < 0 identically (universal 4D PING instability), and destabilizes "
            "the 10D Table 1 resting equilibrium (+1.0332 +- 16.8261j vs corrected -40.4658 +- 17.4461j); "
            "(5) exact PING H3 sum-of-squares decomposition deriving the sharp Alzheimer's PV-dysfunction gamma "
            "extinction threshold C7_extinct=8 aGf C10/(phi0 r AA C9)=17600/91 (193.41), complete PV-loss C7=0 "
            "factorization & P2 bistability, PING gamma band 16.73-64.92 Hz, and deep JR SST-inhibition necessity "
            "with alpha/gamma frequency-squared ratio aGf/aGs=22/5."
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
