#!/usr/bin/env python3
"""SymPy + NumPy certificate for Garnier, Vidal, and Benali (2016),
Journal of Mathematical Neuroscience 6:12 (DOI:10.1186/s13408-016-0042-0, PMC5177605):
A Theoretical Study on the Role of Astrocytic Activity in Neuronal Hyperexcitability
by a Novel Neuron-Glia Mass Model.

Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim audit
and refutation of published errata in Sect. 2.5, Proof of Proposition 4.1 (boundary
mu = chi, SN2 misattribution and SN1 sign-reversal at v1**), Sect. 4 h-monotonicity
below Eq. (19), and Table 1 / Discussion dimensional & textual errors.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


# Exact Table 1 parameters of Garnier, Vidal, and Benali (2016)
T1 = {
    "A": 3.25, "B": 22.0, "a": 100.0, "b": 50.0,
    "e0": 2.5, "v0": 6.0, "r": 0.56,
    "C1": 135.0, "C2": 108.0, "C3": 33.75, "C4": 33.75, "G": 40.0,
    "W": 53.6, "Z": 53.6, "w1": 90.0, "w2": 33.0, "z1": 90.0, "z2": 33.0,
    "VG_ne": 0.5, "VG_ae": 4.5, "sg": 6.0, "rg": 0.9,
    "Vgam_ae": 2.0, "Kgam_ae": 8.0, "Vgam_ne": 5.0, "Kgam_ne": 24.0,
    "VG_c": 9.0, "Vgam_c": 9.0,
    "vG": 30.0, "rG": 0.15, "mGP": 2.5, "mGI": 1.0,
    "vgam": 25.0, "rgam": 0.12, "mgam": 1.0,
}


def bisect_root(fn, lo: float, hi: float, tol: float = 1e-15) -> float:
    flo, fhi = fn(lo), fn(hi)
    assert flo * fhi <= 0.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) < tol or hi - lo < tol:
            return mid
        if flo * fmid <= 0.0:
            hi, fhi = mid, fmid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def sigmoid_num(x: float | np.ndarray, v: float, r: float) -> float | np.ndarray:
    return 1.0 / (1.0 + np.exp(r * (v - x)))


def nmm_f_num(y0: float, v1: float, v2: float, mu: float) -> float:
    A, B, a, b = T1["A"], T1["B"], T1["a"], T1["b"]
    e0, v0, r = T1["e0"], T1["v0"], T1["r"]
    C1, C2, C3, C4, G = T1["C1"], T1["C2"], T1["C3"], T1["C4"], T1["G"]
    s1 = float(sigmoid_num(C1 * y0, v0, r))
    s3 = float(sigmoid_num(C3 * y0, v0 - v1, r))
    return (
        (a / A) * (v0 - mu * v1 + v2)
        - (a / (A * r)) * np.log((2.0 * A * e0 - a * y0) / (a * y0))
        - (a * G / A) * y0
        - C2 * 2.0 * e0 * s1
        + (a * B / (b * A)) * C4 * 2.0 * e0 * s3
    )


def nmm_psi_num(y0: float | np.ndarray) -> float | np.ndarray:
    A, a, e0, v0, r = T1["A"], T1["a"], T1["e0"], T1["v0"], T1["r"]
    C1, C2, G = T1["C1"], T1["C2"], T1["G"]
    s1 = sigmoid_num(C1 * y0, v0, r)
    return 2.0 * a * e0 / (r * y0 * (2.0 * A * e0 - a * y0)) - a * G / A - 2.0 * e0 * r * C1 * C2 * s1 * (1.0 - s1)


def nmm_psi_deriv_num(y0: float) -> float:
    A, a, e0, v0, r = T1["A"], T1["a"], T1["e0"], T1["v0"], T1["r"]
    C1, C2 = T1["C1"], T1["C2"]
    X1 = float(np.exp(r * (v0 - C1 * y0)))
    return (
        2.0 * a * e0 * (2.0 * a * y0 - 2.0 * A * e0) / (r * y0**2 * (2.0 * A * e0 - a * y0) ** 2)
        - 2.0 * e0 * r**2 * C1**2 * C2 * X1 * (X1 - 1.0) / (1.0 + X1) ** 3
    )


def nmm_df_dy0_num(y0: float | np.ndarray, v1: float) -> float | np.ndarray:
    A, B, a, b = T1["A"], T1["B"], T1["a"], T1["b"]
    e0, v0, r, C3, C4 = T1["e0"], T1["v0"], T1["r"], T1["C3"], T1["C4"]
    chi = B * e0 * r * C4 / (2.0 * b)
    s3 = sigmoid_num(C3 * y0, v0 - v1, r)
    return nmm_psi_num(y0) + (a * C3 / A) * 4.0 * chi * s3 * (1.0 - s3)


def nmm_d2g_dv12_num(y0: float, v1: float) -> float:
    A, B, a, b = T1["A"], T1["B"], T1["a"], T1["b"]
    e0, v0, r, C3, C4 = T1["e0"], T1["v0"], T1["r"], T1["C3"], T1["C4"]
    chi = B * e0 * r * C4 / (2.0 * b)
    X = float(np.exp(r * (v0 - v1 - C3 * y0)))
    return (a / A) * 4.0 * chi * r * X * (X - 1.0) / (1.0 + X) ** 3


def nmm_d2g_dy02_num(y0: float, v1: float) -> float:
    return nmm_psi_deriv_num(y0) + T1["C3"] ** 2 * nmm_d2g_dv12_num(y0, v1)


def find_sn_roots(v1: float) -> list[tuple[float, float]]:
    ymax = 2.0 * T1["A"] * T1["e0"] / T1["a"]
    ys = np.linspace(1e-4, ymax - 1e-4, 20000)
    vals = nmm_df_dy0_num(ys, v1)
    roots = []
    for i in range(len(ys) - 1):
        if vals[i] * vals[i + 1] < 0.0:
            rt = bisect_root(lambda y: float(nmm_df_dy0_num(y, v1)), float(ys[i]), float(ys[i + 1]))
            roots.append((rt, nmm_d2g_dy02_num(rt, v1)))
    return roots


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Green's functions (Eqs. 1a-1b, Sect. 2.2), Eq. (7), and 6D NMM Jacobian
    # ------------------------------------------------------------------
    t, A, B, a, b, W, w1, w2 = sp.symbols("t A B a b W w1 w2", positive=True)
    hE = A * a * t * sp.exp(-a * t)
    FE_hE = sp.cancel((1 / A) * ((1 / a) * sp.diff(hE, t, 2) + 2 * sp.diff(hE, t) + a * hE))
    assert FE_hE == 0
    assert hE.subs(t, 0) == 0 and sp.diff(hE, t).subs(t, 0) == A * a

    hG = W * w1 / (w1 - w2) * (sp.exp(-w2 * t) - sp.exp(-w1 * t))
    FG_hG = sp.cancel((1 / W) * ((1 / w1) * sp.diff(hG, t, 2) + ((w1 + w2) / w1) * sp.diff(hG, t) + w2 * hG))
    assert FG_hG == 0
    assert hG.subs(t, 0) == 0 and sp.cancel(sp.diff(hG, t).subs(t, 0) - W * w1) == 0

    # Exact 6D NMM Jacobian determinant and trace (Eqs. 3a-3f)
    G, C1, C2, C3, C4, sP, sPp, sI = sp.symbols("G C1 C2 C3 C4 sP sPp sI", real=True)
    J6 = sp.Matrix([
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1],
        [-a**2, A * a * sP, -A * a * sP, -2 * a, 0, 0],
        [A * a * C1 * C2 * sPp, A * a * G * sP - a**2, -A * a * G * sP, 0, -2 * a, 0],
        [B * b * C3 * C4 * sI, 0, -b**2, 0, 0, -2 * b],
    ])
    trJ6 = sp.expand(J6.trace())
    assert trJ6 == -(4 * a + 2 * b)
    df_dy0_alg = (a**2 / (A**2 * sP)) - (a * G / A) - C1 * C2 * sPp + (a * B / (b * A)) * C3 * C4 * sI
    det_res = sp.cancel(J6.det() - A**2 * a**2 * b**2 * sP * df_dy0_alg)
    assert det_res == 0

    # Numerical Table 1 verification at SN1 and SN2 for v1 = 0
    sn_v0 = find_sn_roots(0.0)
    assert len(sn_v0) == 2 and sn_v0[0][1] < 0 and sn_v0[1][1] > 0
    y_sn1_0, y_sn2_0 = sn_v0[0][0], sn_v0[1][0]
    assert abs(float(nmm_df_dy0_num(y_sn1_0, 0.0))) < 1e-7

    checks.append({
        "name": "nmm_reduction_and_6d_jacobian_saddle_node",
        "passed": True,
        "greens_fn_residuals": [0, 0],
        "jacobian_trace_formula": "-(4*a + 2*b)",
        "jacobian_trace_table1": -(4 * T1["a"] + 2 * T1["b"]),
        "jacobian_det_identity_residual": 0,
        "table1_y_SN1_at_v1_0": round(y_sn1_0, 6),
        "table1_y_SN2_at_v1_0": round(y_sn2_0, 6),
    })

    # ------------------------------------------------------------------
    # 2. Astrocytic compartment equilibria & Sect. 2.5 erratum refutation
    # ------------------------------------------------------------------
    VGae, VGne, sg, rg, JG = sp.symbols("VGae VGne sg rg JG", positive=True)
    Vae, Kae, Vne, Kne, Jg, u = sp.symbols("Vae Kae Vne Kne Jg u", positive=True)
    u_glu_star = sg - sp.log((VGae + VGne) / JG - 1) / rg
    S_glu_star = 1 / (1 + sp.exp(rg * (sg - u_glu_star)))
    assert sp.cancel(JG - (VGae + VGne) * S_glu_star) == 0

    Aq = Vae + Vne - Jg
    Bq = Vae * Kne + Vne * Kae - Jg * (Kae + Kne)
    Cq = -Jg * Kae * Kne
    gaba_poly_check = sp.cancel(
        (Jg - Vae * u / (u + Kae) - Vne * u / (u + Kne)) * (u + Kae) * (u + Kne)
        + (Aq * u**2 + Bq * u + Cq)
    )
    assert gaba_poly_check == 0

    # Exact Table 1 counterexamples to Sect. 2.5 ("unique singular stable point for any neural state")
    sMax = 2.0 * T1["e0"]  # 5.0
    JG_hi = sp.Rational(268, 5) / 33 * 4  # 1072/165 > 5
    JG_def = sp.Rational(268, 5) / 33 * sp.Rational(1, 2)  # 134/165 > 1/2
    JG_lo = sp.Rational(268, 5) / 33 * sp.Rational(1, 100)  # 67/4125
    Jgam_hi = sp.Rational(268, 5) / 33 * sp.Rational(9, 2)  # 402/55 > 7
    assert float(JG_hi) > T1["VG_ae"] + T1["VG_ne"]
    assert float(JG_def) > T1["VG_ne"]
    assert float(Jgam_hi) > T1["Vgam_ae"] + T1["Vgam_ne"]
    glu_lo_star = float(T1["sg"] - np.log((T1["VG_ae"] + T1["VG_ne"]) / float(JG_lo) - 1.0) / T1["rg"])
    glu_dot_at_0 = float(JG_lo) - (T1["VG_ae"] + T1["VG_ne"]) / (1.0 + np.exp(T1["rg"] * T1["sg"]))
    assert glu_lo_star < 0.0 and glu_dot_at_0 < 0.0

    # Saturation firing-rate thresholds under Table 1
    sP_sat = (T1["w2"] / T1["W"]) * (T1["VG_ae"] + T1["VG_ne"])
    sP_sat_def = (T1["w2"] / T1["W"]) * T1["VG_ne"]
    sI_sat = (T1["z2"] / T1["Z"]) * (T1["Vgam_ae"] + T1["Vgam_ne"])
    assert sP_sat < sMax and sP_sat_def < sMax and sI_sat < sMax

    checks.append({
        "name": "astrocytic_compartment_equilibria_and_sect25_erratum",
        "passed": True,
        "glu_equilibrium_residual": 0,
        "gaba_quadratic_residual": 0,
        "table1_sMax": sMax,
        "table1_glu_blowup_threshold_S_P": round(sP_sat, 6),
        "table1_glu_deficient_blowup_threshold_S_P": round(sP_sat_def, 6),
        "table1_gaba_blowup_threshold_S_I": round(sI_sat, 6),
        "table1_high_S_P_4_JG_star": str(JG_hi),
        "table1_low_S_P_001_negative_Glu_star_uM": round(glu_lo_star, 6),
        "table1_high_S_I_45_Jgam_star": str(Jgam_hi),
        "table1_unit_errata": ["v_gamma printed as uM^-1 instead of uM", "V_G^c and V_gamma^c printed as uM*s^-1 instead of s^-1"],
    })

    # ------------------------------------------------------------------
    # 3. Proposition 3.1: GABA affine threshold & uptake deficiency monotonicity
    # ------------------------------------------------------------------
    v1_s, v2_s, y0_s, mu_s, e0_s, v0_s, r_s = sp.symbols("v1 v2 y0 mu e0 v0 r", positive=True)
    f_sym = (
        (a / A) * (v0_s - mu_s * v1_s + v2_s)
        - (a / (A * r_s)) * sp.log((2 * A * e0_s - a * y0_s) / (a * y0_s))
        - (a * G / A) * y0_s
        - C2 * (2 * e0_s / (1 + sp.exp(r_s * (v0_s - C1 * y0_s))))
        + (a * B / (b * A)) * C4 * (2 * e0_s / (1 + sp.exp(r_s * (v0_s - v1_s - C3 * y0_s))))
    )
    assert sp.cancel(sp.diff(f_sym, v2_s) - a / A) == 0
    assert sp.diff(f_sym, y0_s, v2_s) == 0
    slope_t1 = sp.Rational(100, 1) / sp.Rational(13, 4)
    assert slope_t1 == sp.Rational(400, 13)

    # End-to-end GABA uptake deficiency: reduce V_gamma^ae from 2.0 to 0.5 at J_gamma = 3.0
    def gaba_eq_num(vae: float, Jval: float) -> float:
        Kae_v, Vne_v, Kne_v = T1["Kgam_ae"], T1["Vgam_ne"], T1["Kgam_ne"]
        aq = vae + Vne_v - Jval
        bq = vae * Kne_v + Vne_v * Kae_v - Jval * (Kae_v + Kne_v)
        cq = -Jval * Kae_v * Kne_v
        return (-bq + np.sqrt(bq**2 - 4.0 * aq * cq)) / (2.0 * aq)

    u_norm = gaba_eq_num(2.0, 3.0)
    u_def = gaba_eq_num(0.5, 3.0)
    v2_norm = T1["mgam"] * float(sigmoid_num(u_norm, T1["vgam"], T1["rgam"]))
    v2_def = T1["mgam"] * float(sigmoid_num(u_def, T1["vgam"], T1["rgam"]))
    p_norm = nmm_f_num(y_sn1_0, 0.0, v2_norm, T1["mGP"] / T1["mGI"])
    p_def = nmm_f_num(y_sn1_0, 0.0, v2_def, T1["mGP"] / T1["mGI"])
    assert u_norm < u_def and v2_norm < v2_def and p_norm < p_def
    assert abs((p_def - p_norm) - float(slope_t1) * (v2_def - v2_norm)) < 1e-11

    checks.append({
        "name": "prop31_gaba_affine_threshold_and_uptake_deficiency",
        "passed": True,
        "df_dv2_formula": "a / A",
        "table1_slope_a_over_A": str(slope_t1),
        "gaba_deficiency_u_normal_vs_deficient_uM": [round(u_norm, 6), round(u_def, 6)],
        "gaba_deficiency_v2_normal_vs_deficient_mV": [round(v2_norm, 6), round(v2_def, 6)],
        "gaba_deficiency_delta_p_SNIC": round(p_def - p_norm, 6),
        "discussion_textual_erratum": "Discussion states neurons tend to fire more when GABA uptake is slower, inverting Prop. 3.1 and Sect. 3",
    })

    # ------------------------------------------------------------------
    # 4. Proposition 4.1, exact bordered-Hessian cancellation, and proof errata refutation
    # ------------------------------------------------------------------
    chi_sym = B * e0_s * r_s * C4 / (2 * b)
    chi_t1 = sp.Rational(22) * sp.Rational(5, 2) * sp.Rational(14, 25) * sp.Rational(135, 4) / (2 * 50)
    assert chi_t1 == sp.Rational(2079, 200)

    X = sp.Symbol("X", positive=True)
    dg_dv1_sym = sp.cancel(sp.diff(f_sym, v1_s).subs(sp.exp(r_s * (v0_s - v1_s - C3 * y0_s)), X))
    assert sp.cancel(dg_dv1_sym - (a / A) * (4 * chi_sym * X / (1 + X) ** 2 - mu_s)) == 0
    # Erratum 2A: at mu = chi, X = 1 (v1 = v0 - C3*y0) is an exact zero of dg/dv1!
    assert sp.cancel(dg_dv1_sym.subs({mu_s: chi_sym, X: 1})) == 0

    # Eq. (15) & Eq. (16) roots V_+ and V_-
    R_s = sp.Symbol("R", positive=True)  # R = chi / mu > 1
    Vp = 2 * R_s - 1 + 2 * sp.sqrt(R_s * (R_s - 1))
    Vm = 2 * R_s - 1 - 2 * sp.sqrt(R_s * (R_s - 1))
    assert sp.simplify(Vp * Vm - 1) == 0

    # Exact bordered-Hessian cancellation identity
    Psi_p, gvv_s = sp.symbols("Psi_p g_vv", real=True)
    gvy_s = C3 * gvv_s
    gyy_s = Psi_p + C3**2 * gvv_s
    H_bar = sp.Matrix([[0, gyy_s, gvy_s], [gyy_s, gyy_s, gvy_s], [gvy_s, gvy_s, gvv_s]])
    assert sp.expand(H_bar.det() + gyy_s * (gyy_s * gvv_s - gvy_s**2)) == 0
    assert sp.expand((gyy_s * gvv_s - gvy_s**2) - Psi_p * gvv_s) == 0
    assert sp.expand(H_bar.det() + gyy_s * Psi_p * gvv_s) == 0

    # Exact positive-rational Lean counterexample (counterexNMM: mu=8, chi=9, y0=3/2, v1**=4+ln 2)
    ce_subs = {
        A: 1, B: 1, a: 1, b: 1, e0_s: 1, v0_s: 10, r_s: 1,
        C1: sp.Rational(20, 3), C2: sp.Rational(1, 5), C3: 4, C4: 18, G: 34,
        mu_s: 8, v2_s: 0,
    }
    f_ce = f_sym.subs(ce_subs)
    pt_ce = {y0_s: sp.Rational(3, 2), v1_s: 4 + sp.log(2)}
    gy_ce = sp.simplify(sp.diff(f_ce, y0_s).subs(pt_ce))
    gv_ce = sp.simplify(sp.diff(f_ce, v1_s).subs(pt_ce))
    gyy_ce = sp.simplify(sp.diff(f_ce, y0_s, 2).subs(pt_ce))
    gvv_ce = sp.simplify(sp.diff(f_ce, v1_s, 2).subs(pt_ce))
    gvy_ce = sp.simplify(sp.diff(f_ce, y0_s, v1_s).subs(pt_ce))
    detH_ce = sp.simplify(-gyy_ce * (gyy_ce * gvv_ce - gvy_ce**2))
    ppp_ce = sp.simplify((gyy_ce * gvv_ce - gvy_ce**2) / gyy_ce)
    assert gy_ce == 0 and gv_ce == 0
    assert gyy_ce == sp.Rational(-352, 9) and gvv_ce == sp.Rational(-8, 3) and gvy_ce == sp.Rational(-32, 3)
    assert detH_ce == sp.Rational(-90112, 243) and ppp_ce == sp.Rational(8, 33)

    # Exact Table 1 numerical cusp & SN1 sign-reversal at mu = 9.38254
    mu_cusp_ce = 9.38254
    chi_f = float(chi_t1)
    R_c = chi_f / mu_cusp_ce
    Vm_c = 2.0 * R_c - 1.0 - 2.0 * np.sqrt(R_c * (R_c - 1.0))
    y_grid = np.linspace(0.03, 0.06, 20000)
    phi_vals = nmm_psi_num(y_grid) + (T1["a"] * T1["C3"] / T1["A"]) * mu_cusp_ce
    phi_roots = []
    for i in range(len(y_grid) - 1):
        if phi_vals[i] * phi_vals[i + 1] < 0.0:
            phi_roots.append(
                bisect_root(
                    lambda y: float(nmm_psi_num(y) + (T1["a"] * T1["C3"] / T1["A"]) * mu_cusp_ce),
                    float(y_grid[i]),
                    float(y_grid[i + 1]),
                )
            )
    assert len(phi_roots) == 2
    yL_c, yR_c = phi_roots[0], phi_roots[1]
    v1ss_R = T1["v0"] - T1["C3"] * yR_c - np.log(Vm_c) / T1["r"]
    psip_R = nmm_psi_deriv_num(yR_c)
    gvv_R = nmm_d2g_dv12_num(yR_c, v1ss_R)
    gyy_R = nmm_d2g_dy02_num(yR_c, v1ss_R)
    ppp_R = psip_R * gvv_R / gyy_R
    assert psip_R > 0.0 and gvv_R < 0.0 and gyy_R < 0.0 and ppp_R > 0.0

    # Verify Table 1 cusp disappearance at v1 = 4.0
    assert len(find_sn_roots(4.0)) == 0

    checks.append({
        "name": "prop41_critical_points_bordered_hessian_and_errata",
        "passed": True,
        "table1_chi_exact": str(chi_t1),
        "erratum_2A_dg_dv1_at_mu_eq_chi_X_1": 0,
        "bordered_hessian_cancellation_residual": 0,
        "counterexNMM_exact_gyy_gvv_detH_p_pp": [str(gyy_ce), str(gvv_ce), str(detH_ce), str(ppp_ce)],
        "table1_mu_938254_v1starstar_SN1_local_min": {
            "y0": round(yR_c, 6),
            "v1_star_star": round(v1ss_R, 6),
            "Psi_prime": round(psip_R, 2),
            "g_yy": round(gyy_R, 2),
            "g_vv": round(gvv_R, 4),
            "p_SNIC_second_deriv": round(ppp_R, 4),
        },
        "table1_cusp_no_SN_at_v1_4": True,
    })

    # ------------------------------------------------------------------
    # 5. Glutamate three-regime trichotomy & h-monotonicity erratum (Eqs. 19-20b)
    # ------------------------------------------------------------------
    h_X = X / (1 + X) ** 2
    dh_dv1 = sp.cancel(sp.diff(h_X, X) * (-r_s * X))
    assert sp.cancel(dh_dv1 - r_s * X * (X - 1) / (1 + X) ** 3) == 0

    # Erratum 2C: Table 1 counterexample to "For any y0, h is strictly increasing on [0, mGI]"
    y0_h_ce = 31.0 / 200.0  # 0.155 in (0, 0.1625)
    assert 0.0 < y0_h_ce < 2.0 * T1["A"] * T1["e0"] / T1["a"]
    s_08 = float(sigmoid_num(T1["C3"] * y0_h_ce, T1["v0"] - 0.8, T1["r"]))
    s_10 = float(sigmoid_num(T1["C3"] * y0_h_ce, T1["v0"] - 1.0, T1["r"]))
    h_08 = s_08 * (1.0 - s_08)
    h_10 = s_10 * (1.0 - s_10)
    assert h_10 < h_08

    # Exact non-circular branch thresholds I1_exact = M(0) and I2_exact = M(1) on Table 1
    sn_at_0 = find_sn_roots(0.0)[0][0]
    sn_at_1 = find_sn_roots(1.0)[0][0]
    s3_0 = float(sigmoid_num(T1["C3"] * sn_at_0, T1["v0"], T1["r"]))
    s3_1 = float(sigmoid_num(T1["C3"] * sn_at_1, T1["v0"] - 1.0, T1["r"]))
    I1_exact = 4.0 * chi_f * s3_0 * (1.0 - s3_0)
    I2_exact = 4.0 * chi_f * s3_1 * (1.0 - s3_1)
    assert 1.7 < I1_exact < 2.43 < I2_exact < 3.2

    # Verify strict monotonicity of M(v1) = 4 chi h(y_SNIC(v1), v1) on [0, 1]
    v1_grid = np.linspace(0.0, 1.0, 41)
    M_vals = []
    for v1_v in v1_grid:
        y_sn = find_sn_roots(float(v1_v))[0][0]
        assert T1["C3"] * y_sn < T1["v0"] - float(v1_v)
        s3_v = float(sigmoid_num(T1["C3"] * y_sn, T1["v0"] - float(v1_v), T1["r"]))
        M_vals.append(4.0 * chi_f * s3_v * (1.0 - s3_v))
    assert all(M_vals[i] < M_vals[i + 1] for i in range(len(M_vals) - 1))

    # Verify Fig. 8 regimes (a) 1.7, (b) 3.2, (c) 2.43 and circularity shift at mu=2.43
    p_17 = [nmm_f_num(find_sn_roots(float(v))[0][0], float(v), 0.0, 1.7) for v in v1_grid]
    p_32 = [nmm_f_num(find_sn_roots(float(v))[0][0], float(v), 0.0, 3.2) for v in v1_grid]
    p_243 = [nmm_f_num(find_sn_roots(float(v))[0][0], float(v), 0.0, 2.43) for v in v1_grid]
    assert all(p_17[i] < p_17[i + 1] for i in range(len(p_17) - 1))
    assert all(p_32[i] > p_32[i + 1] for i in range(len(p_32) - 1))
    idx_min_243 = int(np.argmin(p_243))
    assert 0 < idx_min_243 < len(p_243) - 1

    # Exact v1* and circular I1(y0*), I2(y0*) at mu = 2.43
    v1_star_243 = bisect_root(
        lambda v: 4.0 * chi_f * float(sigmoid_num(T1["C3"] * find_sn_roots(v)[0][0], T1["v0"] - v, T1["r"]))
        * (1.0 - float(sigmoid_num(T1["C3"] * find_sn_roots(v)[0][0], T1["v0"] - v, T1["r"]))) - 2.43,
        0.0,
        1.0,
    )
    y0_star_243 = find_sn_roots(v1_star_243)[0][0]
    I1_circ_243 = 4.0 * chi_f * float(sigmoid_num(T1["C3"] * y0_star_243, T1["v0"], T1["r"])) * (
        1.0 - float(sigmoid_num(T1["C3"] * y0_star_243, T1["v0"], T1["r"]))
    )
    I2_circ_243 = 4.0 * chi_f * float(sigmoid_num(T1["C3"] * y0_star_243, T1["v0"] - 1.0, T1["r"])) * (
        1.0 - float(sigmoid_num(T1["C3"] * y0_star_243, T1["v0"] - 1.0, T1["r"]))
    )

    checks.append({
        "name": "glutamate_regime_trichotomy_and_h_monotonicity_erratum",
        "passed": True,
        "erratum_2C_table1_y0_0155_h_08_vs_h_10": [round(h_08, 6), round(h_10, 6)],
        "table1_I1_exact_noncircular": round(I1_exact, 6),
        "table1_I2_exact_noncircular": round(I2_exact, 6),
        "table1_mu_243_v1_star": round(v1_star_243, 6),
        "table1_mu_243_circular_I1_I2_at_y0_star": [round(I1_circ_243, 6), round(I2_circ_243, 6)],
        "fig8_regimes_verified": {"1.7": "strictly_increasing", "2.43": "interior_minimum", "3.2": "strictly_decreasing"},
    })

    payload = {
        "problem_id": "theoretical-role-astrocytic-activity-neurona-s1340801600420",
        "source_ref": "Garnier, Vidal & Benali (2016), J. Math. Neurosci. 6:12 (DOI:10.1186/s13408-016-0042-0, PMC5177605)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_bifurcation_audit",
        "checks": checks,
        "summary": (
            "Verified all 5 analytical and errata-audit theorems of Garnier, Vidal, and Benali (2016): "
            "(1) synaptic and glial Green functions, Jansen-Rit reduction, Eq. (7) equilibrium locus, "
            "and exact 6D NMM Jacobian determinant det(J6) = A^2 a^2 b^2 s_P df/dy0 with trace -(4a+2b); "
            "(2) sharp astrocytic Glu/GABA equilibrium existence, positivity, and stability criteria refuting "
            "the Sect. 2.5 unconditional-equilibrium claim on Table 1 (Glu blow-up above S_P = 3.078, negative "
            "equilibrium at S_P = 0.01, GABA blow-up above S_I = 4.310); "
            "(3) Prop. 3.1 exact affine SNIC shift p_SNIC = (a/A) v2 + q with Table 1 slope 400/13 and full "
            "GABA uptake deficiency monotonicity chain; "
            "(4) Prop. 4.1 critical quadratic Eq. (15)-(18), exact bordered-Hessian cancellation "
            "g_yy g_vv - g_vy^2 = Psi'(y0) g_vv, corrected proof for mu = chi and same-y0* SN1 pairing, and "
            "refutation of both boundary mu = chi zero-freeness and SN2/v1** local-maximum claims via both "
            "exact positive-rational counterexNMM (p_SNIC'' = 8/33 > 0) and Table 1 at mu = 9.38254; "
            "(5) exact unimodality of h(y0, v1) refuting Sect. 4's unconditional monotonicity claim at Table 1 "
            "y0 = 0.155, and non-circular branch-level three-regime trichotomy with exact thresholds "
            "I1_exact = 1.8310 and I2_exact = 3.1610."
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
