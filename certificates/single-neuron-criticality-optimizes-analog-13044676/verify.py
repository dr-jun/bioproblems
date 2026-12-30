#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1304.4676 (Sci. Rep. 3:3222, 2013):
Single-Neuron Criticality Optimizes Analog Dendritic Computation
(Leonardo L. Gollo, Osame Kinouchi, and Mauro Copelli, 2013).
Verifies all 5 Lean 4 theorems symbolically and numerically, including verbatim
audit of the published Eq. (PG(1)) (L1074) and Eq. (P1g0) (L1154) errata.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def gew_step_num(
    G: int,
    k: int,
    ph: float,
    pl: float,
    beta: float,
    pg: float,
    pd_arr: np.ndarray,
    state: dict[str, np.ndarray | float],
) -> dict[str, np.ndarray | float]:
    """Exact NumPy implementation of the GEW mean-field map Eqs. (P1A)-(P1g0)."""
    p0 = float(state["p0"])
    p1 = float(state["p1"])
    p2 = float(state["p2"])
    q0 = np.asarray(state["q0"], dtype=float)
    q1A = np.asarray(state["q1A"], dtype=float)
    q1B = np.asarray(state["q1B"], dtype=float)
    q1C = np.asarray(state["q1C"], dtype=float)
    q2 = np.asarray(state["q2"], dtype=float)

    lam0 = 1.0 - (1.0 - ph) * (1.0 - pl * (q1A[1] + q1B[1])) ** (k + 1)
    p1_n = p0 * lam0 + (1.0 - pd_arr[0]) * p1
    p2_n = pd_arr[0] * p1 + (1.0 - pg) * p2
    p0_n = 1.0 - p1_n - p2_n

    q1A_n = np.zeros(G + 1)
    q1B_n = np.zeros(G + 1)
    q1C_n = np.zeros(G + 1)
    q2_n = np.zeros(G + 1)
    q0_n = np.zeros(G + 1)

    for g in range(1, G + 1):
        lamB = 1.0 - (1.0 - pl * (q1A[g + 1] + q1B[g + 1])) ** k if g < G else 0.0
        lamC = beta * pl * p1 if g == 1 else beta * pl * (q1A[g - 1] + q1C[g - 1])
        pdg = pd_arr[g]
        q1A_n[g] = q0[g] * ph + (1.0 - pdg) * (q1A[g] + (1.0 - pdg) * (q1B[g] + q1C[g]))
        q1B_n[g] = q0[g] * (1.0 - ph) * lamB + pdg * (1.0 - pdg) * q1B[g]
        q1C_n[g] = q0[g] * (1.0 - ph) * (1.0 - lamB) * lamC + pdg * (1.0 - pdg) * q1C[g]
        q2_n[g] = pdg * (q1A[g] + q1B[g] + q1C[g]) + (1.0 - pg) * q2[g]
        q0_n[g] = 1.0 - (q1A_n[g] + q1B_n[g] + q1C_n[g]) - q2_n[g]

    return {
        "p0": p0_n,
        "p1": p1_n,
        "p2": p2_n,
        "q0": q0_n,
        "q1A": q1A_n,
        "q1B": q1B_n,
        "q1C": q1C_n,
        "q2": q2_n,
    }


def gew_linear_spectral_radius(G: int, pl: float, pd: float, k: int = 2, beta: float = 1.0) -> float:
    """Spectral radius of the finite-G homogeneous GEW Jacobian at the absorbing state."""
    n = 3 * G + 1
    J = np.zeros((n, n))
    q = 1.0 - pd
    J[0, 0] = q
    J[0, 1] = (k + 1) * pl
    J[0, 2] = (k + 1) * pl
    for g in range(1, G + 1):
        ia, ib, ic = 3 * (g - 1) + 1, 3 * (g - 1) + 2, 3 * (g - 1) + 3
        J[ia, ia] = q
        J[ia, ib] = q**2
        J[ia, ic] = q**2
        J[ib, ib] = pd * q
        if g < G:
            J[ib, 3 * g + 1] = k * pl
            J[ib, 3 * g + 2] = k * pl
        J[ic, ic] = pd * q
        if g == 1:
            J[ic, 0] = beta * pl
        else:
            J[ic, 3 * (g - 2) + 1] = beta * pl
            J[ic, 3 * (g - 2) + 3] = beta * pl
    return float(np.max(np.abs(np.linalg.eigvals(J))))


def main() -> None:
    checks = []

    # ------------------------------------------------------------------
    # 1. Returning probability R, R^{a,b}, geometric series & Purkinje asymmetry (L347, L947-L1007)
    # ------------------------------------------------------------------
    pl, pd, pg, pda, pdb = sp.symbols("p_lambda p_delta p_gamma p_da p_db", positive=True)
    S1_ab = 1 / (1 - (1 - pda) * (1 - pdb))
    S2_ab = 1 / (1 - (1 - pg) * (1 - pdb))
    S3_ab = 1 / (1 - (1 - pl) * (1 - pdb))
    R_ab = pda * pg * (1 - pdb) * pl**2 * S1_ab * S2_ab * S3_ab
    R_hom = sp.simplify(R_ab.subs({pda: pd, pdb: pd}))
    R_expected = pg * (1 - pd) * pl**2 / ((2 - pd) * (pg + pd - pg * pd) * (pl + pd - pl * pd))
    assert sp.simplify(R_hom - R_expected) == 0
    assert sp.simplify(R_hom.subs(pd, 1)) == 0
    assert sp.limit(R_hom, pd, 0, "+") == pl / 2
    assert sp.simplify(R_hom.subs({pl: 1, pd: sp.Rational(1, 2), pg: sp.Rational(1, 2)}) - sp.Rational(2, 9)) == 0

    # Check Purkinje profile L347: p_delta^g = 1 - 0.9 * (g / G) * alpha
    alpha = sp.Symbol("alpha", positive=True)
    p0_prof = 1
    pG_prof = 1 - sp.Rational(9, 10) * alpha
    assert sp.simplify(R_ab.subs({pda: pG_prof, pdb: p0_prof})) == 0
    R_0_G = sp.simplify(
        R_ab.subs({pda: p0_prof, pdb: pG_prof}).subs(
            {alpha: 1, pl: sp.Rational(1, 2), pg: sp.Rational(1, 2)}
        )
    )
    assert R_0_G == sp.Rational(45, 121) and R_0_G > 0

    # Direct numerical geometric-series verification
    pl_v, pda_v, pdb_v, pg_v = 0.7, 0.8, 0.3, 0.5
    n_idx = np.arange(300)
    s1_num = float(np.sum(((1.0 - pda_v) * (1.0 - pdb_v)) ** n_idx))
    s2_num = float(np.sum(((1.0 - pg_v) * (1.0 - pdb_v)) ** n_idx))
    s3_num = float(np.sum(((1.0 - pl_v) * (1.0 - pdb_v)) ** n_idx))
    R_ab_series = pda_v * pg_v * (1.0 - pdb_v) * pl_v**2 * s1_num * s2_num * s3_num
    R_ab_exact = float(R_ab.subs({pl: pl_v, pda: pda_v, pdb: pdb_v, pg: pg_v}))
    R_ba_exact = float(R_ab.subs({pl: pl_v, pda: pdb_v, pdb: pda_v, pg: pg_v}))
    assert abs(R_ab_series - R_ab_exact) < 1e-12
    assert R_ab_exact > R_ba_exact

    checks.append({
        "name": "returning_probability_series_and_asymmetry",
        "passed": True,
        "R_hom_at_pl1_pd05_pg05": "2/9",
        "lim_pd_to_0_R": "p_lambda / 2",
        "series_vs_closed_form_err": float(abs(R_ab_series - R_ab_exact)),
        "R_het_08_03": round(R_ab_exact, 6),
        "R_het_03_08": round(R_ba_exact, 6),
        "purkinje_R_G_to_0": 0,
    })

    # ------------------------------------------------------------------
    # 2. GEW active-state aggregation, binomial equivalence, and sharp 2G+1 extinction (L925-L928, L1042-L1165)
    # ------------------------------------------------------------------
    ph, beta, p0_s, p1_s, B_s, C_s = sp.symbols("p_h beta p_0 p_1 B C", real=True)
    lamB_s, lamC_s, q0_s, q1A_s, q1B_s, q1C_s = sp.symbols("Lambda_B Lambda_C q0 q1A q1B q1C", real=True)
    # Aggregation of Eqs. (P1A) + (P1B) + (P1C)
    q1A_next = q0_s * ph + (1 - pd) * (q1A_s + (1 - pd) * (q1B_s + q1C_s))
    q1B_next = q0_s * (1 - ph) * lamB_s + pd * (1 - pd) * q1B_s
    q1C_next = q0_s * (1 - ph) * (1 - lamB_s) * lamC_s + pd * (1 - pd) * q1C_s
    agg_expected = q0_s * (1 - (1 - ph) * (1 - lamB_s) * (1 - lamC_s)) + (1 - pd) * (q1A_s + q1B_s + q1C_s)
    assert sp.simplify((q1A_next + q1B_next + q1C_next) - agg_expected) == 0

    # Binomial sum equivalence for k = 1, 2, 3, 4
    for kv in [1, 2, 3, 4]:
        interior_sum = sum(
            pl**i * sp.binomial(kv, i) * (-1) ** i * (p0_s * B_s**i)
            - beta * pl ** (i + 1) * sp.binomial(kv, i) * (-1) ** i * (p0_s * C_s * B_s**i)
            for i in range(kv + 1)
        )
        lhs_int = p0_s - (1 - ph) * interior_sum + (1 - pd) * p1_s
        rhs_int = p0_s * (1 - (1 - ph) * (1 - beta * pl * C_s) * (1 - pl * B_s) ** kv) + (1 - pd) * p1_s
        assert sp.simplify(lhs_int - rhs_int) == 0

        root_sum = sum(
            pl**i * sp.binomial(kv + 1, i) * (-1) ** i * (p0_s * B_s**i)
            for i in range(kv + 2)
        )
        lhs_root = p0_s - (1 - ph) * root_sum + (1 - pd) * p1_s
        rhs_root = p0_s * (1 - (1 - ph) * (1 - pl * B_s) ** (kv + 1)) + (1 - pd) * p1_s
        assert sp.simplify(lhs_root - rhs_root) == 0

    # Direct NumPy GEW time-stepping sharpness verification for G = 1, 3, 5, 10
    extinction_tests = {}
    for Gv in [1, 3, 5, 10]:
        pd_ones = np.ones(Gv + 1)
        st = {
            "p0": 1.0,
            "p1": 0.0,
            "p2": 0.0,
            "q0": np.ones(Gv + 1),
            "q1A": np.zeros(Gv + 1),
            "q1B": np.zeros(Gv + 1),
            "q1C": np.zeros(Gv + 1),
            "q2": np.zeros(Gv + 1),
        }
        st["q0"][Gv] = 0.5
        st["q1A"][Gv] = 0.5
        for _ in range(2 * Gv):
            st = gew_step_num(Gv, 2, 0.0, 0.5, 1.0, 0.5, pd_ones, st)
        active_2G = float(st["q1A"][Gv] + st["q1B"][Gv] + st["q1C"][Gv])
        assert active_2G > 0.0
        st = gew_step_num(Gv, 2, 0.0, 0.5, 1.0, 0.5, pd_ones, st)
        max_active_2Gp1 = float(
            max(st["p1"], float(np.max(st["q1A"][1:] + st["q1B"][1:] + st["q1C"][1:])))
        )
        assert max_active_2Gp1 == 0.0
        extinction_tests[f"G_{Gv}"] = {
            "active_at_2G": float(f"{active_2G:.6e}"),
            "max_active_at_2G_plus_1": max_active_2Gp1,
        }

    checks.append({
        "name": "gew_conservation_and_sharp_2G_plus_1_extinction",
        "passed": True,
        "aggregation_residual": 0,
        "binomial_k_checked": [1, 2, 3, 4],
        "extinction_sharpness": extinction_tests,
    })

    # ------------------------------------------------------------------
    # 3. Verbatim audit of published Methods errata: Eq. (PG(1)) (L1074) and Eq. (P1g0) (L1154)
    # ------------------------------------------------------------------
    p10_s, lam0_s, pd0_s, p1_0_s, p1_g_s, p2_0_s = sp.symbols("p_10 Lambda_0 p_d0 p1_0 p1_g p2_0", real=True)
    pg_exact = ph * p0_s + (1 - ph) * (beta * pl * p10_s) + (1 - pd) * p1_s
    pg_printed = p0_s + (1 - ph) * (beta * pl * p10_s) + (1 - pd) * p1_s
    assert sp.simplify(pg_exact - (p0_s - (1 - ph) * (p0_s - beta * pl * p10_s) + (1 - pd) * p1_s)) == 0
    assert sp.simplify(pg_printed - pg_exact - (1 - ph) * p0_s) == 0

    ce_absorb_exact = pg_exact.subs({ph: 0, pl: sp.Rational(1, 2), beta: 1, pd: sp.Rational(1, 2), p0_s: 1, p1_s: 0, p10_s: 0})
    ce_absorb_printed = pg_printed.subs({ph: 0, pl: sp.Rational(1, 2), beta: 1, pd: sp.Rational(1, 2), p0_s: 1, p1_s: 0, p10_s: 0})
    assert ce_absorb_exact == 0 and ce_absorb_printed == 1

    ce_gt1_exact = pg_exact.subs({ph: 0, pl: sp.Rational(1, 2), beta: 1, pd: sp.Rational(1, 2), p0_s: 1, p1_s: 0, p10_s: sp.Rational(1, 2)})
    ce_gt1_printed = pg_printed.subs({ph: 0, pl: sp.Rational(1, 2), beta: 1, pd: sp.Rational(1, 2), p0_s: 1, p1_s: 0, p10_s: sp.Rational(1, 2)})
    assert ce_gt1_exact == sp.Rational(1, 4) and ce_gt1_printed == sp.Rational(5, 4)

    p0_gew_exact = p0_s * lam0_s + (1 - pd0_s) * p1_0_s
    p0_gew_printed = p0_s * lam0_s + (1 - pd0_s) * p1_g_s
    assert sp.simplify(p0_gew_printed - p0_gew_exact - (1 - pd0_s) * (p1_g_s - p1_0_s)) == 0
    p0_next_conservation = sp.simplify(
        (1 - p0_gew_exact - (pd0_s * p1_0_s + (1 - pg) * p2_0_s)).subs(p1_0_s, 1 - p0_s - p2_0_s)
        - ((1 - lam0_s) * p0_s + pg * p2_0_s)
    )
    assert p0_next_conservation == 0
    assert p0_gew_exact.subs({lam0_s: 1, pd0_s: sp.Rational(1, 2), p0_s: 1, p1_0_s: 0}) == 1
    assert p0_gew_printed.subs({lam0_s: 1, pd0_s: sp.Rational(1, 2), p0_s: 1, p1_g_s: sp.Rational(1, 2)}) == sp.Rational(5, 4)

    checks.append({
        "name": "published_methods_errata_audit_L1074_L1154",
        "passed": True,
        "L1074_discrepancy": "(1 - p_h) * P_t^G(;0;)",
        "L1074_absorbing_exact_vs_printed": [0, 1],
        "L1074_prob_violation_exact_vs_printed": ["1/4", "5/4"],
        "L1154_discrepancy": "(1 - p_delta^0) * (P_t^g(1) - P_t^0(1))",
        "L1154_prob_violation_exact_vs_printed": ["1", "5/4"],
    })

    # ------------------------------------------------------------------
    # 4. Linearized GEW bulk critical threshold, double-root pinch & positive eigenvector (L425-L455, L1120-L1165)
    # ------------------------------------------------------------------
    k_s, beta_p, r_s = sp.symbols("k beta_p r", positive=True)
    D_s = 1 - pd * (1 - pd)
    eta_s = (1 - pd) ** 2 / D_s
    M_r = sp.Matrix([
        [1 - pd, (1 - pd) ** 2, (1 - pd) ** 2],
        [k_s * pl * r_s, k_s * pl * r_s + pd * (1 - pd), 0],
        [beta_p * pl / r_s, 0, beta_p * pl / r_s + pd * (1 - pd)],
    ])
    det_IM = sp.simplify((sp.eye(3) - M_r).det())
    det_factored = -(D_s**2 * pd / r_s) * (
        (k_s * pl / pd) * r_s**2
        - (1 + (1 - eta_s**2) * beta_p * k_s * pl**2 / pd**2) * r_s
        + beta_p * pl / pd
    )
    assert sp.simplify(det_IM - det_factored) == 0

    pl_c_sym = pd / (sp.sqrt(beta_p * k_s) * (1 + eta_s))
    r_star = sp.sqrt(beta_p / k_s)
    v_star = sp.Matrix([2 * (1 - pd) ** 2 / pd, 1, 1])
    assert sp.simplify(det_IM.subs(pl, pl_c_sym) + (D_s**2 * k_s * pl_c_sym / r_s) * (r_s - r_star) ** 2) == 0
    assert sp.simplify(M_r.subs({pl: pl_c_sym, r_s: r_star}) * v_star - v_star) == sp.zeros(3, 1)

    # Monotonicity identity: (1 - p1)^2 D(p2) - (1 - p2)^2 D(p1) = (p2 - p1)(1 - p1 p2)
    p1_m, p2_m = sp.symbols("p_1m p_2m", positive=True)
    assert sp.simplify(
        (1 - p1_m) ** 2 * (1 - p2_m * (1 - p2_m))
        - (1 - p2_m) ** 2 * (1 - p1_m * (1 - p1_m))
        - (p2_m - p1_m) * (1 - p1_m * p2_m)
    ) == 0

    # Numerical comparison with finite-G GEW spectral radius (k=2, beta=1)
    crit_table = {}
    for pd_v in [0.1, 0.3, 0.5, 0.7, 0.9]:
        eta_v = (1.0 - pd_v) ** 2 / (1.0 - pd_v * (1.0 - pd_v))
        plc_v = pd_v / (np.sqrt(2.0) * (1.0 + eta_v))
        rho_G10_at_plc = gew_linear_spectral_radius(10, plc_v, pd_v, k=2, beta=1.0)
        crit_table[f"pd_{pd_v}"] = {
            "pl_c_bulk": round(float(plc_v), 6),
            "rho_G10_at_plc_bulk": round(rho_G10_at_plc, 6),
        }
    rho_det = gew_linear_spectral_radius(10, 1.0, 1.0, k=2, beta=1.0)
    assert rho_det < 1e-12

    checks.append({
        "name": "gew_bulk_critical_threshold_and_eigenvector",
        "passed": True,
        "double_root_residual": 0,
        "eigenvector_residual": "0",
        "spectral_radius_at_pd1_G10": float(rho_det),
        "bulk_critical_curve_k2_beta1": crit_table,
    })

    # ------------------------------------------------------------------
    # 5. Saturation firing rate F_max, uncoupled dynamic range Delta_0 in (10, 20) dB, Stevens scaling (L504-L578)
    # ------------------------------------------------------------------
    h_s = sp.Symbol("h", positive=True)
    p1_sat = pg / (pg + (1 + pg) * pd)
    p0_sat = pd * p1_sat
    p2_sat = (pd / pg) * p1_sat
    assert sp.simplify(p0_sat + p1_sat + p2_sat - 1) == 0
    assert sp.simplify(p0_sat + (1 - pd) * p1_sat - p1_sat) == 0
    assert sp.simplify(pd * p1_sat + (1 - pg) * p2_sat - p2_sat) == 0
    F_max = 1 / (1 + 3 * pd)
    assert sp.simplify(p1_sat.subs(pg, sp.Rational(1, 2)) - F_max) == 0
    assert sp.simplify((pd ** (-1)) / (pd ** (-1) + 3) - F_max) == 0

    ph_expr = 1 - sp.exp(-h_s)
    F0_expr = ph_expr / (pd + (1 + 2 * pd) * ph_expr)
    h01_expr = sp.log((9 + 28 * pd) / (9 + 27 * pd))
    h09_expr = sp.log((1 + 12 * pd) / (1 + 3 * pd))
    assert sp.simplify(F0_expr.subs(h_s, h01_expr) - sp.Rational(1, 10) * F_max) == 0
    assert sp.simplify(F0_expr.subs(h_s, h09_expr) - sp.Rational(9, 10) * F_max) == 0

    pd_grid = np.linspace(1e-4, 1.0, 200)
    h01_grid = np.log((9.0 + 28.0 * pd_grid) / (9.0 + 27.0 * pd_grid))
    h09_grid = np.log((1.0 + 12.0 * pd_grid) / (1.0 + 3.0 * pd_grid))
    delta0_grid = 10.0 * np.log10(h09_grid / h01_grid)
    assert float(np.min(delta0_grid)) > 10.0
    assert float(np.max(delta0_grid)) < 20.0

    # Stevens power-law scaling: Delta_pow(m) = (10 * log10(9)) / m
    c_s, m_s, h_sat_s = sp.symbols("c m h_sat", positive=True)
    h01_pow = sp.Rational(1, 10) ** (1 / m_s) * h_sat_s
    h09_pow = sp.Rational(9, 10) ** (1 / m_s) * h_sat_s
    assert sp.simplify(c_s * h01_pow**m_s - sp.Rational(1, 10) * c_s * h_sat_s**m_s) == 0
    assert sp.simplify(c_s * h09_pow**m_s - sp.Rational(9, 10) * c_s * h_sat_s**m_s) == 0
    delta_pow_011 = float(10.0 * np.log10(9.0) / 0.11)
    delta_pow_100 = float(10.0 * np.log10(9.0) / 1.0)
    assert delta_pow_011 > 9.0 * delta_pow_100

    checks.append({
        "name": "saturation_firing_rate_and_dynamic_range_bounds",
        "passed": True,
        "F_max_formula": "1 / (1 + 3 * p_delta)",
        "uncoupled_Delta0_min_dB_on_grid": round(float(np.min(delta0_grid)), 4),
        "uncoupled_Delta0_max_dB_on_grid": round(float(np.max(delta0_grid)), 4),
        "stevens_Delta_m_1": round(delta_pow_100, 4),
        "stevens_Delta_m_011": round(delta_pow_011, 4),
    })

    payload = {
        "problem_id": "single-neuron-criticality-optimizes-analog-13044676",
        "source_ref": "arXiv:1304.4676 / Sci. Rep. 3:3222 (Gollo, Kinouchi & Copelli, 2013)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_gew_simulation",
        "checks": checks,
        "summary": (
            "Verified infinite geometric series for returning probability R and Purkinje directional "
            "asymmetry R^{a,b} > R^{b,a}, GEW active-state aggregation, binomial master-equation "
            "equivalence, sharp 2G+1 extinction at p_delta = 1, exact GEW bulk critical coupling "
            "curve p_{lambda,c}^{GEW}(k, beta, p_delta) with positive critical eigenvector M(r_*) v_* = v_*, "
            "saturation rate F_max = (1 + 3 p_delta)^{-1} with baseline dynamic-range confinement "
            "10 < Delta_0 < 20 dB and Stevens scaling Delta_pow(m) = (10 log10 9)/m, and audited "
            "two published Methods errata: Eq. (PG(1)) (L1074) missing -(1 - p_h) P_t^G(;0;) and "
            "Eq. (P1g0) (L1154) printing P^g_t(1) instead of P^0_t(1)."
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
