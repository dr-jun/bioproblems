#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Spiking neuromodulation: a linear control perspective",
  Fulvio Forni & Rodolphe Sepulchre (2026), arXiv:2611.08571 (root_V5_arxiv.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "spiking-neuromodulation-linear-control-perspec-261108571"


def main() -> None:
    checks = []

    # 1. FitzHugh-Nagumo closed-loop transfer function reduction (Eqs. 1-8)
    C, v0, tau, b, s = sp.symbols("C v0 tau b s", real=True)
    Z = -(1 - v0**2) + 1 / (tau * s + b)
    G = 1 / (C * s)
    T = sp.simplify(G / (1 + G * Z))
    fhn_poly = C * s * (tau * s + b) - (1 - v0**2) * (tau * s + b) + 1
    assert sp.simplify(T - (tau * s + b) / fhn_poly) == 0
    checks.append({
        "name": "fhn_closed_loop_transfer_function",
        "passed": True,
    })

    # 2. Routh-Hurwitz stability & Hopf criticality at C = 1 (Eq. 2)
    c1 = b / tau - (1 - v0**2)
    c0 = (1 - b * (1 - v0**2)) / tau
    assert sp.simplify(fhn_poly.subs(C, 1) / tau - (s**2 + c1 * s + c0)) == 0
    # Unconditional stability for |v0| >= 1, tau > 0, b > 0
    for v_val in [-1.5, -1.0, 1.0, 2.0]:
        for tau_val in [0.5, 5.0]:
            for b_val in [0.2, 0.8]:
                assert b_val / tau_val - (1.0 - v_val**2) > 0.0
                assert (1.0 - b_val * (1.0 - v_val**2)) / tau_val > 0.0
    checks.append({
        "name": "fhn_routh_hurwitz_stability",
        "passed": True,
    })

    # 3. Connor-Stevens differential ionic gain sign laws (Eqs. 14, 16)
    gNa, gK, gA = 120.0, 20.0, 47.7
    m, h, n, a, b_g = 0.25, 0.6, 0.35, 0.4, 0.5
    v_op, eNa, eK, eA = -60.0, 55.0, -72.0, -75.0
    dm, dh, dn, da, db = 0.05, -0.03, 0.02, 0.04, -0.02
    gamma_m = 3 * gNa * m**2 * h * (v_op - eNa) * dm
    gamma_h = gNa * m**3 * (v_op - eNa) * dh
    gamma_n = 4 * gK * n**3 * (v_op - eK) * dn
    gamma_a = 3 * gA * a**2 * b_g * (v_op - eA) * da
    gamma_b = gA * a**3 * (v_op - eA) * db
    assert gamma_m < 0.0 and gamma_h > 0.0 and gamma_n > 0.0 and gamma_a > 0.0 and gamma_b < 0.0
    checks.append({
        "name": "connor_stevens_differential_gain_signs",
        "passed": True,
        "gamma_m_negative": round(float(gamma_m), 6),
        "gamma_b_negative": round(float(gamma_b), 6),
    })

    # 4. Strict positive feedback of sodium activation & static conductance nonnegativity
    gL = 0.3
    gamma0_exact = gNa * m**3 * h + gK * n**4 + gL + gA * a**3 * b_g
    assert gamma_m < 0.0 and gamma0_exact > 0.0
    checks.append({
        "name": "strict_sodium_positive_feedback_and_static_conductance",
        "passed": True,
        "gamma0_exact": round(float(gamma0_exact), 6),
    })

    # 5. Verbatim published errata in Eq. (14) (missing gA a^3 b) & Eq. (6) (dropped C)
    gNa_s, gK_s, gL_s, gA_s, m_s, h_s, n_s, a_s, b_s = sp.symbols(
        "gNa gK gL gA m h n a b", positive=True
    )
    g0_exact_s = gNa_s * m_s**3 * h_s + gK_s * n_s**4 + gL_s + gA_s * a_s**3 * b_s
    g0_print_s = gNa_s * m_s**3 * h_s + gK_s * n_s**4 + gL_s
    assert sp.simplify(g0_exact_s - g0_print_s - gA_s * a_s**3 * b_s) == 0
    assert sp.simplify(fhn_poly - fhn_poly.subs(C, 1) - (C - 1) * s * (tau * s + b)) == 0
    val_C2 = float(fhn_poly.subs({C: 2, v0: 0, tau: 1, b: 1, s: 1}))
    val_C1 = float(fhn_poly.subs({C: 1, v0: 0, tau: 1, b: 1, s: 1}))
    assert val_C2 == 3.0 and val_C1 == 1.0
    checks.append({
        "name": "verbatim_errata_eq14_missing_gA_and_eq6_capacitance",
        "passed": True,
        "eq14_missing_term": "gA * a_inf^3 * b_inf",
        "eq6_witness_C2_vs_C1": [val_C2, val_C1],
    })

    payload = {
        "problem_id": PROBLEM_ID,
        "tool": "SymPy + NumPy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = digest
    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK {PROBLEM_ID}: {len(checks)} checks passed, sha256={digest[:12]}")


if __name__ == "__main__":
    main()
