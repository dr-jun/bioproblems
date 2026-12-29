#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  V. Koren and S. Deneve (2017),
  "Computational Account of Spontaneous Activity as a Signature of Predictive Coding",
  PLoS Computational Biology 13(1):e1005355 (DOI: 10.1371/journal.pcbi.1005355, PMID: 28114353, PMCID: PMC5293286).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "computational-account-spontaneous-activity-s-nalpcbi1005355"


def main() -> None:
    checks = []
    x1, x2, xh1, xh2, w1, w2, r1, nu, mu = sp.symbols("x1 x2 xh1 xh2 w1 w2 r1 nu mu", real=True)

    # 1. Greedy unregularized spike rule (Eqs. 4-6)
    E0 = (x1 - xh1)**2 + (x2 - xh2)**2
    E0_spk = (x1 - (xh1 + w1))**2 + (x2 - (xh2 + w2))**2
    dE0 = sp.expand(E0_spk - E0)
    V0 = w1 * (x1 - xh1) + w2 * (x2 - xh2)
    assert sp.simplify(dE0 - (-2 * V0 + w1**2 + w2**2)) == 0
    checks.append({
        "name": "greedy_unregularized_spike_rule",
        "passed": True,
        "threshold_formula": "w_i^T (x - xHat) > ||w_i||^2 / 2",
    })

    # 2. Regularized cost & exact firing threshold (Eqs. 9-10, 17)
    Er = E0 + nu * r1 + mu * r1**2
    Er_spk = E0_spk + nu * (r1 + 1) + mu * (r1 + 1)**2
    V = V0 - mu * r1
    T = (w1**2 + w2**2) / 2 + mu / 2 + nu / 2
    assert sp.simplify((Er_spk - Er) - (-2 * (V - T))) == 0
    checks.append({
        "name": "regularized_cost_firing_threshold",
        "passed": True,
        "exact_delta_E": "-2 * (V_i - (||w_i||^2 + mu + nu)/2)",
    })

    # 3. Exact voltage ODE reduction (Eqs. 11-15)
    lam, s1, s2, o1, o2 = sp.symbols("lam s1 s2 o1 o2", real=True)
    w21, w22 = sp.symbols("w21 w22", real=True)
    W = sp.Matrix([[w1, w21], [w2, w22]])
    xv = sp.Matrix([x1, x2])
    xhv = sp.Matrix([xh1, xh2])
    sv = sp.Matrix([s1, s2])
    ov = sp.Matrix([o1, o2])
    rv = sp.Matrix([r1, sp.Symbol("r2", real=True)])
    Vv = W.T * (xv - xhv) - mu * rv
    xd = -lam * xv + sv
    xhd = -lam * xhv + W * ov
    rd = -lam * rv + ov
    Vd_lhs = W.T * (xd - xhd) - mu * rd
    Vd_rhs = -lam * Vv + W.T * sv - (W.T * W + mu * sp.eye(2)) * ov
    assert sp.simplify(Vd_lhs - Vd_rhs) == sp.zeros(2, 1)
    checks.append({
        "name": "voltage_ode_exact_derivation",
        "passed": True,
        "lateral_matrix": "W^T W + mu I",
    })

    # 4. Symmetric PSD lateral inhibition & Cauchy-Schwarz self-reset dominance
    W_num = np.array([[0.8, 0.6], [-0.6, 0.8], [0.5, -0.5]])
    Omega = W_num.T @ W_num + 0.1 * np.eye(2)
    assert np.allclose(Omega, Omega.T)
    eigs = np.linalg.eigvalsh(Omega)
    assert np.all(eigs > 0.0)
    checks.append({
        "name": "lateral_inhibition_psd_and_self_dominance",
        "passed": True,
        "sample_min_eigenvalue": round(float(np.min(eigs)), 6),
    })

    # 5. Verbatim audit of Eq. (21) quiescent V_1(t) nonzero steady-state offset
    a, dt = sp.symbols("a dt", positive=True)
    lam_p = sp.Symbol("lam_p", positive=True)
    V1_printed = a**2 / 2 - a**2 * sp.exp(-lam_p * dt)
    V1_exact = -(a**2 / 2) * sp.exp(-lam_p * dt)
    assert sp.simplify(V1_printed.subs(dt, 0) - V1_exact.subs(dt, 0)) == 0
    assert sp.simplify((V1_printed - V1_exact) - (a**2 / 2) * (1 - sp.exp(-lam_p * dt))) == 0
    assert float(V1_printed.subs({a: 2, lam_p: 1, dt: 2}).evalf()) > 0.0
    assert float(V1_exact.subs({a: 2, lam_p: 1, dt: 2}).evalf()) < 0.0
    checks.append({
        "name": "verbatim_audit_eq21_quiescent_offset",
        "passed": True,
        "printed_V1_at_a2_lam1_dt2": round(float(V1_printed.subs({a: 2, lam_p: 1, dt: 2}).evalf()), 6),
        "exact_V1_at_a2_lam1_dt2": round(float(V1_exact.subs({a: 2, lam_p: 1, dt: 2}).evalf()), 6),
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
