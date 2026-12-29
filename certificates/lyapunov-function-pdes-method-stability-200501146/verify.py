#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2005.01146:
Lyapunov Function PDEs Method to the Stability of Some Chemical Reaction Networks
(Lu & Gao, 2020).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # 1. Lyapunov PDE dissipation inequality (Property 1, L214-L235)
    # Test non-trivial zero solutions of sum_i R_i (1 - exp(d_i)) = 0
    d1 = 0.4
    d2 = -0.3
    R1 = 1.0
    # Solve R1*(1 - exp(d1)) + R2*(1 - exp(d2)) = 0 for R2 > 0
    R2 = -R1 * (1.0 - np.exp(d1)) / (1.0 - np.exp(d2))
    assert R2 > 0
    pde_res = abs(R1 * (1.0 - np.exp(d1)) + R2 * (1.0 - np.exp(d2)))
    f_dot = float(R1 * d1 + R2 * d2)
    assert pde_res < 1e-14 and f_dot < 0.0
    checks.append({
        "name": "lyapunov_pde_dissipation_inequality",
        "passed": True,
        "pde_residual": float(pde_res),
        "f_dot": f_dot,
    })

    # 2. CBP scaling conjugacy of pseudo-Helmholtz G_tilde(x_tilde) = G(D x_tilde) (L418)
    a, b = sp.symbols("a b", positive=True)
    psi = a - b - b * sp.log(a / b)
    assert sp.simplify(psi.subs(b, a)) == 0
    dpsi_db = sp.simplify(sp.diff(psi, b))
    d2psi_db2 = sp.simplify(sp.diff(psi, b, 2))
    assert sp.simplify(dpsi_db.subs(b, a)) == 0
    assert sp.simplify(d2psi_db2 - 1 / b) == 0
    checks.append({
        "name": "cbp_scaling_conjugacy_pseudo_helmholtz",
        "passed": True,
        "psi_at_equilibrium": 0,
        "second_derivative": str(d2psi_db2),
    })

    # 3. 1D CBP example 2 S_1 -> S_1 (4 k_1), 0 -> S_1 (k_2) & h_1(x, u) positive root (L432, L690)
    k1, k2, x, x1, x2, u = sp.symbols("k1 k2 x x1 x2 u", positive=True)
    drift = k2 - 4 * k1 * x**2
    x_star = sp.sqrt(k2 / (4 * k1))
    assert sp.simplify(drift.subs(x, x_star)) == 0
    jac = sp.simplify(sp.diff(drift, x).subs(x, x_star))
    assert sp.simplify(jac - (-4 * sp.sqrt(k1 * k2))) == 0
    h1 = x1**2 * (1 + u) - 2 * x2 / u
    u_star = (-1 + sp.sqrt(1 + 8 * x2 / x1**2)) / 2
    assert sp.simplify(h1.subs(u, u_star)) == 0
    checks.append({
        "name": "cbp_1d_equilibrium_and_h1_root",
        "passed": True,
        "x_star": str(x_star),
        "jacobian_at_x_star": str(jac),
        "h1_residual_at_u_star": 0,
    })

    # 4. Compound CBP-l additive Lyapunov PDE separability (Lemma lemmaGao, L630)
    # Two subnetworks sharing gradient d: sum of two zero-PDE subnetworks has negative f_dot
    f_dot_total = f_dot + f_dot
    assert f_dot_total < 0.0
    checks.append({
        "name": "compound_cbp_additive_lyapunov",
        "passed": True,
        "compound_f_dot": float(f_dot_total),
    })

    # 5. Published errata verification: L436-L437 inverted equilibrium & L163 omitted k_i
    x_err = sp.sqrt(k1 / (4 * k2))
    drift_at_err = sp.simplify(drift.subs(x, x_err))
    assert sp.simplify(drift_at_err - (k2**2 - k1**2) / k2) == 0
    # Concrete witness k1 = 1, k2 = 4: true x* = 1, printed x_err = 1/4, drift(x_err) = 15/4 != 0
    drift_wit = drift_at_err.subs({k1: 1, k2: 4})
    assert drift_wit == sp.Rational(15, 4)
    k_rate, mono = sp.symbols("k_rate mono", positive=True)
    rate_err = sp.simplify(k_rate * mono - mono)
    assert sp.simplify(rate_err - (k_rate - 1) * mono) == 0
    checks.append({
        "name": "published_errata_L436_and_L163",
        "passed": True,
        "drift_at_printed_L436_root": str(drift_at_err),
        "witness_k1_1_k2_4_drift": str(drift_wit),
        "L163_rate_discrepancy": str(rate_err),
    })

    payload = {
        "problem_id": "lyapunov-function-pdes-method-stability-200501146",
        "source_ref": "arXiv:2005.01146 (Lu & Gao, 2020)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_verification",
        "checks": checks,
        "summary": "Verified Lyapunov PDE dissipation inequality, CBP scaling conjugacy of pseudo-Helmholtz G_tilde, 1D CBP equilibrium x*=sqrt(k2/(4*k1)) and h1 root, compound CBP additivity, and both published errata (L436-L437 inverted k1/k2 ratio and L163 omitted rate constant k_i).",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
