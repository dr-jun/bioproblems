#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2510.13156:
Bifurcation of spiking oscillations from a center in resonate-and-fire neurons
(Makarenkov, Bezaire & Hasselmo, 2025).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []
    t, k1, k2, a0, b0, hbar = sp.symbols("t k1 k2 a0 b0 hbar", real=True)
    omega = sp.symbols("omega", positive=True)

    # 1. Fundamental matrix Omega(t), determinant = 1, derivatives at 0 and T0 = 2*pi/omega
    Omega = sp.Matrix([
        [sp.cos(omega * t), (k1 / omega) * sp.sin(omega * t)],
        [(k2 / omega) * sp.sin(omega * t), sp.cos(omega * t)],
    ])
    det_expr = sp.simplify(Omega.det().subs(k1 * k2, -omega**2))
    assert det_expr == 1
    Omega_p = Omega.diff(t)
    Omega_pp = Omega_p.diff(t)
    T0 = 2 * sp.pi / omega
    Omega_0 = Omega.subs(t, 0)
    Omega_p0 = sp.simplify(Omega_p.subs(t, 0))
    Omega_pp_T0 = sp.simplify(Omega_pp.subs(t, T0))
    assert Omega_0 == sp.eye(2)
    assert Omega_p0 == sp.Matrix([[0, k1], [k2, 0]])
    assert Omega_pp_T0 == sp.Matrix([[-omega**2, 0], [0, -omega**2]])
    checks.append({
        "name": "fundamental_matrix_det_and_derivatives",
        "passed": True,
        "det": str(det_expr),
        "Omega_pp_T0_diag": [str(Omega_pp_T0[0, 0]), str(Omega_pp_T0[1, 1])],
    })

    # 2. Theorem neuronthm Floquet multiplier rho0 stability (L278-L291)
    rho0 = (hbar**2 + b0 / a0**2) / (hbar**2 - b0 / a0**2)
    diff_sq = sp.factor(1 - rho0**2)
    # 1 - rho0^2 = -4 * a0^2 * b0 * hbar^2 / (a0^2 * hbar^2 - b0)^2 > 0 iff b0 < 0
    expected_diff_sq = -4 * a0**2 * b0 * hbar**2 / (a0**2 * hbar**2 - b0) ** 2
    assert sp.simplify(diff_sq - expected_diff_sq) == 0
    # Numerical sweep confirming |rho0| < 1 for b0 < 0 and |rho0| > 1 for b0 > 0
    for a_v in [0.5, 1.0, 2.5]:
        for h_v in [-1.5, 0.5, 2.0]:
            for b_v in [-3.0, -1.0, -0.1]:
                r = (h_v**2 + b_v / a_v**2) / (h_v**2 - b_v / a_v**2)
                assert abs(r) < 1.0
            for b_v in [0.1, 1.0, 3.0]:
                if abs(h_v**2 - b_v / a_v**2) > 1e-9:
                    r = (h_v**2 + b_v / a_v**2) / (h_v**2 - b_v / a_v**2)
                    assert abs(r) > 1.0
    checks.append({
        "name": "theorem_neuronthm_floquet_stability",
        "passed": True,
        "one_minus_rho0_sq": str(expected_diff_sq),
    })

    # 3. Poincare discriminant identity Eq. (lastin) (L500-L501) and inversion
    disc = sp.expand((hbar**2 + b0 / a0**2) ** 2 - 4 * b0 * hbar**2 / a0**2)
    rhs_disc = sp.expand((hbar**2 - b0 / a0**2) ** 2)
    assert sp.simplify(disc - rhs_disc) == 0
    b0_inv = sp.simplify(a0**2 * hbar**2 * (rho0 - 1) / (rho0 + 1))
    assert sp.simplify(b0_inv - b0) == 0
    checks.append({
        "name": "poincare_discriminant_and_inversion",
        "passed": True,
        "discriminant_factored": "(hbar^2 - b0/a0^2)^2",
    })

    # 4. Single-impact condition (condition2, L279) and concrete stable witness
    si = (3 * hbar**2 + b0 / a0**2) / (2 * hbar)
    rho_wit = sp.Rational((sp.Rational(1, 2) ** 2 + (-1)), (sp.Rational(1, 2) ** 2 - (-1)))
    si_wit = sp.Rational(3 * sp.Rational(1, 2) ** 2 + (-1), 1) / (2 * sp.Rational(1, 2))
    assert abs(rho_wit) == sp.Rational(3, 5) and abs(rho_wit) < 1
    assert si_wit == sp.Rational(-1, 4) and si_wit < 0
    checks.append({
        "name": "single_impact_condition_and_witness",
        "passed": True,
        "witness_params": {"a0": 1, "b0": -1, "hbar": 0.5},
        "rho0_abs": float(abs(rho_wit)),
        "single_impact_val": float(si_wit),
    })

    # 5. Published L972 erratum: printed Omega''(T0)[2,2] = -omega vs true -omega^2
    true_22 = Omega_pp_T0[1, 1]
    printed_22 = -omega
    discrepancy = sp.factor(printed_22 - true_22)
    assert discrepancy == omega * (omega - 1)
    # Numerical RK4 check at k1 = 1, k2 = -4 (omega = 2, T0 = pi)
    A = np.array([[0.0, 1.0], [-4.0, 0.0]])
    w_num = 2.0
    T0_num = np.pi
    dt = T0_num / 4000.0
    Y = np.eye(2)
    for _ in range(4000):
        K1 = A @ Y
        K2 = A @ (Y + 0.5 * dt * K1)
        K3 = A @ (Y + 0.5 * dt * K2)
        K4 = A @ (Y + dt * K3)
        Y = Y + (dt / 6.0) * (K1 + 2 * K2 + 2 * K3 + K4)
    Y_pp = A @ (A @ Y)
    err_true = float(np.max(np.abs(Y_pp - np.diag([-w_num**2, -w_num**2]))))
    err_printed = float(abs(Y_pp[1, 1] - (-w_num)))
    assert err_true < 1e-10 and err_printed > 1.99
    checks.append({
        "name": "published_erratum_L972_omega_pp_22",
        "passed": True,
        "true_entry_22": str(true_22),
        "printed_entry_22": str(printed_22),
        "discrepancy": str(discrepancy),
        "rk4_error_against_true_at_omega_2": err_true,
        "rk4_error_against_printed_at_omega_2": err_printed,
    })

    payload = {
        "problem_id": "bifurcation-spiking-oscillations-center-resona-251013156",
        "source_ref": "arXiv:2510.13156 (Makarenkov, Bezaire & Hasselmo, 2025)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_rk4_verification",
        "checks": checks,
        "summary": "Verified fundamental matrix Omega(t) (det=1, Omega''(T0)=-omega^2*I), Theorem neuronthm Floquet stability |rho0|<1 iff b0<0, Poincare discriminant identity, single-impact criterion with witness, and the published L972 erratum (-omega vs -omega^2 at entry (2,2)).",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
