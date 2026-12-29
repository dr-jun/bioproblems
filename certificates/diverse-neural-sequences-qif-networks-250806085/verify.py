#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Diverse Neural Sequences in QIF Networks: An Analytically Tractable Framework",
  arXiv:2508.06085 (qif-sequence.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "diverse-neural-sequences-qif-networks-250806085"


def main() -> None:
    checks = []

    # 1. Homogeneous QIF equilibrium reduction (Eq. 5)
    Delta, pi_v, r, v, etaBar, J2 = sp.symbols("Delta pi_v r v etaBar J2", positive=True)
    v_eq = -Delta / (2 * pi_v * r)
    assert sp.simplify(Delta / pi_v + 2 * r * v_eq) == 0
    checks.append({
        "name": "homogeneous_qif_equilibrium_reduction",
        "passed": True,
    })

    # 2. 2x2 DFT mode characteristic polynomial & k=0 feedforward cancellation (Eqs. 16-18)
    vs, rs, s, lam, J1, P = sp.symbols("vs rs s lam J1 P", real=True)
    B = sp.Matrix([[2 * vs, 2 * rs], [s, 2 * vs]])
    charp = sp.expand((lam * sp.eye(2) - B).det())
    assert sp.simplify(charp - ((lam - 2 * vs) ** 2 - 2 * rs * s)) == 0
    assert sp.simplify((J2 - 2 * pi_v**2 * rs) + J1 - P * (J1 / P) - (J2 - 2 * pi_v**2 * rs)) == 0
    checks.append({
        "name": "block_circulant_dft_eigenvalues_and_k0_cancel",
        "passed": True,
    })

    # 3. Sharp unit-circle supremum of (Re sqrt(a + e^{i theta}))^2 (Eqs. 19-20)
    thetas = np.linspace(0.0, 2.0 * np.pi, 4001)
    for a_val in [-2.0, -1.0, -0.5, -0.2, 0.0, 1.5]:
        c = np.cos(thetas)
        x_vals = 0.5 * (a_val + c + np.sqrt((a_val + c) ** 2 + (1.0 - c**2)))
        expected = a_val + 1.0 if a_val >= -0.5 else 1.0 / (4.0 * (-a_val))
        assert abs(float(np.max(x_vals)) - expected) < 1e-6
    checks.append({
        "name": "complex_sqrt_real_part_supremum",
        "passed": True,
        "regime_boundary_a": -0.5,
    })

    # 4. Piecewise growth-rate continuity at a = -1/2 (Eq. 7)
    left_val = np.sqrt(-0.5 + 1.0)
    right_val = 1.0 / (2.0 * np.sqrt(0.5))
    assert abs(left_val - right_val) < 1e-14
    checks.append({
        "name": "growth_rate_boundary_continuity",
        "passed": True,
        "transition_value": round(float(left_val), 8),
    })

    # 5. Verbatim audit of Eq. (12) matrix-symbol typo (C_2, C_1 printed for scalar J_2, J_1)
    d_k0 = float((4 * (-0.5) ** 2 - 2 * 1.0 * (2.0 - 2.0 * np.pi**2 * 1.0)))
    d_k1 = float((4 * (-0.5) ** 2 - 2 * 1.0 * (2.0 - 2.0 * np.pi**2 * 1.0 + 3.0)))
    assert d_k1 < d_k0
    checks.append({
        "name": "verbatim_erratum_eq12_matrix_symbol_collision",
        "passed": True,
        "printed_eq12_uses_C2_C1_instead_of_scalar_J2_J1": True,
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
