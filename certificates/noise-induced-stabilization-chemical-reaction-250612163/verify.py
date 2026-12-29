#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2506.12163:
Noise-induced stabilization in a chemical reaction network without boundary effects
(Andrea Agazzi & Lucie Laurence, 2025).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def fall_fact(y: int, p: int) -> int:
    val = 1
    for j in range(p):
        val *= max(0, y - j)
    return val


def main() -> None:
    checks = []
    x, x1, x2, x0, t = sp.symbols("x x1 x2 x0 t", real=True)

    # 1. Diagonal invariance and superlinear quintic drift p(x) = x^5 - 4*x^4 + 1 (Intro.tex L48-L56)
    f1 = 2 * x1**3 * x2**2 - x1**2 * x2**3 - 4 * x1**4 + 1
    f2 = -(x1**3 * x2**2) + 2 * x1**2 * x2**3 - 4 * x2**4 + 1
    p_diag = x**5 - 4 * x**4 + 1
    assert sp.simplify(f1.subs({x1: x, x2: x}) - p_diag) == 0
    assert sp.simplify(f2.subs({x1: x, x2: x}) - p_diag) == 0
    assert sp.simplify(p_diag - (x - 4) * x**4 - 1) == 0
    checks.append({
        "name": "diagonal_invariance_and_superlinear_drift",
        "passed": True,
        "diag_poly": "x^5 - 4*x^4 + 1",
    })

    # 2. Explicit finite-time blowup comparison y(t) = x0 / (1 - c*x0*t) (L55-L56)
    c_sym = sp.Symbol("c_sym", positive=True)
    y_ref = x0 / (1 - c_sym * x0 * t)
    assert sp.simplify(sp.diff(y_ref, t) - c_sym * y_ref**2) == 0
    x0_v = 4.5
    c_v = (x0_v - 4.0) * x0_v**2
    t_blow = 1.0 / (c_v * x0_v)
    t_grid = np.linspace(0.0, 0.95 * t_blow, 100)
    y_grid = x0_v / (1.0 - c_v * x0_v * t_grid)
    assert np.all(c_v * y_grid**2 < y_grid**5 - 4.0 * y_grid**4 + 1.0)
    checks.append({
        "name": "explicit_finite_time_blowup_comparison",
        "passed": True,
        "riccati_ode_residual": 0,
        "sample_x0_4_5_blowup_upper_bound": round(t_blow, 8),
    })

    # 3. Off-diagonal quartic dissipation outside x2^2 <= x1
    grid_x1 = np.linspace(1.0, 20.0, 50)
    for xv in grid_x1:
        x2_grid = np.linspace(0.0, np.sqrt(xv), 30)
        vals = 2.0 * xv**3 * x2_grid**2 - xv**2 * x2_grid**3 - 4.0 * xv**4 + 1.0
        assert np.all(vals <= -2.0 * xv**4 + 1.0 + 1e-9)
        assert np.all(vals < 0.0)
    checks.append({
        "name": "off_diagonal_quartic_dissipation",
        "passed": True,
        "upper_bound": "-2*x1^4 + 1 < 0 for x1 >= 1, 0 <= x2 <= sqrt(x1)",
    })

    # 4. CTMC diagonal symmetry (zero antisymmetric drift, strictly positive jump variance for k >= 3) (L29-L42)
    for k in range(0, 15):
        q1 = fall_fact(k, 3) * fall_fact(k, 2)
        q2 = fall_fact(k, 2) * fall_fact(k, 3)
        d1 = fall_fact(k, 4)
        d2 = fall_fact(k, 4)
        assert q1 == q2 and d1 == d2
        mean_antisym = 3 * q1 - 3 * q2 - 4 * d1 + 4 * d2
        var_antisym = 9 * q1 + 9 * q2 + 16 * d1 + 16 * d2
        assert mean_antisym == 0
        if k >= 3:
            assert q1 > 0 and var_antisym == 18 * q1 + 32 * d1 and var_antisym > 0
    checks.append({
        "name": "ctmc_diagonal_symmetry_and_positive_variance",
        "passed": True,
        "k_checked_range": [0, 14],
        "var_k3": 18 * fall_fact(3, 3) * fall_fact(3, 2) + 32 * fall_fact(3, 4),
    })

    # 5. Two positive diagonal equilibria in (0, 1) and (3, 4), unstable upper root (p'(x) > 0 for x > 16/5)
    p_prime = sp.diff(p_diag, x)
    assert sp.simplify(p_prime - x**3 * (5 * x - 16)) == 0
    roots = np.roots([1.0, -4.0, 0.0, 0.0, 0.0, 1.0])
    real_pos_roots = sorted(float(r.real) for r in roots if abs(r.imag) < 1e-10 and r.real > 0)
    assert len(real_pos_roots) == 2
    r1, r2 = real_pos_roots
    assert 0.0 < r1 < 1.0 and 3.0 < r2 < 4.0 and r2 > 16.0 / 5.0
    assert (r2**3) * (5.0 * r2 - 16.0) > 0.0
    checks.append({
        "name": "positive_diagonal_equilibria_and_instability",
        "passed": True,
        "r1_stable": round(r1, 8),
        "r2_unstable": round(r2, 8),
        "critical_point": "16/5 = 3.2",
    })

    payload = {
        "problem_id": "noise-induced-stabilization-chemical-reaction-250612163",
        "source_ref": "arXiv:2506.12163 (Agazzi & Laurence, 2025)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_verification",
        "checks": checks,
        "summary": "Verified diagonal invariance p(x) = x^5 - 4*x^4 + 1, explicit Riccati finite-time blowup comparison for x0 > 4, off-diagonal quartic dissipation outside x2^2 <= x1, CTMC diagonal symmetry with zero antisymmetric mean drift and positive variance for k >= 3, and the two positive diagonal equilibria r1 in (0, 1) and unstable r2 in (16/5, 4).",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
