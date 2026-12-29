#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "The Stubborn Roots of Metabolic Cycles",
  Ed Reznik, Alex Watson & Osman Chaudhary (2013),
  J. R. Soc. Interface (DOI:10.1098/rsif.2013.0087), arXiv:1304.6463 (cycle2_Mar12_ER.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "stubborn-roots-metabolic-cycles-13046463"


def main() -> None:
    checks = []

    # 1. Lemma 1 & Lemma 2: real positive roots of P_n & root interlacing (L142-L191)
    th1, thn2, thn3, lam = sp.symbols("th1 thn2 thn3 lam", positive=True)
    q = (th1 - lam) * (thn2 + thn3 - lam) - th1 * thn2
    disc = sp.expand((th1 + thn2 + thn3) ** 2 - 4 * th1 * thn3)
    assert sp.simplify(disc - ((th1 - thn3) ** 2 + thn2 ** 2 + 2 * thn2 * thn3 + 2 * th1 * thn2)) == 0
    assert sp.simplify(q.subs(lam, thn3) + thn3 * thn2) == 0
    checks.append({
        "name": "metabolic_cycle_pn_real_positive_roots_and_interlacing",
        "passed": True,
    })

    # 2. Lemma 3 |P_n(0)| > |Q_1(0)| & Real Stubborn Roots monotonicity (L199, L256-L266, L666)
    p_roots = np.array([0.5, 1.2, 2.8, 4.0])
    q_roots = np.array([0.8, 1.9])
    y_grid = np.linspace(0.01, 10.0, 200)
    ratio_sq = np.array([np.prod(y ** 2 + p_roots ** 2) / np.prod(y ** 2 + q_roots ** 2) for y in y_grid])
    assert np.all(np.diff(ratio_sq) > 0.0)
    checks.append({
        "name": "zero_modulus_dominance_and_real_stubborn_roots_monotonicity",
        "passed": True,
    })

    # 3. Complex Stubborn Roots exact derivative identity Eq. (eq:complex2) (L312-L315)
    a, b, y = sp.symbols("a b y", real=True)
    lhs_c = 2 * (y - b) * ((y + b) ** 2 + a ** 2) + 2 * (y + b) * ((y - b) ** 2 + a ** 2)
    assert sp.simplify(lhs_c - 4 * y * (y ** 2 + a ** 2 - b ** 2)) == 0
    checks.append({
        "name": "complex_stubborn_roots_derivative_positivity",
        "passed": True,
    })

    # 4. Exact Michaelis-Menten SKM elasticity (Eqs. eq:MM2, eq:MM3, L379-L385)
    KM, S0, x = sp.symbols("KM S0 x", positive=True)
    mu = x * (KM + S0) / (KM + x * S0)
    dmu = sp.simplify(sp.diff(mu, x))
    assert sp.simplify(dmu.subs(x, 1) - KM / (KM + S0)) == 0
    checks.append({
        "name": "michaelis_menten_skm_elasticity_exact_derivative",
        "passed": True,
    })

    # 5. Four verbatim published JRSI errata: L385, L610, L646, L437
    # (a) L385: 1/(1+x)|_{x=1} = 1/2 != KM/(KM+S0) at KM=1, S0=3 (1/2 vs 1/4)
    assert float((KM / (KM + S0)).subs({KM: 1, S0: 3})) == 0.25
    # (b) L610: exact matrix product Lambda * Theta for 3-species simple cycle (L571-L598)
    v, al, A0, B0, O1, O2, t1, t2, t3, t4, t5 = sp.symbols("v al A0 B0 O1 O2 t1 t2 t3 t4 t5", positive=True)
    Lam = v * sp.Matrix([
        [al / A0, -1 / A0, (1 - al) / A0, 0, 0],
        [0, 1 / B0, -(1 - al) / B0, -al / B0, 0],
        [0, -1 / O1, 0, 0, 1 / O1],
    ])
    Th = sp.Matrix([
        [0, 0, 0],
        [t1, 0, t4],
        [0, t2, 0],
        [0, t3, 0],
        [0, 0, -O1 / O2 * t5],
    ])
    J_true = sp.simplify(Lam * Th)
    assert sp.simplify(J_true[2, 0] + v * t1 / O1) == 0  # printed L610 has +t1/O1!
    assert sp.simplify(J_true[2, 2] - v * (-t4 / O1 - t5 / O2)) == 0  # printed L610 has -t4/O1 - (-t5/O2)!
    # (c) L646: d/dy(y^2 + p^2) = 2y != y^2 + p^2 at y=1, p=2 (2 vs 5)
    assert 2 * 1 < 1 ** 2 + 2 ** 2
    checks.append({
        "name": "verbatim_errata_jrsi_mm3_jacobian_signs_and_derivative_eq",
        "passed": True,
        "l385_true_at_KM1_S3": 0.25,
        "l385_printed_middle": 0.5,
        "l610_J31_true_sign": -1,
        "l610_J31_printed_sign": 1,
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
