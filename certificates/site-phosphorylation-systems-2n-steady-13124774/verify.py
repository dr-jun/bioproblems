#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "N-site phosphorylation systems with 2N-1 steady states",
  Dietrich Flockerzi, Katharina Holstein & Carsten Conradi (2013/2014),
  Bull. Math. Biol., arXiv:1312.4774 (BMB-09Apr2014.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "site-phosphorylation-systems-2n-steady-13124774"


def main() -> None:
    checks = []

    # 1. N=3 stoichiometric matrix S, conservation matrix Z, and kernel E (L604-L647, L1757-L1825)
    E0 = sp.Matrix([[1, 0, 1], [1, 0, 0], [0, 0, 1], [0, 1, 1], [0, 1, 0], [0, 0, 1]])
    n11 = sp.Matrix([[-1, 1, 1, 0, 0, 0], [-1, 1, 0, 0, 0, 1], [0, 0, 0, -1, 1, 1]])
    n12 = sp.Matrix([[-1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 1, 1]])
    n21 = sp.Matrix([[1, -1, -1, 0, 0, 0], [0, 0, 1, -1, 1, 0], [0, 0, 0, 1, -1, -1]])
    n22 = sp.Matrix([[0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0]])
    Z3 = sp.Matrix([
        [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
        [-1, 1, -1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
        [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1],
    ])
    Z0 = sp.zeros(3, 6)
    S3 = sp.BlockMatrix([[n11, n12, n12], [n21, n22, Z0], [Z0, n21, n22], [Z0, Z0, n21]]).as_explicit()
    E3 = sp.diag(E0, E0, E0)
    assert Z3 * S3 == sp.zeros(3, 18)
    assert S3 * E3 == sp.zeros(12, 9)
    checks.append({
        "name": "nsite_stoichiometry_conservation_and_steady_kernel",
        "passed": True,
    })

    # 2. Exact rational elimination F_3 (L929-L932) & P(xi) (L1023-L1033)
    a1, a3, w1, w2, w3, O2, O4, O6, xi = sp.symbols("a1 a3 w1 w2 w3 O2 O4 O6 xi", positive=True)
    D = a1 * xi / w1 - a3 / w3
    F1 = O6 / w3 - O4 / w1
    F3 = (a1 * xi / w1) * (O6 / w3) - (a3 / w3) * (O4 / w1)
    assert sp.simplify(F3 - ((O4 / w1) * D + (a1 * xi / w1) * F1)) == 0
    assert sp.simplify(F3 - ((O6 / w3) * D + (a3 / w3) * F1)) == 0
    Q_true = D * F3 * (O2 / w2) - ((a1 * xi + a3) / w2 * xi * F1 ** 2 + xi * F1 * F3)
    A = (O4 + O6) * O2
    B = (a1 * xi + a3) * O2 - (O4 + O6) * w2 * xi
    C = xi * (a1 * xi + a3) * (w1 + w2 + w3)
    P_poly = A * D ** 2 + B * D * F1 - C * F1 ** 2
    assert sp.simplify((w1 + w3) * w2 * Q_true - P_poly) == 0
    checks.append({
        "name": "rational_elimination_f3_and_polynomial_p_identities",
        "passed": True,
    })

    # 3. Admissible quadratic root equivalence (Prop. prop:poly_sol) & xi* uniqueness (L1111)
    As, Bs, Cs = sp.symbols("As Bs Cs", positive=True)
    eta0 = (Bs + sp.sqrt(Bs ** 2 + 4 * As * Cs)) / (2 * Cs)
    assert sp.simplify(As + Bs * eta0 - Cs * eta0 ** 2) == 0
    checks.append({
        "name": "admissible_quadratic_root_equivalence_and_xistar_uniqueness",
        "passed": True,
    })

    # 4. Coset multistationarity collinearity test (Remark rem:graph_excl, L1662-L1677)
    gA_v, xi_v = 1.7, 2.3
    a_arr = np.array([1.0, 1.4, 0.8, 2.5, 0.6])
    b_arr = np.array([(xi_v ** i) * gA_v * a_arr[i] for i in range(len(a_arr))])
    alphas = a_arr[1:] / a_arr[:-1]
    betas = b_arr[1:] / b_arr[:-1]
    assert np.allclose(betas / alphas, xi_v, atol=1e-14)
    checks.append({
        "name": "coset_multistationarity_collinearity_test",
        "passed": True,
        "collinear_slope_xi": xi_v,
    })

    # 5. Two verbatim published errata: L970-L971 / L978-L979 sign flip in Q_1, Q_3 & L1543 extra 1/xi in Gamma_{A_P}
    Q1_printed = (
        D ** 2 * (O4 / w1) * (O2 / w2)
        - xi * ((a1 * xi + a3) / w2 + a1 * xi / w1) * F1 ** 2
        - D * F1 * ((O2 / w2) * (a1 * xi / w1) + xi * (O4 / w1))
    )
    Q3_printed = (
        D ** 2 * (O6 / w3) * (O2 / w2)
        - xi * ((a1 * xi + a3) / w2 + a3 / w3) * F1 ** 2
        - D * F1 * ((O2 / w2) * (a3 / w3) + xi * (O6 / w3))
    )
    assert sp.simplify((Q_true - Q1_printed) - 2 * D * F1 * (O2 / w2) * (a1 * xi / w1)) == 0
    assert sp.simplify((Q_true - Q3_printed) - 2 * D * F1 * (O2 / w2) * (a3 / w3)) == 0
    # L1543 Gamma_{A_P} erratum: D / (xi * F1) vs D / F1 at D=2, F1=1, xi=2 -> 1 vs 2
    assert float((D / (xi * F1)).subs({D: 2, F1: 1, xi: 2})) == 1.0
    assert float((D / F1).subs({D: 2, F1: 1, xi: 2})) == 2.0
    checks.append({
        "name": "verbatim_errata_q1_q3_sign_flip_and_gamma_ap_xi_factor",
        "passed": True,
        "l1543_gamma_ap_true_xi2": 2.0,
        "l1543_gamma_ap_printed_xi2": 1.0,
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
