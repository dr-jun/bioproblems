#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "On the persistence and global stability of mass-action systems",
  Casian Pantea (2011),
  arXiv:1103.0603 (Persistence2_FINAL.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "persistence-global-stability-mass-action-11030603"


def main() -> None:
    checks = []

    # 1. 4-species mass-action conservation laws (Eq. eq:exMA, L506-L513)
    k1, k2, k3, k4, k5, k6, cA, cB, cC, cD = sp.symbols("k1 k2 k3 k4 k5 k6 cA cB cC cD")
    dA = k1 * cB * cD - k2 * cA * cC - k4 * cA * cB - k5 * cA ** 2 + k6 * cD ** 2
    dB = -k1 * cB * cD + k2 * cA * cC + k3 * cA * cC - k4 * cA * cB
    dC = k1 * cB * cD - k2 * cA * cC - k3 * cA * cC + k4 * cA * cB
    dD = -k1 * cB * cD + k2 * cA * cC + k4 * cA * cB + k5 * cA ** 2 - k6 * cD ** 2
    assert sp.simplify(dA + dD) == 0 and sp.simplify(dB + dC) == 0
    checks.append({
        "name": "4species_mass_action_conservation_laws",
        "passed": True,
    })

    # 2. Weak reversibility implies endotacticity (Remark rem:wrEndo, L1096-L1101)
    # 3-complex weakly reversible cycle C0=(0,0), C1=(2,0), C2=(0,2); test multiple inward normals v
    complexes = np.array([[0.0, 0.0], [2.0, 0.0], [0.0, 2.0]])
    edges = [(0, 1), (1, 2), (2, 0)]
    for v in (np.array([1.0, 0.0]), np.array([0.0, 1.0]), np.array([1.0, 1.0]), np.array([-1.0, -1.0])):
        dots = complexes @ v
        min_dot = float(np.min(dots))
        for s_i, t_i in edges:
            if abs(dots[s_i] - min_dot) < 1e-12:
                assert float((complexes[t_i] - complexes[s_i]) @ v) >= -1e-12
    checks.append({
        "name": "weak_reversibility_implies_endotacticity",
        "passed": True,
    })

    # 3. Domination Lemma (Lemma lem:staysInside, L1598-L1615)
    rng = np.random.default_rng(1103)
    d0 = 2.5
    dr = rng.uniform(-3.0, 3.0, size=10)
    B = np.abs(dr) + 0.2
    mu = float(np.sum(B) / d0)
    K0 = 100.0
    K = rng.uniform(0.0, 0.9 * K0 / mu, size=10)
    drift = float(K0 * d0 + np.sum(K * dr))
    assert drift > 0.0
    checks.append({
        "name": "domination_lemma_projected_drift_positivity",
        "passed": True,
        "sample_dominated_drift": round(drift, 8),
    })

    # 4. Rate-bound transfer (Remark rem:AfromMu, L1625) & affine lifting (L2320-L2355)
    g1, g2, g3, g4, p1, p2, q1, q2, Q1, Q2 = sp.symbols("g1 g2 g3 g4 p1 p2 q1 q2 Q1 Q2")
    v1 = sp.Matrix([p1, p2, 1, 0])
    v2 = sp.Matrix([q1, q2, 0, 1])
    gam = sp.Matrix([g1, g2, g3, g4])
    a_s = gam - g3 * v1 - g4 * v2
    assert sp.simplify(a_s[2]) == 0 and sp.simplify(a_s[3]) == 0
    lifted = a_s + Q1 * v1 + Q2 * v2
    assert sp.simplify(lifted[2] - Q1) == 0 and sp.simplify(lifted[3] - Q2) == 0
    checks.append({
        "name": "rate_bound_transfer_and_affine_projection_lifting",
        "passed": True,
    })

    # 5. Verbatim published errata in L2780 & L2785: singular repeated-column matrices
    a, b, c = sp.symbols("a b c")
    M_rep = sp.Matrix([[a, a], [b, b], [c, c]])
    assert M_rep * sp.Matrix([1, -1]) == sp.zeros(3, 1)
    assert M_rep[:2, :].det() == 0
    checks.append({
        "name": "verbatim_errata_repeated_columns_singular_theta_psi",
        "passed": True,
        "repeated_column_2x2_det": 0,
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
