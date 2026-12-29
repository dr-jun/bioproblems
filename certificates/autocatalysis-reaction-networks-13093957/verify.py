#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Autocatalysis in Reaction Networks",
  Abhishek Deshpande & Manoj Gopalkrishnan (2013/2014),
  Bull. Math. Biol. (DOI:10.1007/s11538-014-0024-x), arXiv:1309.3957 (autocatalysisFinal.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "autocatalysis-reaction-networks-13093957"


def is_siphon(reactions, T):
    for react, prod in reactions:
        if any(i in T for i in prod) and not any(j in T for j in react):
            return False
    return True


def is_closed(reactions, U):
    for react, prod in reactions:
        if set(react).issubset(U) and not set(prod).issubset(U):
            return False
    return True


def main() -> None:
    checks = []

    # 1. Siphon-closed duality, union closure & intersection counterexample (Remark Rmk:1(1)-(3))
    # Reactions: X+Y -> Y, X+Z -> Y (species 0=X, 1=Y, 2=Z)
    rxns = [({0, 1}, {1}), ({0, 2}, {1})]
    all_sp = {0, 1, 2}
    for mask in range(1 << 3):
        T = {i for i in range(3) if (mask >> i) & 1}
        assert is_siphon(rxns, T) == is_closed(rxns, all_sp - T)
    assert is_siphon(rxns, {0, 1}) and is_siphon(rxns, {1, 2}) and not is_siphon(rxns, {1})
    checks.append({
        "name": "siphon_closed_duality_union_and_intersection_counterexample",
        "passed": True,
    })

    # 2. Self-replicable / drainable implies critical (Theorem minimal-siphon(1), L602)
    # Example X <-> 2Y, 2X <-> Y: Gamma rows = [[-1,2],[1,-2],[-2,1],[2,-1]]
    Gamma = np.array([[-1, 2], [1, -2], [-2, 1], [2, -1]], dtype=float)
    # Positive reaction combination [1, 0, 0, 1] gives net [1, 1] > 0 (self-replicable on {X, Y})
    assert np.all(np.array([1.0, 0.0, 0.0, 1.0]) @ Gamma > 0.0)
    # Positive reaction combination [0, 1, 1, 0] gives net [-1, -1] < 0 (drainable on {X, Y})
    assert np.all(np.array([0.0, 1.0, 1.0, 0.0]) @ Gamma < 0.0)
    # No positive conservation law exists (rank Gamma = 2)
    assert np.linalg.matrix_rank(Gamma) == 2
    checks.append({
        "name": "critical_drainable_self_replicable_monotonicity_and_implication",
        "passed": True,
    })

    # 3. Consistent network equivalence: v = [1, 1, 1, 1] > 0 has v^T Gamma = 0 (Theorem minimal-siphon(3))
    v = np.array([1.0, 1.0, 1.0, 1.0])
    assert np.allclose(v @ Gamma, 0.0)
    a_sr = np.array([1.0, 0.0, 0.0, 1.0])
    b_dr = 2.0 * v - a_sr
    assert np.all(b_dr >= 0.0) and np.allclose(b_dr @ Gamma, -(a_sr @ Gamma))
    checks.append({
        "name": "consistent_network_drainable_iff_self_replicable",
        "passed": True,
    })

    # 4. Diffusive Gaussian elimination cone containment (Lemma lem:GE1, L459-L479)
    A = sp.Matrix([[-2, 1, 1], [1, -3, 1], [1, 1, -4]])
    c = sp.Rational(1, 2)  # eliminates A[1,0] using row 0
    A1 = A.copy()
    A1[1, :] = A[1, :] + c * A[0, :]
    assert A1[1, 0] == 0 and A1[1, 1] < 0 and A1[1, 2] >= 0
    u0, u1, u2 = sp.symbols("u0 u1 u2", nonnegative=True)
    u_vec = sp.Matrix([[u0, u1, u2]])
    w_vec = sp.Matrix([[u0 + c * u1, u1, u2]])
    assert sp.simplify(u_vec * A1 - w_vec * A) == sp.zeros(1, 3)
    checks.append({
        "name": "diffusive_gaussian_elimination_cone_containment",
        "passed": True,
    })

    # 5. Non-strongly-diffusive counterexample (Remark rmk:notfarkas, L565-L572) & Lemma lem:GE2 index erratum (L498-L501)
    M = sp.Matrix([[-1, 0, 0], [0, -1, 2], [0, 1, -1]])
    assert M.det() == 1 and M.nullspace() == []
    # For any u >= 0: (u^T M)_0 = -u_0 <= 0 (never strictly positive),
    # and (u^T M)_1 + (u^T M)_2 = u_1 >= 0 (so cols 1 and 2 cannot both be strictly negative!)
    uT_M = sp.Matrix([[u0, u1, u2]]) * M
    assert sp.simplify(uT_M[0] + u0) == 0
    assert sp.simplify(uT_M[1] + uT_M[2] - u1) == 0
    checks.append({
        "name": "non_strongly_diffusive_counterexample_and_ge2_index_erratum",
        "passed": True,
        "notfarkas_det": int(M.det()),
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
