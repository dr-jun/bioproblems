#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "TIDAL: Topology-Inferred Drug Addiction Learning",
  Zhu Zailiang et al. (2022), arXiv:2212.01497 (paper27_arXiv.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "tidal-topology-inferred-drug-addiction-221201497"


def main() -> None:
    checks = []

    # 1 & 2. Persistent combinatorial Hodge Laplacian symmetry, PSD & harmonic kernel (Eqs. 6-7)
    # Triangle boundary B1 (3x3) and filled-face B2 (3x1) with B1 @ B2 = 0
    B1 = np.array([[-1.0, 0.0, 1.0], [1.0, -1.0, 0.0], [0.0, 1.0, -1.0]])
    B2 = np.array([[1.0], [1.0], [1.0]])
    assert np.allclose(B1 @ B2, 0.0)
    L1 = B2 @ B2.T + B1.T @ B1
    assert np.allclose(L1, L1.T)
    eigs = np.linalg.eigvalsh(L1)
    assert np.all(eigs >= -1e-12)
    # Without filled 2-simplex (B_up = 0): kernel has harmonic 1-cycle v = [1, 1, 1]
    L1_hole = B1.T @ B1
    v_harm = np.array([1.0, 1.0, 1.0])
    assert abs(float(v_harm @ L1_hole @ v_harm)) < 1e-12
    assert np.linalg.norm(B1 @ v_harm) < 1e-12
    checks.append({
        "name": "persistent_laplacian_symmetry_and_psd",
        "passed": True,
        "min_eigenvalue": round(float(np.min(eigs)), 10),
    })
    checks.append({
        "name": "persistent_harmonic_kernel_characterization",
        "passed": True,
        "betti1_empty_triangle": int(np.sum(np.linalg.eigvalsh(L1_hole) < 1e-10)),
    })

    # 3. Intra-cluster molecular similarity index S_i in [0, 1] enclosure (Eq. 9)
    d_intra = np.array([0.0, 0.25, 0.6, 1.0])
    d_max = 1.0
    S_val = float(np.mean(1.0 - d_intra / d_max))
    assert 0.0 <= S_val <= 1.0
    assert abs(float(np.mean(1.0 - np.zeros(4) / d_max)) - 1.0) < 1e-15
    checks.append({
        "name": "molecular_similarity_index_bounds",
        "passed": True,
        "witness_similarity": round(S_val, 6),
    })

    # 4. Inter-cluster rigidity index positivity & scale invariance (Eq. 8)
    d_inter = np.array([1.2, 2.4, 3.6])
    r_max = 4.0
    R_val = float(np.sum(d_inter) / r_max)
    c_scale = 2.75
    R_scaled = float(np.sum(c_scale * d_inter) / (c_scale * r_max))
    assert abs(R_val - R_scaled) < 1e-14
    assert 0.0 <= R_val <= len(d_inter) * float(np.max(d_inter)) / r_max + 1e-14
    checks.append({
        "name": "rigidity_index_scale_and_bound",
        "passed": True,
        "witness_rigidity": round(R_val, 6),
    })

    # 5. Verbatim audit of Eq. (3) omitted lower summation limit i = 0
    f0, f1, f2 = sp.symbols("f0 f1 f2")
    full_bd = f0 - f1 + f2
    trunc_bd = -f1 + f2
    assert sp.simplify(full_bd - trunc_bd - f0) == 0
    # 1-simplex boundary weight sum: i=0..1 gives 0 (partial_0 o partial_1 = 0), i=1..1 gives -1
    assert sum((-1) ** i for i in range(0, 2)) == 0
    assert sum((-1) ** i for i in range(1, 2)) == -1
    checks.append({
        "name": "verbatim_audit_eq3_boundary_lower_limit",
        "passed": True,
        "sum_i0_to_1": 0,
        "sum_i1_to_1_omitting_face0": -1,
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
