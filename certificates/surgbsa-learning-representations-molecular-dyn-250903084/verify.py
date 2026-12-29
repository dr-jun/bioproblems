#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "SurGBSA: Learning Representations From Molecular Dynamics Simulations",
  arXiv:2509.03084 (method.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "surgbsa-learning-representations-molecular-dyn-250903084"


def main() -> None:
    checks = []

    # Orthogonal matrix Q (3D rotation + reflection) and translation t
    th = 0.61
    Q = np.array([[np.cos(th), -np.sin(th), 0.0], [np.sin(th), np.cos(th), 0.0], [0.0, 0.0, -1.0]])
    t = np.array([2.5, -1.7, 4.2])
    X = np.array([[0.0, 1.0, -0.5], [1.2, -0.3, 0.8], [-0.7, 0.4, 1.5], [0.9, 1.1, -1.2]])
    W = np.array([
        [0.0, 0.3, -0.1, 0.2],
        [0.3, 0.0, 0.5, -0.4],
        [-0.1, 0.5, 0.0, 0.6],
        [0.2, -0.4, 0.6, 0.0],
    ])
    C = 0.25

    # 1. E(3) squared-distance invariance (Eq. 4)
    X_tr = X @ Q.T + t
    for i in range(len(X)):
        for j in range(len(X)):
            d1 = float(np.sum((X[i] - X[j]) ** 2))
            d2 = float(np.sum((X_tr[i] - X_tr[j]) ** 2))
            assert abs(d1 - d2) < 1e-12
    checks.append({
        "name": "egnn_squared_distance_e3_invariance",
        "passed": True,
    })

    # 2. Exact E(3) equivariance of EGCL coordinate update (Eq. 5)
    def egcl_step(coords: np.ndarray) -> np.ndarray:
        out = coords.copy()
        for i in range(len(coords)):
            delta = np.sum((coords[i] - coords) * W[i][:, None], axis=0)
            out[i] = coords[i] + C * delta
        return out

    X_next = egcl_step(X)
    X_tr_next = egcl_step(X_tr)
    err_eq = float(np.max(np.abs(X_tr_next - (X_next @ Q.T + t))))
    assert err_eq < 1e-12
    checks.append({
        "name": "egnn_coordinate_update_e3_equivariance",
        "passed": True,
        "max_equivariance_error": err_eq,
    })

    # 3. Center-of-mass conservation under symmetric edge weights (Eq. 5)
    com_err = float(np.max(np.abs(np.sum(X_next, axis=0) - np.sum(X, axis=0))))
    assert com_err < 1e-12
    checks.append({
        "name": "egnn_center_of_mass_conservation",
        "passed": True,
        "com_drift": com_err,
    })

    # 4. Global average pooling convex-hull enclosure & L2 squared-norm bound (Eq. 6)
    H = np.array([[1.0, -2.0, 0.5], [3.0, 0.0, -1.5], [-1.0, 4.0, 2.0]])
    h_g = np.mean(H, axis=0)
    assert bool(np.all(h_g >= np.min(H, axis=0) - 1e-12))
    assert bool(np.all(h_g <= np.max(H, axis=0) + 1e-12))
    assert float(np.sum(h_g**2)) <= float(np.mean(np.sum(H**2, axis=1))) + 1e-12
    checks.append({
        "name": "graph_avg_pooling_enclosure_and_l2_bound",
        "passed": True,
    })

    # 5. MM-GBSA target scaling [-100, -10] -> [1, 10] & dataset retention percentage audit
    dg = sp.Symbol("dg", real=True)
    y_scaled = dg / (-10)
    assert y_scaled.subs(dg, -10) == 1 and y_scaled.subs(dg, -100) == 10
    total_frames = 244 * 6 * 1000
    retained = 1070272
    pct_exact = 100.0 * retained / total_frames
    pct_vs_1p4m = 100.0 * retained / 1400000.0
    assert total_frames == 1464000
    assert 73.10 < pct_exact < 73.12 and pct_vs_1p4m > 76.4
    checks.append({
        "name": "mmgbsa_scaling_and_dataset_retention_audit",
        "passed": True,
        "exact_total_frames": total_frames,
        "exact_retention_pct": round(pct_exact, 4),
        "printed_retention_pct": 76.0,
        "pct_using_rounded_1p4M": round(pct_vs_1p4m, 4),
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
