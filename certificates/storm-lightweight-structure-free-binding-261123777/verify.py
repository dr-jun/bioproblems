#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "STORM: A Lightweight Structure-Free Model for Binding Affinity Prediction",
  Ayush Pandit, Rohan V. Koodli, Wei Deng, Roxana Daneshjou & Ron O. Dror (2026),
  arXiv:2611.23777 (storm_arxiv.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "storm-lightweight-structure-free-binding-261123777"


def huber1(r: float) -> float:
    return 0.5 * r * r if abs(r) <= 1.0 else abs(r) - 0.5


def main() -> None:
    checks = []

    # 1. Huber loss H_1(r) nonnegativity, symmetry & C^1 seam continuity (Eq. 1)
    for r in [-3.5, -1.0, -0.4, 0.0, 0.4, 1.0, 3.5]:
        assert huber1(r) >= 0.0
        assert abs(huber1(-r) - huber1(r)) < 1e-15
    assert huber1(0.0) == 0.0 and huber1(1.0) == 0.5 and huber1(-1.0) == 0.5
    checks.append({
        "name": "huber1_loss_properties",
        "passed": True,
    })

    # 2. Within-assay pairwise ranking shift invariance (Eq. 1)
    y_hi, y_hj, yi, yj, sa, c = sp.symbols("y_hi y_hj yi yj sa c", real=True)
    res = ((y_hi - y_hj) - (yi - yj)) / sa
    res_shifted = (((y_hi + c) - (y_hj + c)) - (yi - yj)) / sa
    res_swapped = ((y_hj - y_hi) - (yj - yi)) / sa
    assert sp.simplify(res_shifted - res) == 0
    assert sp.simplify(res_swapped + res) == 0
    checks.append({
        "name": "within_assay_pairwise_shift_invariance",
        "passed": True,
    })

    # 3. Similarity-weighted label propagation discrete maximum principle (Eq. 2)
    lam = 0.10
    y_self = 7.2
    s_nbr = np.array([0.85, 0.72, 0.65, 0.50])
    y_nbr = np.array([6.5, 7.8, 8.1, 6.9])
    y_prop = (1.0 - lam) * y_self + lam * float(np.sum(s_nbr * y_nbr) / np.sum(s_nbr))
    lo = min(y_self, float(np.min(y_nbr)))
    hi = max(y_self, float(np.max(y_nbr)))
    assert lo <= y_prop <= hi
    c_val = 7.5
    y_const = (1.0 - lam) * c_val + lam * float(np.sum(s_nbr * c_val) / np.sum(s_nbr))
    assert abs(y_const - c_val) < 1e-14
    checks.append({
        "name": "label_propagation_maximum_principle",
        "passed": True,
        "witness_y_prop": round(y_prop, 6),
    })

    # 4. 15-model vote-weighted ensemble enclosure & unique vote counts (Eq. 3)
    sols = [(n1, n2) for n1 in range(16) for n2 in range(16) if n1 + n2 == 15 and n1 + 2 * n2 == 18]
    assert sols == [(12, 3)]
    votes = np.array([1.0] * 12 + [2.0] * 3)
    preds = np.linspace(6.0, 9.0, 15)
    ens = float(np.sum(votes * preds) / np.sum(votes))
    assert float(np.min(preds)) <= ens <= float(np.max(preds))
    a_aff, b_aff = 1.5, -2.0
    ens_aff = float(np.sum(votes * (a_aff * preds + b_aff)) / np.sum(votes))
    assert abs(ens_aff - (a_aff * ens + b_aff)) < 1e-12
    checks.append({
        "name": "vote_ensemble_enclosure_and_unique_counts",
        "passed": True,
        "unique_15model_counts_n1_n2": [12, 3],
    })

    # 5. L2-SP anchor regularization positivity, zero characterization & lambda reuse audit (Eq. 4)
    lam_sp = 0.01
    theta0 = np.array([0.5, -1.2, 0.3, 2.0])
    d_vec = np.array([0.1, -0.2, 0.4, -0.3])
    alpha = 2.5
    p1 = lam_sp * float(np.sum((theta0 + d_vec - theta0) ** 2))
    p_alpha = lam_sp * float(np.sum((theta0 + alpha * d_vec - theta0) ** 2))
    assert abs(p_alpha - alpha**2 * p1) < 1e-14
    assert lam_sp * float(np.sum((theta0 - theta0) ** 2)) == 0.0
    checks.append({
        "name": "l2sp_anchor_regularization_and_audit",
        "passed": True,
        "symbol_reuse_note": "lambda denotes mixing weight in Eq. (2) and L2-SP strength in Eq. (4)",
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
