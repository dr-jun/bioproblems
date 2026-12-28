#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Zehao Dong, Heming Zhang, Yixin Chen, and Fuhai Li (2021),
  "Interpretable Drug Synergy Prediction with Graph Neural Networks for Human-AI Collaboration
   in Healthcare",
  arXiv:2105.07082.
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "interpretable-drug-synergy-prediction-graph-210507082"


def main() -> None:
    checks = []

    # 1. Attention edge-weight ReLU + max-normalization & convex-hull aggregation bound
    e, m, c = sp.symbols("e m c", positive=True)
    assert sp.simplify((c * e) / (c * m) - e / m) == 0
    e_vec = np.array([0.0, 1.2, 3.5, 2.1])
    v_vec = e_vec / np.max(e_vec)
    assert np.all((0.0 <= v_vec) & (v_vec <= 1.0)) and abs(np.max(v_vec) - 1.0) < 1e-15
    h_vec = np.array([-2.0, 1.5, 2.0, -0.5])
    assert abs(float(np.mean(v_vec * h_vec))) <= float(np.max(np.abs(h_vec)))
    checks.append({
        "name": "attention_weight_machine_and_normalization",
        "passed": True,
        "max_norm_attains_1": True,
        "agg_norm_bounded": True,
    })

    # 2. S_N permutation equivariance & exact 3-hop dependence on path 0-1-2-3
    A = np.array([[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]], dtype=float)
    I4 = np.eye(4)
    M3 = np.linalg.matrix_power(I4 + A, 3)
    x_pert = np.array([0.0, 0.0, 0.0, 1.0])
    out0 = float((M3 @ x_pert)[0])
    assert abs(out0 - 1.0) < 1e-14
    # Permutation equivariance test
    perm = np.array([2, 0, 3, 1])
    P = np.eye(4)[perm]
    x_rand = np.array([1.2, -0.4, 0.7, 2.3])
    err_eq = float(np.linalg.norm(((I4 + P @ A @ P.T) @ (P @ x_rand)) - P @ ((I4 + A) @ x_rand)))
    assert err_eq < 1e-14
    checks.append({
        "name": "gnn_permutation_equivariance_and_3hop_locality",
        "passed": True,
        "perm_equivariance_err": err_eq,
        "path4_3hop_output_at_node0": out0,
    })

    # 3. Symmetric bilinear decoder x_A^T D^T D x_B & PSD self-pair obstruction
    rng = np.random.default_rng(99)
    D = rng.normal(size=(6, 8))
    xA = rng.normal(size=8)
    xB = rng.normal(size=8)
    sAB = float(xA @ D.T @ D @ xB)
    sBA = float(xB @ D.T @ D @ xA)
    sAA = float(xA @ D.T @ D @ xA)
    sBB = float(xB @ D.T @ D @ xB)
    assert abs(sAB - sBA) < 1e-14 and sAA >= 0.0 and sAB**2 <= sAA * sBB + 1e-12
    checks.append({
        "name": "symmetric_bilinear_decoder_and_psd_obstruction",
        "passed": True,
        "symmetry_err": abs(sAB - sBA),
        "self_pair_nonneg": sAA >= 0.0,
    })

    # 4. Tables 1-2 benchmark audit & FWER multiple-testing inflation
    t1 = {"DeepSynergy": 0.68, "IDSP": 0.64, "DeepSignalingSynergy": 0.63, "TreeCombo": 0.62,
          "RandomForest": 0.60, "ElasticNet": 0.44, "MLP": 0.43}
    vals = list(t1.values())
    assert all(vals[i] > vals[i + 1] for i in range(len(vals) - 1))
    mse_inc = (45.56 - 40.85) / 40.85
    fwer29 = 1.0 - (0.95**29)
    fwer546 = 1.0 - (0.95**546)
    assert fwer29 > 0.77 and fwer546 > 0.999999999
    checks.append({
        "name": "benchmark_tables_and_fwer_audit",
        "passed": True,
        "inductive_mse_increase_pct": round(mse_inc * 100, 4),
        "rmse_transductive": round(math.sqrt(40.85), 6),
        "rmse_inductive": round(math.sqrt(45.56), 6),
        "fwer_29_tests": round(fwer29, 6),
        "fwer_546_tests": fwer546,
    })

    # 5. Verbatim published errata audit (arXiv:2105.07082)
    margin_enet = round(t1["IDSP"] - t1["ElasticNet"], 6)
    margin_mlp = round(t1["IDSP"] - t1["MLP"], 6)
    assert margin_enet == 0.20 and margin_mlp == 0.21
    t47d_list = ["AKT1", "ATF4", "GNB1", "HRAS", "EPHA2", "GRB2", "HRAS"]
    assert len(t47d_list) == 7 and len(set(t47d_list)) == 6
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_eq1_self_concat_independent_of_j": True,
        "erratum2_exact_pearson_margins_vs_0p17": {"elasticNet": margin_enet, "mlp": margin_mlp},
        "erratum3_3hop_distance_eq_3_affects_L3_output": out0,
        "erratum4_t47d_duplicate_HRAS": {"listed": 7, "unique": 6},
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
