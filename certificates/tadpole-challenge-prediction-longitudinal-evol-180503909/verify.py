#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  R. V. Marinescu, N. P. Oxtoby, A. L. Young, E. E. Bron, A. W. Toga, M. W. Weiner,
  F. Barkhof, N. C. Fox, S. Klein, and D. C. Alexander (2018),
  "TADPOLE Challenge: Prediction of Longitudinal Evolution in Alzheimer's Disease",
  arXiv:1805.03909 (tadpoleWhitePaper.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "tadpole-challenge-prediction-longitudinal-evol-180503909"


def main() -> None:
    checks = []

    # 1. Mann-Whitney pairwise AUC bounds & symmetry (Eq. 1)
    ni, nj = sp.symbols("ni nj", positive=True)
    auc = lambda Si: (Si - ni * (ni + 1) / 2) / (ni * nj)
    assert sp.simplify(auc(ni * (ni + 1) / 2)) == 0
    assert sp.simplify(auc(ni * (ni + 1) / 2 + ni * nj) - 1) == 0
    checks.append({
        "name": "mann_whitney_pairwise_auc_bounds",
        "passed": True,
        "min_rank_sum_auc": 0.0,
        "max_rank_sum_auc": 1.0,
    })

    # 2. Balanced Classification Accuracy bounds & class-prevalence invariance (Eq. 3)
    tp, fp, tn, fn, alpha, beta = sp.symbols("tp fp tn fn alpha beta", positive=True)
    bca = sp.Rational(1, 2) * (tp / (tp + fn) + tn / (tn + fp))
    bca_scaled = bca.subs({tp: alpha * tp, fn: alpha * fn, tn: beta * tn, fp: beta * fp})
    assert sp.simplify(bca_scaled - bca) == 0
    assert bca.subs({fp: 0, fn: 0}) == 1
    checks.append({
        "name": "bca_bounds_and_imbalance_invariance",
        "passed": True,
        "prevalence_scaling_invariant": True,
    })

    # 3. MAE metric properties & convexity (Eq. 4)
    p1 = np.array([12.0, 18.5, 24.0])
    p2 = np.array([15.0, 16.0, 20.0])
    obs = np.array([13.0, 17.0, 22.0])
    t = 0.4
    mae_mix = float(np.mean(np.abs(t * p1 + (1 - t) * p2 - obs)))
    mae_rhs = t * float(np.mean(np.abs(p1 - obs))) + (1 - t) * float(np.mean(np.abs(p2 - obs)))
    assert mae_mix <= mae_rhs + 1e-12
    checks.append({
        "name": "mae_metric_and_convexity",
        "passed": True,
        "sample_convexity_gap": round(mae_rhs - mae_mix, 6),
    })

    # 4. Inverse-CI WES enclosure & uniform-CI reduction to MAE (Eqs. 5-7)
    ci_widths = np.array([2.0, 4.0, 1.0])
    w = 1.0 / ci_widths
    errs = np.abs(p1 - obs)
    wes_val = float(np.sum(w * errs) / np.sum(w))
    assert float(np.min(errs)) <= wes_val <= float(np.max(errs))
    wes_unif = float(np.sum((1.0 / 3.0) * errs) / np.sum(np.full_like(errs, 1.0 / 3.0)))
    assert abs(wes_unif - float(np.mean(errs))) < 1e-12
    checks.append({
        "name": "wes_enclosure_and_uniform_ci_reduction",
        "passed": True,
        "sample_wes": round(wes_val, 6),
        "uniform_ci_equals_mae": True,
    })

    # 5. Verbatim published mAUC diagonal-overcount erratum (tadpoleWhitePaper.tex Eq. 2)
    L = 3
    A_half = lambda i, j: sp.Rational(1, 2) if i == j else sp.Rational(1, 1)
    A_one = lambda i, j: sp.Rational(1, 1)
    mauc_corr = sp.Rational(2, L * (L - 1)) * sum(A_half(i, j) for i in range(2, L + 1) for j in range(1, i))
    mauc_pr_half = sp.Rational(2, L * (L - 1)) * sum(A_half(i, j) for i in range(2, L + 1) for j in range(1, i + 1))
    mauc_pr_one = sp.Rational(2, L * (L - 1)) * sum(A_one(i, j) for i in range(2, L + 1) for j in range(1, i + 1))
    assert mauc_corr == 1 and mauc_pr_half == sp.Rational(4, 3) and mauc_pr_one == sp.Rational(5, 3)
    checks.append({
        "name": "verbatim_erratum_mauc_diagonal_overcount",
        "passed": True,
        "L3_corrected_perfect_mauc": 1.0,
        "L3_printed_mauc_diag_half": "4/3",
        "L3_printed_mauc_diag_one": "5/3",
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
