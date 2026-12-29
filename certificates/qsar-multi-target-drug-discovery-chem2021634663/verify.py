#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  V. V. Kleandrova, L. Scotti, F. J. B. Mendonca Junior, E. Muratov, M. T. Scotti, and A. Speck-Planche (2021),
  "QSAR Modeling for Multi-Target Drug Discovery: Designing Simultaneous Inhibitors of Proteins in Diverse Pathogenic Parasites",
  Frontiers in Chemistry 9:634663 (DOI: 10.3389/fchem.2021.634663, PMID: 33777898, PMCID: PMC7987820).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "qsar-multi-target-drug-discovery-chem2021634663"


def main() -> None:
    checks = []

    # 1. Atom-based quadratic index homogeneity & symmetrization (Eqs. 1-2)
    M = sp.Matrix([[sp.Symbol("m11"), sp.Symbol("m12")], [sp.Symbol("m21"), sp.Symbol("m22")]])
    x = sp.Matrix([sp.Symbol("x1"), sp.Symbol("x2")])
    alpha = sp.Symbol("alpha")
    q = (x.T * M * x)[0, 0]
    q_sym = (x.T * ((M + M.T) / 2) * x)[0, 0]
    assert sp.simplify(q - q_sym) == 0
    assert sp.simplify(((alpha * x).T * M * (alpha * x))[0, 0] - alpha**2 * q) == 0
    checks.append({
        "name": "quadratic_index_homogeneity_and_symmetrization",
        "passed": True,
        "degree_homogeneity": 2,
    })

    # 2. Box-Jenkins DQI exact zero-mean centering (Eqs. 3-4)
    q1, q2, q3, qmax, qmin, p = sp.symbols("q1 q2 q3 qmax qmin p", real=True)
    avg = (q1 + q2 + q3) / 3
    dqis = [(qi - avg) / ((qmax - qmin) * p) for qi in (q1, q2, q3)]
    assert sp.simplify(sum(dqis)) == 0
    checks.append({
        "name": "dqi_exact_zero_mean_centering",
        "passed": True,
    })

    # 3. Affine shift & scale invariance of DQI (Eq. 4)
    sh, sc = sp.symbols("sh sc", positive=True)
    dqi0 = (q1 - avg) / ((qmax - qmin) * p)
    dqi_shifted = dqi0.subs({q1: q1 + sh, q2: q2 + sh, q3: q3 + sh, qmax: qmax + sh, qmin: qmin + sh})
    dqi_scaled = dqi0.subs({q1: sc * q1, q2: sc * q2, q3: sc * q3, qmax: sc * qmax, qmin: sc * qmin})
    assert sp.simplify(dqi_shifted - dqi0) == 0
    assert sp.simplify(dqi_scaled - dqi0) == 0
    checks.append({
        "name": "dqi_affine_shift_and_scale_invariance",
        "passed": True,
    })

    # 4. Exact range enclosure |DQI_a| <= 1 / p (Eq. 4)
    arr = np.array([1.2, 3.8, 2.1, 5.5, 4.0])
    pv = 0.65
    dqi_arr = (arr - arr.mean()) / ((arr.max() - arr.min()) * pv)
    assert float(np.max(np.abs(dqi_arr))) <= 1.0 / pv + 1e-12
    checks.append({
        "name": "dqi_range_bound",
        "passed": True,
        "max_abs_sample_dqi": round(float(np.max(np.abs(dqi_arr))), 6),
        "upper_bound_1_over_p": round(1.0 / pv, 6),
    })

    # 5. Table 2 confusion-matrix Sn, Sp & MCC quantitative audit (PMC7987820.xml)
    def audit_split(nA, ccA, nI, ccI, sn_p, sp_p, mcc_p):
        tp, fn, tn, fp = ccA, nA - ccA, ccI, nI - ccI
        sn = 100.0 * tp / nA
        sp_v = 100.0 * tn / nI
        mcc = (tp * tn - fp * fn) / math.sqrt((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
        assert abs(sn - sn_p) < 0.005
        assert abs(sp_v - sp_p) < 0.005
        assert abs(mcc - mcc_p) < 0.0005
        return {"Sn": round(sn, 4), "Sp": round(sp_v, 4), "MCC": round(mcc, 6)}

    tr = audit_split(788, 676, 903, 756, 85.79, 83.72, 0.694)
    te = audit_split(259, 208, 299, 236, 80.31, 78.93, 0.591)
    checks.append({
        "name": "table2_confusion_matrix_and_mcc_audit",
        "passed": True,
        "train_exact": tr,
        "test_exact": te,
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
