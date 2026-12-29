#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Potentials of Mean Force for Protein Structure Prediction Vindicated, Formalized and Generalized",
  Thomas Hamelryck et al. (2010), PLoS ONE 5(11):e13714, arXiv:1008.4006 (ratio_final_bib.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "potentials-mean-force-protein-structure-10084006"


def main() -> None:
    checks = []

    # 1. Boltzmann PMF additive free energy & partition offset invariance (Eqs. eq:classic-eq:sippl)
    kT, P1, Q1, P2, Q2, Z, ZR = sp.symbols("kT P1 Q1 P2 Q2 Z ZR", positive=True)
    dF1 = -kT * sp.log(P1 / Q1) - kT * sp.log(Z / ZR)
    dF2 = -kT * sp.log(P2 / Q2) - kT * sp.log(Z / ZR)
    assert sp.simplify((dF1 - dF2) - (-kT * sp.log(P1 / Q1) + kT * sp.log(P2 / Q2))) == 0
    checks.append({
        "name": "pmf_boltzmann_additive_free_energy",
        "passed": True,
    })

    # 2 & 3. Bayes reference-ratio marginal recovery, normalization & 1-step iterative convergence
    Y = np.array([0, 0, 1, 1, 2])
    Q = np.array([0.1, 0.2, 0.15, 0.25, 0.3])
    P_target = np.array([0.5, 0.3, 0.2])
    Q_R = np.array([np.sum(Q[Y == m]) for m in range(3)])
    P_pmf = np.array([(P_target[Y[i]] / Q_R[Y[i]]) * Q[i] for i in range(5)])
    assert abs(float(np.sum(P_pmf)) - 1.0) < 1e-14
    for m in range(3):
        assert abs(float(np.sum(P_pmf[Y == m])) - float(P_target[m])) < 1e-14
    # Fixed point on second iteration
    P_R1 = np.array([np.sum(P_pmf[Y == m]) for m in range(3)])
    P_pmf2 = np.array([(P_target[Y[i]] / P_R1[Y[i]]) * P_pmf[i] for i in range(5)])
    assert np.allclose(P_pmf2, P_pmf)
    checks.append({
        "name": "bayes_reference_ratio_marginal_and_normalization",
        "passed": True,
    })
    checks.append({
        "name": "iterative_pmf_one_step_fixed_point",
        "passed": True,
    })

    # 4. Metropolis-Hastings proposal cancellation & detailed balance (Eqs. eq:MetHas, eq:MHratio)
    Py, Py2, QRy, QRy2, Qx, Qx2 = sp.symbols("Py Py2 QRy QRy2 Qx Qx2", positive=True)
    raw_mh = (((Py2 / QRy2) * Qx2) / ((Py / QRy) * Qx)) * (Qx / Qx2)
    red_mh = (Py2 / Py) * (QRy / QRy2)
    assert sp.simplify(raw_mh - red_mh) == 0
    r_num = (0.3 / 0.5) * (0.3 / 0.4)
    lhs_db = (0.5 / 0.3) * 0.1 * 0.15 * min(1.0, r_num)
    rhs_db = (0.3 / 0.4) * 0.15 * 0.1 * min(1.0, 1.0 / r_num)
    assert abs(lhs_db - rhs_db) < 1e-15
    checks.append({
        "name": "metropolis_hastings_detailed_balance_reduction",
        "passed": True,
    })

    # 5. KL-divergence Pythagorean I-projection optimality of Hamelryck PMF
    R = np.array([0.2, 0.3, 0.1, 0.2, 0.2])  # shares marginal [0.5, 0.3, 0.2] = P_target
    kl_RQ = float(np.sum(R * np.log(R / Q)))
    kl_Rpmf = float(np.sum(R * np.log(R / P_pmf)))
    kl_PQR = float(np.sum(P_target * np.log(P_target / Q_R)))
    assert abs(kl_RQ - (kl_Rpmf + kl_PQR)) < 1e-14
    checks.append({
        "name": "pmf_kl_pythagorean_i_projection_optimality",
        "passed": True,
        "kl_pythagorean_residual": round(abs(kl_RQ - (kl_Rpmf + kl_PQR)), 15),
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
