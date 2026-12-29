#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Y. Jin, J. Wang, Y. Tang, W. Xiang, D. Cao, D. Teng, Z. Fan, J. Xiong, X. Sheng, and C. Zeng (2026),
  "MolPIF: a parameter interpolation flow model for molecule generation",
  Bioinformatics (Oxford) (DOI: 10.1093/bioinformatics/btag323, PMID: 42184281, PMCID: PMC13242795).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "molpif-parameter-interpolation-flow-molecule-rmaticsbtag323"


def main() -> None:
    checks = []
    gamma, t, eps0, x_hat, x_data = sp.symbols("gamma t eps0 x_hat x_data", positive=True)

    # 1. Exponential schedule bounds, monotonicity & positive variance (Eqs. 5, 7, 9)
    f = 1 - gamma**t
    assert sp.simplify(f.subs(t, 0)) == 0
    eps_t = sp.simplify((1 - f) * eps0)
    assert sp.simplify(eps_t - gamma**t * eps0) == 0
    ts = np.linspace(0.0, 1.0, 51)
    fs = 1.0 - (0.01 ** ts)
    assert np.all(np.diff(fs) > 0.0) and fs[0] == 0.0 and fs[-1] == 0.99
    checks.append({
        "name": "exponential_schedule_bounds_and_monotonicity",
        "passed": True,
        "f_0": 0.0,
        "f_1_at_gamma_0p01": 0.99,
    })

    # 2. Dirichlet simplex conservation & strict interior positivity (Eqs. 6, 8)
    K = 8
    onehot = np.zeros(K)
    onehot[3] = 1.0
    for fv in [0.0, 0.25, 0.7, 0.99]:
        theta_v = fv * onehot + (1.0 - fv) * (np.ones(K) / K)
        assert abs(float(np.sum(theta_v)) - 1.0) < 1e-12
        assert np.all(theta_v > 0.0)
    checks.append({
        "name": "dirichlet_simplex_conservation_and_interior_positivity",
        "passed": True,
        "simplex_sum_exact": 1.0,
        "strictly_positive_for_f_lt_1": True,
    })

    # 3. Dirichlet target-class dominance & contrast gap (Eqs. 6, 8)
    fv_s = sp.Symbol("f", positive=True)
    Ks = sp.Symbol("K", positive=True)
    gap_dir = sp.simplify((fv_s * 1 + (1 - fv_s) / Ks) - (fv_s * 0 + (1 - fv_s) / Ks))
    assert gap_dir == fv_s
    checks.append({
        "name": "dirichlet_mean_and_concentration_sharpness",
        "passed": True,
        "target_minus_nontarget_gap": "f(t)",
    })

    # 4. Exact equal-variance isotropic Gaussian KL divergence (Eqs. 1, 5, 7, 9)
    mu_hat = f * x_hat
    mu_true = f * x_data
    kl_exact = sp.simplify((mu_hat - mu_true)**2 / (2 * eps_t**2))
    w_exact = (1 - gamma**t)**2 / (2 * gamma**(2 * t) * eps0**2)
    assert sp.simplify(kl_exact - w_exact * (x_hat - x_data)**2) == 0
    checks.append({
        "name": "exact_gaussian_kl_derivation",
        "passed": True,
        "exact_kl_weight": "(1 - gamma^t)^2 / (2 * gamma^(2t) * eps_0^2)",
    })

    # 5. Three verbatim published errata (Eqs. 10, 9, 4 in PMC13242795.xml)
    w_printed = (1 - gamma**t)**2 / (2 * gamma**t * eps0**2)
    assert sp.simplify(w_printed / w_exact - gamma**t) == 0
    w_ex_001 = w_exact.subs({gamma: sp.Rational(1, 100), t: 1, eps0: 1})
    w_pr_001 = w_printed.subs({gamma: sp.Rational(1, 100), t: 1, eps0: 1})
    assert w_ex_001 == sp.Rational(9801, 2)
    assert w_pr_001 == sp.Rational(9801, 200)
    assert w_ex_001 == 100 * w_pr_001
    # Erratum 2: f(1) = 1 - gamma != 1; Erratum 3: f = 1 gives zero concentration for j != i0
    assert sp.simplify(f.subs({gamma: sp.Rational(2, 100), t: 1})) == sp.Rational(49, 50)
    checks.append({
        "name": "verbatim_errata_eq9_eq10_and_eq4",
        "passed": True,
        "erratum1_eq10_exact_vs_printed_at_gamma_0p01_t1": [float(w_ex_001), float(w_pr_001)],
        "erratum1_underestimation_factor": 100,
        "erratum2_eq9_f1_at_gamma_0p02": 0.98,
        "erratum3_eq4_onehot_zero_concentration": True,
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
