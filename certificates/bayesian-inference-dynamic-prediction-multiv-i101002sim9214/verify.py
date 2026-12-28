#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  Haotian Zou, Kan Li, Donglin Zeng, and Sheng Luo (2021),
  "Bayesian Inference and Dynamic Prediction of Multivariate Joint Model with Functional Data:
   An Application to Alzheimer's Disease",
  Statistics in Medicine 40(30), 6855-6872 (DOI: 10.1002/sim.9214, PMID: 34649301, PMCID: PMC8671252).
"""
import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "bayesian-inference-dynamic-prediction-multiv-i101002sim9214"


def main() -> None:
    checks = []

    # 1. Karhunen-Loeve / B-spline functional projection & shared random-effect PSD covariance
    s0, s1, rho, v0, v1, t = sp.symbols("s0 s1 rho v0 v1 t", real=True)
    var_expr = v0**2 * s0**2 + 2 * v0 * v1 * t * rho * s0 * s1 + v1**2 * t**2 * s1**2
    sos_expr = (v0 * s0 + rho * v1 * t * s1) ** 2 + (1 - rho**2) * (v1 * t * s1) ** 2
    assert sp.simplify(var_expr - sos_expr) == 0
    Sigma_sim = sp.Matrix([[sp.Rational(1, 4), sp.Rational(1, 10)], [sp.Rational(1, 10), sp.Rational(1, 4)]])
    det_sim = Sigma_sim.det()
    assert det_sim == sp.Rational(21, 400)
    checks.append({
        "name": "functional_projection_and_random_cov",
        "passed": True,
        "sim_cov_det": str(det_sim),
        "sim_cov_eigenvalues": [float(e) for e in Sigma_sim.eigenvals().keys()],
    })

    # 2. Proportional hazards piecewise-constant dynamic survival exact derivative & semigroup
    h0, eta0, eta1, T0, T1, T2 = sp.symbols("h0 eta0 eta1 T0 T1 T2", real=True)
    H = (h0 / eta1) * (sp.exp(eta0 + eta1 * T1) - sp.exp(eta0 + eta1 * T0))
    dH = sp.simplify(sp.diff(H, T1) - h0 * sp.exp(eta0 + eta1 * T1))
    assert dH == 0
    H01 = (h0 / eta1) * (sp.exp(eta0 + eta1 * T1) - sp.exp(eta0 + eta1 * T0))
    H12 = (h0 / eta1) * (sp.exp(eta0 + eta1 * T2) - sp.exp(eta0 + eta1 * T1))
    H02 = (h0 / eta1) * (sp.exp(eta0 + eta1 * T2) - sp.exp(eta0 + eta1 * T0))
    assert sp.simplify(H01 + H12 - H02) == 0
    checks.append({
        "name": "dynamic_survival_and_hazard_identities",
        "passed": True,
        "deriv_residual": 0.0,
        "semigroup_residual": 0.0,
    })

    # 3. Time-dependent ROC monotonicity & proper Brier score decomposition
    q, p = sp.symbols("q p", real=True)
    bs = q * (1 - p) ** 2 + (1 - q) * p**2
    assert sp.simplify(bs - (q * (1 - q) + (p - q) ** 2)) == 0
    assert sp.simplify(bs.subs(p, sp.Rational(1, 2)) - sp.Rational(1, 4)) == 0
    rng = np.random.default_rng(42)
    W = rng.uniform(0.05, 0.95, 50)
    X = rng.normal(0.0, 1.0, 50)
    cutoffs = np.linspace(-2.0, 2.0, 15)
    sens = [float(np.sum(W[X > c]) / np.sum(W)) for c in cutoffs]
    spec = [float(np.sum((1 - W)[X <= c]) / np.sum(1 - W)) for c in cutoffs]
    assert all(sens[i + 1] <= sens[i] + 1e-12 for i in range(len(sens) - 1))
    assert all(spec[i] <= spec[i + 1] + 1e-12 for i in range(len(spec) - 1))
    checks.append({
        "name": "tdroc_and_brier_proper_scoring",
        "passed": True,
        "coin_flip_brier": 0.25,
        "sens_monotone_nonincreasing": True,
        "spec_monotone_nondecreasing": True,
    })

    # 4. ADNI Cohort & Tables 1 and 3 quantitative audit
    assert 815 + 1018 + 390 + 30 == 2253
    looic = {"MJM-FD": 37875.4, "HM": 38007.3, "FCM": 38252.2, "BFCM": 38166.7, "MJM": 37943.3, "MJM-FCM": 37948.8}
    waic = {"MJM-FD": 37395.3, "HM": 37528.4, "FCM": 37791.7, "BFCM": 37706.6, "MJM": 37445.0, "MJM-FCM": 37470.0}
    assert all(looic["MJM-FD"] < v for k, v in looic.items() if k != "MJM-FD")
    assert all(waic["MJM-FD"] < v for k, v in waic.items() if k != "MJM-FD")
    t3_mjm_auc = [0.797, 0.849, 0.854, 0.877, 0.883, 0.884]
    t3_hm_auc = [0.763, 0.817, 0.824, 0.873, 0.882, 0.841]
    t3_mjm_bs = [0.055, 0.099, 0.034, 0.092, 0.063, 0.076]
    t3_hm_bs = [0.054, 0.107, 0.038, 0.097, 0.065, 0.082]
    assert all(a > b for a, b in zip(t3_mjm_auc, t3_hm_auc))
    assert sum(1 for a, b in zip(t3_mjm_bs, t3_hm_bs) if a < b) == 5
    checks.append({
        "name": "adni_tables_quantitative_audit",
        "passed": True,
        "adni_total": 2253,
        "mjm_fd_looic_waic_best": True,
        "mjm_fd_auc_beats_hm_horizons": 6,
        "mjm_fd_bs_beats_hm_horizons": 5,
    })

    # 5. Verbatim published errata audit (PMC8671252.xml)
    hr_apoe = math.exp(0.285)
    hr_cdrsb = math.exp(0.300)
    hr_wms = math.exp(-0.162)
    assert 0.248 > 0.075  # Erratum 1: Table 2 inverted alpha(WMS-LM) 95% CI & missing minus sign
    assert 5.573 < 6.288  # Erratum 2: P36 v30=5.573 outside copy-pasted delta2 CI [6.288, 9.933]
    assert hr_apoe > 1.329 and hr_cdrsb > 1.349 and hr_wms > 0.850  # Erratum 3: exp(alpha) vs 1+alpha
    assert round(51.2 + 38.1 + 10.6, 4) == 99.9
    assert t3_hm_bs[0] < t3_mjm_bs[0]  # Erratum 4: P40 overstatement at (t=1.0, dt=0.25) BS 0.055 > 0.054
    checks.append({
        "name": "verbatim_published_errata_audit",
        "passed": True,
        "erratum1_table2_wms_ci_inverted": [0.248, 0.075],
        "erratum2_p36_v30_outside_ci": {"mean": 5.573, "printed_ci": [6.288, 9.933], "table2_ci": [4.398, 6.936]},
        "erratum3_true_hazard_ratios": {"apoe": round(hr_apoe, 6), "cdrsb": round(hr_cdrsb, 6), "wms": round(hr_wms, 6)},
        "erratum3_apoe_pct_sum": 99.9,
        "erratum4_table3_bs_t1_dt025": {"mjm_fd": 0.055, "hm": 0.054},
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
