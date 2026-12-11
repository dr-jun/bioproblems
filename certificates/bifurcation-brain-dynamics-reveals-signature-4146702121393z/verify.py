#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Bifurcation in Brain Dynamics Reveals Signature of Conscious Processing
Problem ID: bifurcation-brain-dynamics-reveals-signature-4146702121393z
Source: Sergent C, Corazzol M, Labouret G, Stockart F, Wexler M, King JR, Meyniel F,
        Pressnitzer D (2021), Nature Communications 12:1149 (PMC7895979, Eqs. 1-9).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    x, mu0, muH, sigma, beta, snr, theta, k = sp.symbols(
        "x mu0 muH sigma beta snr theta k", real=True
    )
    sigma_p = sp.Symbol("sigma_p", positive=True)
    k_p = sp.Symbol("k_p", positive=True)

    # 1. Model 3 Gaussian mixture moments (Eqs. 7-8)
    gH = sp.exp(-((x - muH) ** 2) / (2 * sigma_p**2)) / (sigma_p * sp.sqrt(2 * sp.pi))
    g0 = sp.exp(-((x - mu0) ** 2) / (2 * sigma_p**2)) / (sigma_p * sp.sqrt(2 * sp.pi))
    mix = beta * gH + (1 - beta) * g0

    # Law of total expectation & total variance
    mean_mix = beta * muH + (1 - beta) * mu0
    var_mix = sp.simplify(
        beta * (sigma_p**2 + (muH - mean_mix) ** 2)
        + (1 - beta) * (sigma_p**2 + (mu0 - mean_mix) ** 2)
    )
    assert sp.simplify(var_mix - (sigma_p**2 + beta * (1 - beta) * (muH - mu0) ** 2)) == 0

    # Unique variability peak at beta = 1/2 (snr = theta)
    dvar_db = sp.diff(var_mix, beta)
    assert sp.simplify(dvar_db.subs(beta, sp.Rational(1, 2))) == 0
    assert sp.simplify(sp.diff(var_mix, beta, 2) + 2 * (muH - mu0) ** 2) == 0
    assert sp.simplify(var_mix.subs(beta, sp.Rational(1, 2)) - (sigma_p**2 + (muH - mu0) ** 2 / 4)) == 0

    # 2. Exact bimodality threshold at midpoint m = (mu0 + muH)/2 for beta = 1/2:
    # p''(m) > 0 <=> |muH - mu0| > 2*sigma
    m = (mu0 + muH) / 2
    mix_half = mix.subs(beta, sp.Rational(1, 2))
    d1_m = sp.simplify(sp.diff(mix_half, x).subs(x, m))
    d2_m = sp.simplify(sp.diff(mix_half, x, 2).subs(x, m))
    assert d1_m == 0
    pref = sp.exp(-((muH - mu0) ** 2) / (8 * sigma_p**2)) / (4 * sp.sqrt(2 * sp.pi) * sigma_p**5)
    assert sp.simplify(d2_m - pref * ((muH - mu0) ** 2 - 4 * sigma_p**2)) == 0

    # 3. Trial-by-trial log Bayes factor linearity (Methods: Predicting conscious report)
    log_bf = sp.simplify(sp.log(sp.simplify(gH / g0)))
    expected_lbf = ((muH - mu0) / sigma_p**2) * (x - (mu0 + muH) / 2)
    assert sp.simplify(log_bf - expected_lbf) == 0
    assert sp.simplify(expected_lbf.subs(x, m)) == 0

    payload = {
        "problem_id": "bifurcation-brain-dynamics-reveals-signature-4146702121393z",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "mixture_law_of_total_variance_eq7", "var": "sigma^2 + beta*(1-beta)*(muH-mu0)^2", "peak_at_beta": "1/2", "ok": True},
            {"name": "exact_bimodality_criterion_at_threshold", "p_prime_mid": 0, "bimodal_iff": "|muH - mu0| > 2*sigma", "ok": True},
            {"name": "trial_log_bayes_factor_linearity", "log_BF": "((muH-mu0)/sigma^2)*(x-(mu0+muH)/2)", "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
