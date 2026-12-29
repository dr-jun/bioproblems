#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  S. Wolf, B. Lickert, S. Bray, and G. Stock (2020),
  "Multisecond ligand dissociation dynamics from atomistic simulations",
  Nature Communications 11:2918 (DOI: 10.1038/s41467-020-16655-1, PMID: 32522984, PMCID: PMC7286908).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "multisecond-ligand-dissociation-dynamics-atomi-200104212"


def main() -> None:
    checks = []

    # 1. dcTMD dissipation correction & second-order Jarzynski cumulant bound (Eq. 2)
    meanW, vc, intG, kBT = sp.symbols("meanW vc intG kBT", positive=True)
    dG = meanW - vc * intG
    varW = 2 * kBT * vc * intG
    W_diss = varW / (2 * kBT)
    assert sp.simplify(dG - (meanW - W_diss)) == 0
    assert float((meanW - dG).subs({vc: 0.1, intG: 50.0})) == 5.0
    checks.append({
        "name": "dctmd_dissipation_and_jarzynski_bound",
        "passed": True,
        "cumulant_dissipation_identity": "Delta G = <W> - <dW^2>/(2 k_B T)",
        "sample_dissipation_kj_mol": 5.0,
    })

    # 2. Fluctuation-dissipation Langevin thermal noise variance (Eq. 1)
    gamma, c = sp.symbols("gamma c", positive=True)
    amp = sp.sqrt(2 * kBT * gamma)
    assert sp.simplify(amp**2 - 2 * kBT * gamma) == 0
    assert sp.simplify(sp.sqrt(2 * (c * kBT) * gamma) - sp.sqrt(c) * amp) == 0
    checks.append({
        "name": "fluctuation_dissipation_noise_variance",
        "passed": True,
        "variance_identity": "sigma_noise^2 = 2 * k_B * T * Gamma(x)",
    })

    # 3. Temperature-scaling group law & exact barrier inversion (Eq. 4)
    k1, dGdag = sp.symbols("k1 dGdag", positive=True)
    b1, b2, b3 = sp.symbols("b1 b2 b3", real=True)
    rate = lambda k, b_a, b_b: k * sp.exp(-dGdag * (b_b - b_a))
    assert sp.simplify(rate(rate(k1, b1, b2), b2, b3) - rate(k1, b1, b3)) == 0
    assert sp.simplify(rate(rate(k1, b1, b2), b2, b1) - k1) == 0
    assert sp.simplify(-sp.log(rate(k1, b1, b2) / k1) / (b2 - b1) - dGdag) == 0
    checks.append({
        "name": "temperature_scaling_group_law",
        "passed": True,
        "group_closure_and_barrier_inversion": True,
    })

    # 4. Arrhenius monotonicity & van 't Hoff K_D scaling consistency (Eq. 4)
    koff, kon, dGoff, dGon = sp.symbols("koff kon dGoff dGon", positive=True)
    kd_ratio = sp.simplify(
        (rate(koff, b1, b2).subs(dGdag, dGoff) / rate(kon, b1, b2).subs(dGdag, dGon))
        / (koff / kon)
    )
    assert sp.simplify(kd_ratio - sp.exp(-(dGoff - dGon) * (b2 - b1))) == 0
    # Numerical heating check: T1=290 K -> T2=310 K accelerates rate for dGdag = 60 kJ/mol
    R = 8.314462618e-3
    factor = float(np.exp(-60.0 * (1.0 / (R * 310.0) - 1.0 / (R * 290.0))))
    assert factor > 1.0
    checks.append({
        "name": "arrhenius_monotonicity_and_kd_scaling",
        "passed": True,
        "heating_290K_to_310K_factor_at_60kJ": round(factor, 6),
    })

    # 5. Table 1 quantitative kinetics & 1-decimal rounding audit (PMC7286908.xml)
    t1 = {
        "naclLE":     (sp.Rational(16, 10), sp.Rational(24, 10), 1,  sp.Rational(15, 10)),
        "naclMD":     (sp.Rational(55, 10), sp.Rational(81, 10), 1,  sp.Rational(15, 10)),
        "trypsinLE":  (sp.Rational(87, 10), sp.Rational(27, 10), 10, sp.Rational(31, 10)),
        "trypsinExp": (sp.Rational(29, 1),  sp.Rational(6, 1),   10, sp.Rational(21, 10)),
        "hsp90LE":    (sp.Rational(9, 1),   sp.Rational(16, 10), 10, sp.Rational(18, 10)),
        "hsp90Exp":   (sp.Rational(48, 1),  sp.Rational(34, 1),  10, sp.Rational(71, 10)),
    }
    gaps = {}
    for name, (kon_m, koff_m, scale, kd_p) in t1.items():
        exact_kd = scale * koff_m / kon_m
        gap = abs(exact_kd - kd_p)
        assert gap < sp.Rational(5, 100), f"Rounding gap too large for {name}: {gap}"
        gaps[name] = round(float(exact_kd - kd_p), 6)
    assert t1["naclLE"][1] / t1["naclLE"][0] == sp.Rational(3, 2)
    assert t1["trypsinLE"][1] / t1["trypsinExp"][1] == sp.Rational(9, 20)
    assert t1["hsp90LE"][1] / t1["hsp90Exp"][1] == sp.Rational(4, 85)
    checks.append({
        "name": "table1_kinetics_and_rounding_audit",
        "passed": True,
        "all_6_rows_within_0p05_rounding": True,
        "exact_minus_printed_kd_mantissa": gaps,
        "trypsin_koff_ratio": "9/20",
        "hsp90_koff_ratio": "4/85",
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
