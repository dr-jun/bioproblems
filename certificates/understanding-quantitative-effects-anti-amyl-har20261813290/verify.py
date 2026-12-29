#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  H. Geerts, S. M. Short, A. Grant, and P. H. van der Graaf (2026),
  "Understanding quantitative effects of anti-amyloid therapies on tau biomarkers and functional outcome.
   Insights from a comprehensive mechanistic quantitative systems pharmacology study",
  Frontiers in Pharmacology 17:1813290 (DOI: 10.3389/fphar.2026.1813290, PMID: 42147344, PMCID: PMC13172624).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "understanding-quantitative-effects-anti-amyl-har20261813290"


def main() -> None:
    checks = []
    s = sp.Symbol("s", real=True)

    # 1. Synaptic conductance baseline exactness & positivity domains (Eqs. 2-6)
    f_ampa = 1 + (s - 1) / 5
    f_gaba = 1 - (s - 1) / 5
    f_kpyr = 1 - (s - 1) / 10
    f_kint = 1 + (s - 1) / 5
    f_ktau = 1 - (s - 1) / 20
    for fn in [f_ampa, f_gaba, f_kpyr, f_kint, f_ktau]:
        assert fn.subs(s, 1) == 1
    assert sp.solve(f_gaba, s) == [6]
    assert sp.solve(f_kpyr, s) == [11]
    assert sp.solve(f_ktau, s) == [21]
    checks.append({
        "name": "synaptic_conductance_positivity_domains",
        "passed": True,
        "collapse_thresholds": {"gGABA_suvr_amy": 6, "gKpyr_suvr_amy": 11, "gKtau_suvr_tau": 21},
    })

    # 2. Excitatory-to-inhibitory (E/I) hyperexcitability ratio, monotonicity & strict convexity
    ei = sp.simplify(f_ampa / f_gaba)
    assert sp.simplify(ei - (4 + s) / (6 - s)) == 0
    assert ei.subs(s, 1) == 1 and ei.subs(s, 2) == sp.Rational(3, 2)
    assert sp.simplify(sp.diff(ei, s) - 10 / (6 - s)**2) == 0
    assert sp.simplify(sp.diff(ei, s, 2) - 20 / (6 - s)**3) == 0
    checks.append({
        "name": "excitatory_inhibitory_ratio_hyperexcitability",
        "passed": True,
        "ei_at_suvr_1": 1.0,
        "ei_at_suvr_2": 1.5,
        "strictly_increasing_and_convex_on_lt_6": True,
    })

    # 3. p-tau181 monomer affine reduction & sensitivity hierarchy (Eq. 7)
    C1 = sp.Rational(812, 1000)
    C2 = sp.Rational(53, 100)
    C3 = sp.Rational(-193, 100)
    C4 = sp.Rational(23, 100)
    C5 = sp.Rational(30, 1)
    C6 = sp.Rational(43, 100)
    C7 = sp.Rational(145, 100)
    C8 = sp.Rational(-4, 100)
    m, o, pr, pl, t = sp.symbols("m o pr pl t", real=True)
    ptau = C1 + C2 * (C3 + C4 * (1 - (m - C5) / C5) + C6 * o + C7 * pr + C8 * pl)
    sens = {
        "proto": sp.diff(ptau, pr),
        "oligo": sp.diff(ptau, o),
        "plaque": sp.diff(ptau, pl),
        "mono": sp.diff(ptau, m),
    }
    assert sens["proto"] == sp.Rational(7685, 10000)
    assert sens["oligo"] == sp.Rational(2279, 10000)
    assert sens["plaque"] == sp.Rational(-212, 10000)
    assert sens["mono"] == sp.Rational(-1219, 300000)
    assert abs(sens["mono"]) < abs(sens["plaque"]) < abs(sens["oligo"]) < abs(sens["proto"])
    checks.append({
        "name": "ptau_monomer_affine_reduction_and_sensitivities",
        "passed": True,
        "exact_sensitivities": {k: str(v) for k, v in sens.items()},
    })

    # 4. Anti-amyloid clearance counterfactuals (Eq. 7)
    base = ptau.subs({m: 1, o: 1, pr: 1, pl: 1})
    assert base == sp.Rational(301211, 300000)
    clear_proto = ptau.subs({m: 1, o: 1, pr: 0, pl: 1})
    clear_oligo = ptau.subs({m: 1, o: 0, pr: 1, pl: 1})
    clear_plaque = ptau.subs({m: 1, o: 1, pr: 1, pl: 0})
    clear_both = ptau.subs({m: 1, o: 0, pr: 0, pl: 1})
    assert clear_proto == sp.Rational(70661, 300000)
    assert clear_both == sp.Rational(2291, 300000)
    assert clear_plaque - base == sp.Rational(212, 10000)
    checks.append({
        "name": "anti_amyloid_clearance_counterfactuals",
        "passed": True,
        "baseline_ptau_ratio": round(float(base), 6),
        "protofibril_clearance_ptau_ratio": round(float(clear_proto), 6),
        "oligo_plus_proto_clearance_ptau_ratio": round(float(clear_both), 6),
        "pure_plaque_clearance_delta": round(float(clear_plaque - base), 6),
    })

    # 5. Verbatim audit of Eq. (7): baseline gap +1211/300000 & missing parentheses on Ab_oligo*(t)
    gap = base - 1
    assert gap == sp.Rational(1211, 300000)
    c1_exact = C1 - gap
    assert c1_exact == sp.Rational(242389, 300000)
    ptau_lit = C1 + C2 * (C3 + C4 * (1 - (m - C5) / C5) + C6 * o * t + C7 * pr + C8 * pl)
    drift_10yr = ptau_lit.subs({m: 1, o: 1, t: 10, pr: 1, pl: 1}) - base
    assert drift_10yr == sp.Rational(20511, 10000)
    checks.append({
        "name": "verbatim_audit_eq7_baseline_gap_and_syntax",
        "passed": True,
        "baseline_gap_exact": "1211/300000",
        "c1_exact_normalization": "242389/300000",
        "literal_time_product_drift_at_t10": float(drift_10yr),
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
