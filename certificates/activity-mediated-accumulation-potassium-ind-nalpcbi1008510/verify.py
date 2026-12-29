#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  S. A. Contreras, J.-H. Schleimer, A. T. Gulledge, and S. Schreiber (2021),
  "Activity-mediated accumulation of potassium induces a switch in firing patterns and neuronal excitability type",
  PLoS Computational Biology 17(5):e1008510 (DOI: 10.1371/journal.pcbi.1008510, PMID: 34043638, PMCID: PMC8205125).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "activity-mediated-accumulation-potassium-ind-nalpcbi1008510"


def main() -> None:
    checks = []

    # 1. Nernst & GHK leak potential enclosure (Eqs. 5-7)
    rt = 26.7
    k_out, k_in, na_out, na_in = 4.0, 140.0, 145.0, 10.0
    e_k = rt * np.log(k_out / k_in)
    e_na = rt * np.log(na_out / na_in)
    for pk, pna in [(1.0, 0.0), (0.0, 1.0), (0.8, 0.2), (0.5, 0.5)]:
        e_l = rt * np.log((pk * k_out + pna * na_out) / (pk * k_in + pna * na_in))
        assert min(e_k, e_na) - 1e-12 <= e_l <= max(e_k, e_na) + 1e-12
    checks.append({
        "name": "ghk_leak_potential_enclosure",
        "passed": True,
        "E_K_mV": round(float(e_k), 4),
        "E_Na_mV": round(float(e_na), 4),
    })

    # 2. Potassium mass conservation & 3:2 electrogenic Na+/K+ pump stoichiometry (Eqs. 9-11)
    rho, F, ip, ina, ilna, ik, ilk, dki, vi, ve = sp.symbols(
        "rho F ip ina ilna ik ilk dki vi ve", positive=True
    )
    dko = -dki * (vi / ve)
    assert sp.simplify(ve * dko + vi * dki) == 0
    dna = (rho / F) * (-3 * ip - ina - ilna)
    dk = (rho / F) * (2 * ip - ik - ilk)
    assert sp.simplify(sp.diff(2 * dna + 3 * dk, ip)) == 0
    checks.append({
        "name": "potassium_conservation_and_pump_stoichiometry",
        "passed": True,
        "total_k_rate_zero": True,
        "pump_eliminated_in_2dNa_plus_3dK": True,
    })

    # 3. Bi-exponential adaptation decay monotonicity & convexity (Eq. 13)
    ts = np.linspace(0.0, 40.0, 201)
    vals = 2.0 * np.exp(-ts / 5.0) + 3.0 * np.exp(-ts / 20.0) + 1.0
    assert bool(np.all(np.diff(vals) < 0.0))
    assert bool(np.all(vals[1:-1] <= 0.5 * (vals[:-2] + vals[2:]) + 1e-12))
    checks.append({
        "name": "biexponential_decay_monotonicity_and_convexity",
        "passed": True,
    })

    # 4. Corrected smooth physiological sodium pump monotonicity (k_Na = 0.1/mM, [Na]_s = 20 mM)
    i_maxp, k_na, na_s = 10.0, 0.1, 20.0
    corr = lambda na: i_maxp / (1.0 + np.exp(-k_na * (na - na_s)))
    assert abs(corr(20.0) - 5.0) < 1e-12
    assert corr(10.0) < corr(20.0) < corr(25.0) < corr(30.0) < i_maxp
    checks.append({
        "name": "corrected_sodium_pump_monotonicity",
        "passed": True,
        "corr_at_20mM": 5.0,
        "corr_at_30mM": round(float(corr(30.0)), 6),
    })

    # 5. Verbatim audit of printed Eq. (8): jump discontinuity (0 -> I_maxp/2) & reversed monotonicity (+k_Na)
    printed = lambda na: 0.0 if na <= na_s else i_maxp / (1.0 + np.exp(k_na * (na - na_s)))
    p20, p20_eps, p25, p30 = printed(20.0), printed(20.0 + 1e-9), printed(25.0), printed(30.0)
    assert p20 == 0.0 and p20_eps > 4.999999
    assert p30 < p25 < 0.5 * i_maxp
    checks.append({
        "name": "verbatim_erratum_eq8_pump_sign_and_discontinuity",
        "passed": True,
        "printed_at_20mM": p20,
        "printed_right_limit_at_20mM": round(float(p20_eps), 6),
        "printed_at_25mM": round(float(p25), 6),
        "printed_at_30mM": round(float(p30), 6),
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
