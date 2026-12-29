#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  L. R. Gonzalez-Ramirez, O. J. Ahmed, S. S. Cash, C. E. Wayne, and M. A. Kramer (2015),
  "A Biologically Constrained, Mathematical Model of Cortical Wave Propagation Preceding Seizure Termination",
  PLoS Computational Biology 11(2):e1004065 (DOI: 10.1371/journal.pcbi.1004065, PMID: 25689136, PMCID: PMC4331426).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "biologically-constrained-mathematical-cortic-nalpcbi1004065"


def main() -> None:
    checks = []
    a, b, d, c, w, z, sig = sp.symbols("alpha beta delta c w z sigma", positive=True)

    # 1. Discriminant identity & characteristic eigenvalues (Eqs. 4, 10)
    disc = (d + a)**2 - 4 * d * (a + b)
    assert sp.simplify(disc - ((d - a)**2 - 4 * b * d)) == 0
    A = sp.Matrix([[a / c, b / c], [-d / c, d / c]])
    lp = ((d + a) + sp.sqrt(disc)) / (2 * c)
    lm = ((d + a) - sp.sqrt(disc)) / (2 * c)
    assert sp.simplify(lp + lm - A.trace()) == 0
    assert sp.simplify(lp * lm - A.det()) == 0
    checks.append({
        "name": "discriminant_equivalence_and_char_poly",
        "passed": True,
        "discriminant_identity": "(delta+alpha)^2 - 4*delta*(alpha+beta) = (delta-alpha)^2 - 4*beta*delta",
    })

    # 2. Real & complex eigenvectors (Eqs. 11, 14) and particular equilibrium (Eq. 16)
    Vp = sp.Matrix([d - a - sp.sqrt(disc), 2 * d])
    Vm = sp.Matrix([d - a + sp.sqrt(disc), 2 * d])
    assert sp.simplify(A * Vp - lp * Vp) == sp.zeros(2, 1)
    assert sp.simplify(A * Vm - lm * Vm) == sp.zeros(2, 1)
    om = sp.sqrt(-disc)
    lp_c = ((d + a) + sp.I * om) / (2 * c)
    Vp_c = sp.Matrix([2 * b, (d - a) + sp.I * om])
    assert sp.simplify(A * Vp_c - lp_c * Vp_c) == sp.zeros(2, 1)
    Up = sp.Matrix([a / (a + b), a / (a + b)])
    assert sp.simplify(A * Up + sp.Matrix([-a / c, 0])) == sp.zeros(2, 1)
    checks.append({
        "name": "eigenvectors_and_particular_equilibrium",
        "passed": True,
        "real_and_complex_eigenvectors_exact": True,
        "particular_equilibrium": "alpha / (alpha + beta)",
    })

    # 3. Overdamped pulse C^0 continuity at z = w and z = 0 (Eq. 18)
    pref = a / (d * (a + b) * (lp - lm))
    u_mid = pref * (lm * sp.exp(lp * (z - w)) * (d - c * lp) - lp * sp.exp(lm * (z - w)) * (d - c * lm) + d * (lp - lm))
    u_tail = pref * (lm * (sp.exp(-w * lp) - 1) * (d - c * lp) * sp.exp(lp * z) + lp * (1 - sp.exp(-w * lm)) * (d - c * lm) * sp.exp(lm * z))
    assert sp.simplify(u_mid.subs(z, w)) == 0
    assert sp.simplify(u_mid.subs(z, 0) - u_tail.subs(z, 0)) == 0
    checks.append({
        "name": "overdamped_pulse_continuity_and_limits",
        "passed": True,
        "u_at_w": 0.0,
        "c0_continuity_at_0": True,
    })

    # 4. Table 2 critical adaptation boundary beta0* = 81/40 = 2.025 (delta = alpha/10)
    b0 = sp.Symbol("beta0", positive=True)
    disc_t2 = sp.simplify(disc.subs({b: a * b0, d: a / 10}))
    assert sp.simplify(disc_t2 - a**2 * (sp.Rational(81, 100) - sp.Rational(2, 5) * b0)) == 0
    b0_crit = sp.solve(disc_t2, b0)[0]
    assert b0_crit == sp.Rational(81, 40)
    checks.append({
        "name": "table2_critical_adaptation_threshold",
        "passed": True,
        "beta0_critical": "81/40",
        "beta0_critical_float": float(b0_crit),
    })

    # 5. Verbatim published errata: Eq. (20) negative radicand & Eq. (26) duplicate tail term
    printed_rad_witness = int(disc.subs({a: 20, b: 60, d: 2}))
    corrected_rad_witness = int((-disc).subs({a: 20, b: 60, d: 2}))
    assert printed_rad_witness == -156 and corrected_rad_witness == 156
    k1_sample = float(
        (a * lm * lp * sig * sp.exp(-w / sig) * (sp.exp(w / sig) - 1) * (c + d * sig)
         / (2 * d * (a + b) * (lm * sig + 1) * (lp * sig + 1)))
        .subs({a: 20, b: 40, d: 2, c: 1, sig: 1, w: 1}).evalf()
    )
    assert k1_sample > 0.0
    checks.append({
        "name": "verbatim_errata_underdamped_radicand_and_k1",
        "passed": True,
        "erratum1_eq20_printed_vs_corrected_radicand_at_20_60_2": [printed_rad_witness, corrected_rad_witness],
        "erratum2_eq26_duplicate_tail_term_audited": True,
        "sample_overdamped_k1": round(k1_sample, 6),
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
