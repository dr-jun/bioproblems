#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Pattern Formation in a Spiking Neural-Field of Renewal Neurons",
  Gregory Dumont & Carmen Oana Tarniceriu (2024), arXiv:2406.01167 (Pattern_arxiv.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "pattern-formation-spiking-neural-field-240601167"


def main() -> None:
    checks = []

    # 1. Asynchronous renewal steady state & torus volume scaling (Eqs. ss, SFR)
    pi_s, mu = sp.symbols("pi_s mu", positive=True)
    n_dim = 2
    vol = (2 * pi_s) ** n_dim
    A_inf = mu / vol
    assert sp.simplify(1 / (vol * A_inf) - 1 / mu) == 0
    assert sp.simplify(A_inf * (1 / mu) - 1 / vol) == 0
    checks.append({
        "name": "asynchronous_renewal_steady_state_and_hazard_scaling",
        "passed": True,
    })

    # 2. Exponential synaptic filter Laplace transform properties (L608, L633)
    tau, lam = sp.symbols("tau lam", positive=True)
    kappa = 1 / (1 + tau * lam)
    assert kappa.subs(lam, 0) == 1
    assert sp.simplify(sp.diff(kappa, lam) + tau / (1 + tau * lam) ** 2) == 0
    checks.append({
        "name": "synaptic_filter_laplace_properties",
        "passed": True,
    })

    # 3. Exact Wilson-Cowan factorization of true Poisson characteristic equation
    S, Jhat, Sp, qTot = sp.symbols("S Jhat Sp qTot", positive=True)
    C_true = 1 - Jhat * kappa * Sp * qTot - S / (S + lam) + Jhat * kappa * Sp * qTot * (S / (S + lam))
    C_fac = (lam / (S + lam)) * (1 - Jhat * kappa * Sp * qTot)
    assert sp.simplify(C_true - C_fac) == 0
    assert sp.simplify(C_true.subs(lam, 0)) == 0
    checks.append({
        "name": "true_poisson_wilson_cowan_factorization",
        "passed": True,
    })

    # 4. Verbatim sign erratum in L629 / L369 (charPrinted vs charTrue)
    C_print = 1 - Jhat * kappa * Sp * qTot - S / (S + lam) - Jhat * kappa * Sp * qTot * (S / (S + lam))
    diff_C = sp.simplify(C_print - C_true)
    assert sp.simplify(diff_C + 2 * Jhat * kappa * Sp * qTot * S / (S + lam)) == 0
    assert sp.simplify(C_print.subs(lam, 0) + 2 * Jhat * Sp * qTot) == 0
    checks.append({
        "name": "verbatim_erratum_l629_characteristic_sign_flip",
        "passed": True,
        "printed_at_lambda0_witness": float(C_print.subs({S: 1, lam: 0, Jhat: 2, tau: 1, Sp: 1, qTot: 1})),
    })

    # 5. Verbatim erratum in L1365: f_1(A) = (2 pi A)^{-n} vs (A (2 pi)^n)^{-1}
    A = sp.symbols("A", positive=True)
    f2_corr = 1 / (A * (2 * pi_s) ** 2)
    f2_err = 1 / (2 * pi_s * A) ** 2
    assert sp.simplify(f2_err - f2_corr / A) == 0
    assert abs(float(f2_corr.subs({pi_s: 1, A: 2})) - 0.125) < 1e-15
    assert abs(float(f2_err.subs({pi_s: 1, A: 2})) - 0.0625) < 1e-15
    checks.append({
        "name": "verbatim_erratum_l1365_asynchronous_exponent",
        "passed": True,
        "witness_n2_A2_correct_vs_printed": [0.125, 0.0625],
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
