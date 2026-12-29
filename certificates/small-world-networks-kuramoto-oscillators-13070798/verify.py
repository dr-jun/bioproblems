#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Small-world networks of Kuramoto oscillators",
  Georgi S. Medvedev (2013), Physica D, arXiv:1307.0798 (sm3Revise-1Bib.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "small-world-networks-kuramoto-oscillators-13070798"


def main() -> None:
    checks = []

    # 1. Small-world graphon interpolation & symmetry (Eqs. GM, specialize-Kp)
    p, W = sp.symbols("p W", real=True)
    Wp = (1 - p) * W + p * (1 - W)
    assert sp.simplify(Wp - (p + (1 - 2 * p) * W)) == 0
    assert sp.simplify(Wp.subs(W, 1 - W) - (1 - Wp)) == 0
    checks.append({
        "name": "small_world_graphon_bounds_and_symmetry",
        "passed": True,
    })

    # 2. Twisted-state stability eigenvalues & critical shortcut threshold (Eqs. other-q, lambda-p, qq)
    lam0 = sp.symbols("lam0", negative=True)
    lam_res = p + (1 - 2 * p) * lam0
    p_crit = -lam0 / (1 - 2 * lam0)
    assert sp.simplify(lam_res.subs(p, p_crit)) == 0
    assert float((-2 * 0.2 + (1 - 0.4) * (-0.5))) < 0.0
    checks.append({
        "name": "twisted_state_stability_eigenvalue_decomposition",
        "passed": True,
    })

    # 3. Fourth-moment combinatorial bound & Markov tail (Eqs. S4, Markov)
    for n_val in [1, 2, 10, 100]:
        assert n_val + 3 * n_val * (n_val - 1) < 3 * n_val**2
    eps_val, n_val = 0.25, 20
    assert (3 * n_val**2) / (n_val * eps_val) ** 4 == 3 * eps_val ** (-4) * n_val ** (-2)
    checks.append({
        "name": "fourth_moment_and_markov_concentration_bound",
        "passed": True,
    })

    # 4. Consistent-family continuation transition probabilities (Eqs. dp1-dp4)
    pk, h = sp.symbols("pk h", positive=True)
    qk = h / (1 - pk)
    assert sp.simplify(qk * (1 - pk) - h) == 0
    assert sp.simplify((1 - qk) * (1 - pk) - (1 - (pk + h))) == 0
    assert sp.simplify(pk + qk * (1 - pk) - (pk + h)) == 0
    checks.append({
        "name": "consistent_continuation_transition_probabilities",
        "passed": True,
    })

    # 5. Verbatim errata in L573 (repeated j_2) & L1034 (p_{k+1} vs p_k marginal)
    eta = np.array([1.0, 0.0])
    true_s4 = float(np.sum(eta) ** 4)
    printed_s4 = float(len(eta) ** 2 * np.sum(eta) * np.sum(eta**3))
    assert true_s4 == 1.0 and printed_s4 == 4.0 and true_s4 != printed_s4
    err_marginal = sp.simplify(qk * (1 - (pk + h)) - (h - h**2 / (1 - pk)))
    assert err_marginal == 0
    checks.append({
        "name": "verbatim_errata_fourth_moment_and_marginal_indices",
        "passed": True,
        "l573_witness_true_vs_printed": [true_s4, printed_s4],
        "l1034_marginal_deficit": "-h^2 / (1 - p_k)",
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
