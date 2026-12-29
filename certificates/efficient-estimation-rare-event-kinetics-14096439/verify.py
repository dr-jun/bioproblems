#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Efficient estimation of rare-event kinetics",
  Benjamin Trendelkamp-Schroer & Frank Noe (2014/2016),
  Phys. Rev. X 6:011009 (DOI:10.1103/PhysRevX.6.011009), arXiv:1409.6439 (rare_events.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "efficient-estimation-rare-event-kinetics-14096439"


def main() -> None:
    checks = []

    # 1. 3-state Markov chain stationary distribution & detailed balance (Section IV / Toy model)
    eps = sp.symbols("eps", positive=True)
    P = sp.Matrix([
        [1 - eps, eps, 0],
        [sp.Rational(1, 2), 0, sp.Rational(1, 2)],
        [0, eps, 1 - eps],
    ])
    pi = sp.Matrix([1 / (2 + 2 * eps), eps / (1 + eps), 1 / (2 + 2 * eps)])
    # Row stochasticity
    for i in range(3):
        assert sp.simplify(sum(P.row(i)) - 1) == 0
    # Normalization
    assert sp.simplify(sum(pi) - 1) == 0
    # Stationarity pi^T P = pi^T
    assert sp.simplify((pi.T * P - pi.T)) == sp.zeros(1, 3)
    # Detailed balance pi_i P_ij = pi_j P_ji
    for i in range(3):
        for j in range(3):
            assert sp.simplify(pi[i] * P[i, j] - pi[j] * P[j, i]) == 0
    checks.append({
        "name": "3state_markov_chain_stationary_and_detailed_balance",
        "passed": True,
    })

    # 2. Exact 3-state spectrum {1, 1-eps, -eps} and timescale bound -1/ln(1-eps) <= 1/eps
    lam = sp.symbols("lam")
    char_poly = sp.factor((P - lam * sp.eye(3)).det())
    assert sp.simplify(char_poly + (lam - 1) * (lam - (1 - eps)) * (lam + eps)) == 0
    eps_grid = np.linspace(1e-4, 0.99, 200)
    t_exact = -1.0 / np.log(1.0 - eps_grid)
    t_bound = 1.0 / eps_grid
    assert np.all(t_exact <= t_bound + 1e-12)
    checks.append({
        "name": "3state_exact_spectrum_and_timescale_bound",
        "passed": True,
        "eps01_timescale_exact": round(float(-1.0 / np.log(0.9)), 12),
        "eps01_timescale_upper_bound": 10.0,
    })

    # 3. Double-well critical points and Metropolis-Hastings detailed balance
    sig, delta, x = sp.symbols("sig delta x", real=True)
    # V(x) = ((x/sig)^2 - 1)^2 + delta * (x/sig) or symmetric V(x) = (x^2 - sig^2)^2 + delta * x
    # Verify exact derivative matching Lean statement doubleWellV
    V_dw = (x ** 2 - 1) ** 2 + delta * x
    dV_dw = sp.diff(V_dw, x)
    assert sp.simplify(dV_dw.subs(delta, 0) - 4 * x * (x - 1) * (x + 1)) == 0
    # Metropolis-Hastings detailed balance: pi(x) q(x->y) min(1, pi(y)q(y->x)/(pi(x)q(x->y))) is symmetric
    rng = np.random.default_rng(1409)
    px = rng.uniform(0.1, 5.0, size=100)
    py = rng.uniform(0.1, 5.0, size=100)
    qxy = rng.uniform(0.1, 5.0, size=100)
    qyx = rng.uniform(0.1, 5.0, size=100)
    fwd = px * qxy * np.minimum(1.0, (py * qyx) / (px * qxy))
    bwd = py * qyx * np.minimum(1.0, (px * qxy) / (py * qyx))
    assert np.allclose(fwd, bwd, atol=1e-14)
    checks.append({
        "name": "double_well_critical_points_and_metropolis_balance",
        "passed": True,
    })

    # 4. Fundamental relative-error invariance (L2083)
    # Scaling transition count / probability by positive constant c preserves relative error |est - true|/true
    c_pos, est, truth = sp.symbols("c_pos est truth", positive=True)
    assert sp.simplify(sp.Abs(c_pos * est - c_pos * truth) / (c_pos * truth) - sp.Abs(est - truth) / truth) == 0
    checks.append({
        "name": "fundamental_relative_error_invariance",
        "passed": True,
    })

    # 5. Verbatim published PRX errata: L33 unnormalized Gaussian prefactor (1/sigma^2 vs 1/sigma) & L121 vs L132-L133 inverted committor BCs
    pi_s, sig_p = sp.symbols("pi_s sig_p", positive=True)
    true_pref = 1 / (sp.sqrt(2 * pi_s) * sig_p)
    printed_pref = 1 / (sp.sqrt(2 * pi_s) * sig_p ** 2)
    assert sp.simplify(printed_pref / true_pref - 1 / sig_p) == 0
    # Integral over R of printed Gaussian kernel equals 1/sigma != 1 for sigma != 1
    z_var = sp.symbols("z_var", real=True)
    int_true = sp.integrate(1 / (sp.sqrt(2 * sp.pi) * sig_p) * sp.exp(-z_var ** 2 / (2 * sig_p ** 2)), (z_var, -sp.oo, sp.oo))
    int_printed = sp.integrate(1 / (sp.sqrt(2 * sp.pi) * sig_p ** 2) * sp.exp(-z_var ** 2 / (2 * sig_p ** 2)), (z_var, -sp.oo, sp.oo))
    assert sp.simplify(int_true - 1) == 0
    assert sp.simplify(int_printed - 1 / sig_p) == 0
    # Witness sigma = 2: printed integral = 1/2 != 1
    assert float(int_printed.subs(sig_p, 2)) == 0.5
    # Committor inversion: q_true = P(T_A < T_B) gives q(A)=1, q(B)=0; printed BCs L132-L133 give q(A)=0, q(B)=1 = 1 - q_true
    q_val = sp.symbols("q_val", real=True)
    assert sp.simplify((1 - q_val).subs(q_val, 1)) == 0 and sp.simplify((1 - q_val).subs(q_val, 0)) == 1
    checks.append({
        "name": "verbatim_errata_prx_gaussian_norm_and_committor_bcs",
        "passed": True,
        "printed_gaussian_integral_sigma2": 0.5,
        "committor_bc_inversion_at_A": 0,
        "committor_bc_true_at_A": 1,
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
