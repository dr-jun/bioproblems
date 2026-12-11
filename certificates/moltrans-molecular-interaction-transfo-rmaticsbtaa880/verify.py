#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: MolTrans Molecular Interaction Transformer (DTI Prediction)
Problem ID: moltrans-molecular-interaction-transfo-rmaticsbtaa880
Source: Huang K, Xiao C, Glass LM, Sun J (2021),
        Bioinformatics 37(6):830-836 (PMC8098026, Eqs. 1-6).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Logistic sigmoid head and exact BCE negative log-likelihood derivatives (Eqs. 5-6)
    a, y = sp.symbols("a y", real=True)
    sig = 1 / (1 + sp.exp(-a))
    dsig = sp.simplify(sp.diff(sig, a) - sig * (1 - sig))
    assert dsig == 0
    assert sp.simplify(sig.subs(a, -a) - (1 - sig)) == 0

    nll = -(y * sp.log(sig) + (1 - y) * sp.log(1 - sig))
    grad = sp.simplify(sp.diff(nll, a) - (sig - y))
    hess = sp.simplify(sp.diff(nll, a, 2) - sig * (1 - sig))
    assert grad == 0
    assert hess == 0

    # 2. Strict proper scoring rule optimality of expected BCE score S(q, p) = q log p + (1-q) log(1-p)
    q, p = sp.symbols("q p", positive=True)
    S = q * sp.log(p) + (1 - q) * sp.log(1 - p)
    dS_dp = sp.simplify(sp.diff(S, p))
    d2S_dp2 = sp.simplify(sp.diff(S, p, 2))
    assert sp.simplify(dS_dp.subs(p, q)) == 0
    assert sp.simplify(d2S_dp2.subs(p, q) + 1 / (q * (1 - q))) == 0

    # 3. Orthogonal invariance of pairwise sub-structure dot-product interaction map (Eq. 3)
    theta = sp.Symbol("theta", real=True)
    Q = sp.Matrix([[sp.cos(theta), -sp.sin(theta)], [sp.sin(theta), sp.cos(theta)]])
    e = sp.Matrix(sp.symbols("e1 e2", real=True))
    f = sp.Matrix(sp.symbols("f1 f2", real=True))
    assert sp.simplify((Q * e).dot(Q * f) - e.dot(f)) == 0

    payload = {
        "problem_id": "moltrans-molecular-interaction-transfo-rmaticsbtaa880",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "sigmoid_symmetry_and_derivative_eq5", "dsigma_da": "sigma*(1-sigma)", "ok": True},
            {"name": "bce_nll_gradient_and_convexity_eq6", "grad": "sigma(a)-y", "hess": "sigma(a)*(1-sigma(a))", "ok": True},
            {"name": "strict_proper_scoring_rule_stationary_concavity", "dS_dp_at_q": 0, "d2S_dp2_at_q": "-1/(q*(1-q))", "ok": True},
            {"name": "pairwise_dot_orthogonal_invariance_eq3", "residual": 0, "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
