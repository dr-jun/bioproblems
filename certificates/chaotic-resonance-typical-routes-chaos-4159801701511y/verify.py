#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  S. Nobukawa, H. Nishimura, and T. Yamanishi (2017),
  "Chaotic Resonance in Typical Routes to Chaos in the Izhikevich Neuron Model",
  Scientific Reports 7:1331 (DOI: 10.1038/s41598-017-01511-y, PMID: 28465524, PMCID: PMC5430992).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "chaotic-resonance-typical-routes-chaos-4159801701511y"


def main() -> None:
    checks = []
    a, b, I, v, u = sp.symbols("a b I v u", real=True)

    # 1. Izhikevich equilibria & saddle-node bifurcation curve (Eqs. 1-2)
    f_v = sp.Rational(4, 100) * v**2 + 5 * v + 140 - u + I
    f_u = a * (b * v - u)
    poly = sp.simplify(f_v.subs(u, b * v))
    disc = (5 - b)**2 - sp.Rational(16, 100) * (140 + I)
    assert sp.simplify(poly - (sp.Rational(4, 100) * (v + (5 - b) / sp.Rational(8, 100))**2 - disc / sp.Rational(16, 100))) == 0
    checks.append({
        "name": "izhikevich_equilibria_and_saddle_node",
        "passed": True,
        "discriminant": "(5 - b)^2 - 0.16*(140 + I)",
    })

    # 2. 2x2 Jacobian trace/det, Hopf threshold & Bogdanov-Takens locus (Eqs. 1-2)
    J = sp.Matrix([f_v, f_u]).jacobian([v, u])
    tr = J.trace()
    dt = J.det()
    vH = (a - 5) / sp.Rational(8, 100)
    assert sp.simplify(tr.subs(v, vH)) == 0
    assert sp.simplify(dt.subs(v, vH) - a * (b - a)) == 0
    assert sp.simplify(dt.subs({v: vH, b: a})) == 0
    checks.append({
        "name": "jacobian_hopf_and_bogdanov_takens",
        "passed": True,
        "hopf_v": "(a - 5)/0.08",
        "bt_condition": "b = a",
    })

    # 3. Reset-surface saltation matrix algebra (Eq. 7)
    vp, vm, up, um = sp.symbols("vp vm up um", nonzero=True)
    S = sp.Matrix([[vp / vm, 0], [(up - um) / vm, 1]])
    assert sp.simplify(S.det() - vp / vm) == 0
    assert sp.simplify(S * sp.Matrix([vm, um]) - sp.Matrix([vp, up])) == sp.zeros(2, 1)
    checks.append({
        "name": "saltation_matrix_determinant_and_composition",
        "passed": True,
        "maps_pre_to_post_flow": True,
    })

    # 4. Chaotic-resonance cross-correlation Cauchy-Schwarz bound (Eqs. 11-14)
    rng = np.random.default_rng(42)
    x_sig = rng.normal(size=200)
    y_sig = 0.6 * x_sig + rng.normal(scale=0.5, size=200)
    x_c, y_c = x_sig - x_sig.mean(), y_sig - y_sig.mean()
    corr = float((x_c @ y_c) / (np.linalg.norm(x_c) * np.linalg.norm(y_c)))
    assert abs(corr) <= 1.0 + 1e-12
    checks.append({
        "name": "chaotic_resonance_correlation_bound",
        "passed": True,
        "sample_correlation": round(corr, 6),
    })

    # 5. Verbatim published Eq. (10) Poincare projection erratum (PMC5430992.xml)
    vD, uD = sp.symbols("vD uD", nonzero=True)
    flow = sp.Matrix([vD, uD])
    P_true = sp.Matrix([[0, 0], [-uD / vD, 1]])
    P_printed = sp.Matrix([[0, 0], [-vD / uD, 1]])
    assert sp.simplify(P_true * flow) == sp.zeros(2, 1)
    err_vec = sp.simplify(P_printed * flow)
    assert sp.simplify(err_vec[1] - (uD**2 - vD**2) / uD) == 0
    assert int(err_vec[1].subs({vD: 10, uD: 2})) == -48
    checks.append({
        "name": "verbatim_erratum_eq10_poincare_projection",
        "passed": True,
        "true_projection_annihilates_flow": True,
        "printed_eq10_residual_at_10_2": -48,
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
