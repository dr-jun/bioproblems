#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Piecewise-Linear Recurrent Neural Networks (PLRNN)
Problem ID: state-space-approach-piecewise-linear-nalpcbi1005542
Source: Durstewitz D (2017), PLoS Computational Biology 13(6):e1005542
        (DOI: 10.1371/journal.pcbi.1005542, PMID: 28574992, PMC5456035).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    a1, a2, w12, w21, th1, th2 = sp.symbols("a1 a2 w12 w21 th1 th2", real=True)
    A = sp.Matrix([[a1, 0], [0, a2]])
    W = sp.Matrix([[0, w12], [w21, 0]])
    I = sp.eye(2)
    th = sp.Matrix([th1, th2])

    # 1. Exact Eq. (2) fixed-point formulas across all 4 subregions of 2-neuron PLRNN
    # Region (1,0): unit 1 active, unit 2 inactive (Omega = {2})
    W_10 = sp.Matrix([[0, 0], [w21, 0]])
    z_10 = sp.simplify((A + W_10 - I).inv() * W_10 * th)
    assert sp.simplify(z_10 - sp.Matrix([0, -w21 * th1 / (1 - a2)])) == sp.zeros(2, 1)

    # Region (0,1): unit 1 inactive, unit 2 active (Omega = {1})
    W_01 = sp.Matrix([[0, w12], [0, 0]])
    z_01 = sp.simplify((A + W_01 - I).inv() * W_01 * th)
    assert sp.simplify(z_01 - sp.Matrix([-w12 * th2 / (1 - a1), 0])) == sp.zeros(2, 1)

    # Region (1,1): both units active (Omega = empty)
    z_11 = sp.simplify((A + W - I).inv() * W * th)
    Delta = (1 - a1) * (1 - a2) - w12 * w21
    expected_11 = sp.Matrix([
        (-w12 * (1 - a2) * th2 - w12 * w21 * th1) / Delta,
        (-w21 * (1 - a1) * th1 - w12 * w21 * th2) / Delta,
    ])
    assert sp.simplify(z_11 - expected_11) == sp.zeros(2, 1)

    # 2. Eigenvalue stability for canonical mutual-inhibition working-memory witness
    sub = {a1: sp.Rational(1, 2), a2: sp.Rational(1, 2), w12: -1, w21: -1, th1: -1, th2: -1}
    J_10 = (A + W_10).subs(sub)
    J_01 = (A + W_01).subs(sub)
    J_11 = (A + W).subs(sub)
    eigs_10 = sorted(float(e) for e in J_10.eigenvals().keys())
    eigs_01 = sorted(float(e) for e in J_01.eigenvals().keys())
    eigs_11 = sorted(float(e) for e in J_11.eigenvals().keys())
    assert eigs_10 == [0.5] and eigs_01 == [0.5]
    assert eigs_11 == [-0.5, 1.5]  # Unstable saddle separating two stable attractors!

    # 3. Exact Gaussian integration-by-parts verification of Durstewitz Eq. (11) E-step moments
    z, mu, th_s = sp.symbols("z mu th_s", real=True)
    sig = sp.symbols("sig", positive=True)
    pdf = sp.exp(-((z - mu) ** 2) / (2 * sig ** 2)) / (sp.sqrt(2 * sp.pi) * sig)
    Nk = pdf.subs(z, th_s)
    Fk = sp.Rational(1, 2) * sp.erfc((th_s - mu) / (sp.sqrt(2) * sig))
    E_phi = sp.simplify(sp.integrate((z - th_s) * pdf, (z, th_s, sp.oo)))
    E_phi_eq11 = sp.simplify(sig ** 2 * Nk + (mu - th_s) * Fk)
    assert sp.simplify((E_phi - E_phi_eq11).rewrite(sp.erf)) == 0

    E_phi2 = sp.simplify(sp.integrate((z - th_s) ** 2 * pdf, (z, th_s, sp.oo)))
    E_phi2_eq11 = sp.simplify(((mu - th_s) ** 2 + sig ** 2) * Fk + (mu - th_s) * sig ** 2 * Nk)
    assert sp.simplify((E_phi2 - E_phi2_eq11).rewrite(sp.erf)) == 0

    payload = {
        "problem_id": "state-space-approach-piecewise-linear-nalpcbi1005542",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "eq2_region_fixed_points_symbolic_2d", "ok": True},
            {"name": "mutual_inhibition_working_memory_bistability_eigenvalues", "attractor_eigs": eigs_10, "saddle_eigs": eigs_11, "ok": True},
            {"name": "eq11_truncated_gaussian_first_moment_exact", "ok": True},
            {"name": "eq11_truncated_gaussian_second_moment_exact", "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
