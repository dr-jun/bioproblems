#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: PSLL Persistent Sheaf Laplacian for Protein-Ligand Binding Affinity
Problem ID: psll-persistent-sheaf-laplacian-learning-260905475
Source: Zia M, Jones B, Wei GW (2026),
        PSLL: Persistent Sheaf Laplacian Learning for Protein-Ligand Binding Affinity Prediction,
        arXiv:2609.05475.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    q0, q1, q2 = sp.symbols("q0 q1 q2", real=True, nonzero=True)
    r01, r02, r12, rho01, rho02, rho12 = sp.symbols("r01 r02 r12 rho01 rho02 rho12", positive=True)
    u0, u1, u2 = sp.symbols("u0 u1 u2", real=True)

    # 1. 0D VR charge-weighted sheaf coboundary & Laplacian on 3-atom path/triangle (Eqs. 30-31)
    D_vr = sp.Matrix([
        [-q1 / r01, q0 / r01, 0],
        [-q2 / r02, 0, q0 / r02],
        [0, -q2 / r12, q1 / r12],
    ])
    L0_vr = sp.simplify(D_vr.T * D_vr)
    assert L0_vr == L0_vr.T

    qvec = sp.Matrix([q0, q1, q2])
    uvec = sp.Matrix([u0, u1, u2])
    assert sp.simplify(D_vr * qvec) == sp.zeros(3, 1)
    assert sp.simplify(L0_vr * qvec) == sp.zeros(3, 1)

    quad = sp.simplify((uvec.T * L0_vr * uvec)[0])
    dirichlet = (
        ((q0 * u1 - q1 * u0) / r01)**2
        + ((q0 * u2 - q2 * u0) / r02)**2
        + ((q1 * u2 - q2 * u1) / r12)**2
    )
    assert sp.simplify(quad - dirichlet) == 0
    tr_expected = (q0**2 + q1**2) / r01**2 + (q0**2 + q2**2) / r02**2 + (q1**2 + q2**2) / r12**2
    assert sp.simplify(L0_vr.trace() - tr_expected) == 0

    # 2. 1D Alpha-complex sheaf coboundary compatibility & non-Gabriel audit (Eqs. 35, 37)
    D0_alpha = sp.Matrix([
        [-q1 / rho01, q0 / rho01, 0],
        [-q2 / rho02, 0, q0 / rho02],
        [0, -q2 / rho12, q1 / rho12],
    ])
    D1_pub = sp.Matrix([[q2 / (r02 * r12), -q1 / (r01 * r12), q0 / (r01 * r02)]])
    comp_pub = sp.simplify(D1_pub * D0_alpha)

    assert sp.simplify(comp_pub[0, 0] - (q1 * q2 / r12) * (1 / (r01 * rho02) - 1 / (r02 * rho01))) == 0
    assert sp.simplify(comp_pub[0, 1] - (q0 * q2 / r02) * (1 / (r12 * rho01) - 1 / (r01 * rho12))) == 0
    assert sp.simplify(comp_pub[0, 2] - (q0 * q1 / r01) * (1 / (r02 * rho12) - 1 / (r12 * rho02))) == 0

    # Gabriel exactness: rho == r => D1_pub * D0_alpha == 0
    assert sp.simplify(comp_pub.subs({rho01: r01, rho02: r02, rho12: r12})) == sp.zeros(1, 3)

    # Non-Gabriel obtuse triangle audit: r=(3, 5, 3), rho=(3, 6, 3), q=(1, 1, 1)
    ng_vals = {q0: 1, q1: 1, q2: 1, r01: 3, r02: 5, r12: 3, rho01: 3, rho02: 6, rho12: 3}
    comp_ng = comp_pub.subs(ng_vals)
    assert comp_ng[0, 0] == sp.Rational(-1, 270) and comp_ng[0, 0] != 0
    assert comp_ng[0, 1] == 0
    assert comp_ng[0, 2] == sp.Rational(1, 270) and comp_ng[0, 2] != 0

    # Scale-consistent repair: replace r by rho in D1
    D1_corr = sp.Matrix([[q2 / (rho02 * rho12), -q1 / (rho01 * rho12), q0 / (rho01 * rho02)]])
    assert sp.simplify(D1_corr * D0_alpha) == sp.zeros(1, 3)

    # 3. 1D Alpha Laplacian PSD & Hodge kernel verification on concrete Gabriel triangle
    gab_vals = {q0: 1, q1: -1, q2: 2, r01: 2, r02: 2, r12: 2, rho01: 2, rho02: 2, rho12: 2}
    D0_g = D0_alpha.subs(gab_vals)
    D1_g = D1_pub.subs(gab_vals)
    assert D1_g * D0_g == sp.zeros(1, 3)
    L1_g = D0_g * D0_g.T + D1_g.T * D1_g
    assert L1_g == L1_g.T
    evals_L1 = sorted(float(ev.evalf()) for ev in L1_g.eigenvals().keys())
    assert all(ev >= -1e-12 for ev in evals_L1)
    assert L1_g.nullspace() == []  # filled triangle has beta_1 = 0!

    payload = {
        "problem_id": "psll-persistent-sheaf-laplacian-learning-260905475",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "vr_0d_sheaf_laplacian_dirichlet_energy_and_charge_kernel",
                "harmonic_charge_vector": "D_VR * q = 0 and L0_VR * q = 0",
                "trace_identity": "sum_edges (q_i^2 + q_j^2)/r_ij^2",
                "ok": True,
            },
            {
                "name": "alpha_1d_cochain_criterion_and_non_gabriel_audit",
                "cochain_criterion": "rho01/r01 = rho02/r02 = rho12/r12",
                "non_gabriel_witness_D1D0": [str(comp_ng[0, i]) for i in range(3)],
                "repaired_scale_consistent_D1D0": [0, 0, 0],
                "ok": True,
            },
            {
                "name": "gabriel_triangle_hodge_laplacian_spectrum",
                "L1_eigenvalues": [round(ev, 6) for ev in evals_L1],
                "filled_triangle_beta1": 0,
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
