#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Reduced Cell-Based Phase Model for Planar Cell Polarity Alignment
Problem ID: reduced-based-phase-model-41598017176118
Source: Sugimura K, Kori H (2017), A reduced cell-based phase model for tissue polarity alignment
        through global anisotropic cues, Scientific Reports 7:17466 (PMC5727141, PMID:29234044).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact Ginzburg-Landau standing-wave polarity solution & biorthogonal adjoint (Eqs. 23-26)
    D0, theta = sp.symbols("D0 theta", real=True)
    amp = sp.sqrt(1 - D0)
    U = amp * sp.cos(theta)
    V = amp * sp.sin(theta)
    res_U = sp.trigsimp(U - (U**2 + V**2) * U + D0 * sp.diff(U, theta, 2))
    res_V = sp.trigsimp(V - (U**2 + V**2) * V + D0 * sp.diff(V, theta, 2))
    assert res_U == 0 and res_V == 0

    Y0 = sp.Matrix([-sp.diff(U, theta), -sp.diff(V, theta)])
    Z0 = sp.Matrix([sp.sin(theta), -sp.cos(theta)]) / (2 * sp.pi * amp)
    inner = sp.integrate(sp.trigsimp(Z0.dot(Y0)), (theta, 0, 2 * sp.pi))
    assert sp.simplify(inner - 1) == 0

    # Exact phase-reduction integral (Eq. 18 -> Eqs. 27-28)
    phi1, phi2, eta, d = sp.symbols("phi1 phi2 eta d", real=True)
    psi = sp.Symbol("psi", real=True)
    integrand = (sp.sin(eta - phi1 + psi) / (2 * sp.pi)) * (
        sp.cos(eta - phi1 + psi) + sp.cos(eta - phi2 - psi)
    )
    Gamma12 = sp.trigsimp(sp.integrate(integrand, (psi, -d / 2, d / 2)))
    expected_Gamma12 = (
        (sp.sin(d) / (4 * sp.pi)) * sp.sin(phi2 - phi1)
        + (sp.sin(d) / (4 * sp.pi)) * sp.sin(2 * (eta - phi1))
        + (d / (4 * sp.pi)) * sp.sin(2 * eta - phi1 - phi2)
    )
    assert sp.simplify(sp.expand_trig(Gamma12 - expected_Gamma12)) == 0

    # 2. Two-cell horizontal reduction (Eqs. 31-35) & global Lyapunov potential V2
    eps, a, b, c = sp.symbols("eps a b c", real=True)
    p1_dot = eps * (a * sp.sin(phi2 - phi1) - b * sp.sin(2 * phi1) - c * sp.sin(phi1 + phi2))
    p2_dot = eps * (a * sp.sin(phi1 - phi2) - b * sp.sin(2 * phi2) - c * sp.sin(phi1 + phi2))
    xi = phi1 + phi2
    zeta = phi1 - phi2
    xi_dot_ref = -2 * eps * (b * sp.cos(zeta) + c) * sp.sin(xi)
    zeta_dot_ref = -2 * eps * (a + b * sp.cos(xi)) * sp.sin(zeta)
    assert sp.simplify(sp.expand_trig((p1_dot + p2_dot) - xi_dot_ref)) == 0
    assert sp.simplify(sp.expand_trig((p1_dot - p2_dot) - zeta_dot_ref)) == 0

    V2 = -eps * (
        a * sp.cos(phi2 - phi1)
        + c * sp.cos(phi1 + phi2)
        + (b / 2) * (sp.cos(2 * phi1) + sp.cos(2 * phi2))
    )
    assert sp.simplify(sp.diff(V2, phi1) + p1_dot) == 0
    assert sp.simplify(sp.diff(V2, phi2) + p2_dot) == 0

    # Linearization at (phi*, phi*) for phi* = 0 and phi* = pi/2
    xi_s, zeta_s, phis = sp.symbols("xi_s zeta_s phis", real=True)
    J_red = sp.Matrix([
        [sp.diff(-2 * eps * (b * sp.cos(zeta_s) + c) * sp.sin(xi_s), xi_s),
         sp.diff(-2 * eps * (b * sp.cos(zeta_s) + c) * sp.sin(xi_s), zeta_s)],
        [sp.diff(-2 * eps * (a + b * sp.cos(xi_s)) * sp.sin(zeta_s), xi_s),
         sp.diff(-2 * eps * (a + b * sp.cos(xi_s)) * sp.sin(zeta_s), zeta_s)],
    ])
    J_zero = J_red.subs({xi_s: 0, zeta_s: 0})
    J_halfpi = J_red.subs({xi_s: sp.pi, zeta_s: 0})
    assert J_zero == sp.Matrix([[-2 * eps * (b + c), 0], [0, -2 * eps * (a + b)]])
    assert J_halfpi == sp.Matrix([[2 * eps * (b + c), 0], [0, -2 * eps * (a - b)]])

    # 3. Bulk lattice cancellation (n=4, n=6) vs flat-boundary parallel alignment (Eq. 37)
    sq_bulk = sp.simplify(sp.expand_complex(sum(sp.exp(2 * sp.I * k * sp.pi / 2) for k in range(4))))
    hex_bulk = sp.simplify(sp.expand_complex(sum(sp.exp(2 * sp.I * k * sp.pi / 3) for k in range(6))))
    sq_bdry = sp.simplify(sp.expand_complex(sum(sp.exp(2 * sp.I * th) for th in [0, sp.pi / 2, sp.pi])))
    hex_bdry = sp.simplify(sp.expand_complex(sum(sp.exp(2 * sp.I * th) for th in [0, sp.pi / 3, 2 * sp.pi / 3, sp.pi])))
    assert sq_bulk == 0 and hex_bulk == 0
    assert sq_bdry == 1 and hex_bdry == 1

    payload = {
        "problem_id": "reduced-based-phase-model-41598017176118",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "gle_standing_wave_biorthogonal_and_phase_integral",
                "inner_Z0_Y0": 1,
                "phase_reduction_residual": 0,
                "ok": True,
            },
            {
                "name": "two_cell_xi_zeta_reduction_stability_and_lyapunov",
                "eigenvalues_at_0": ["-2*eps*(b + c)", "-2*eps*(a + b)"],
                "eigenvalues_at_pi_over_2": ["2*eps*(b + c)", "-2*eps*(a - b)"],
                "lyapunov_gradient_residual": 0,
                "ok": True,
            },
            {
                "name": "bulk_square_hex_cancellation_vs_boundary_alignment",
                "square_bulk_sum": 0,
                "hex_bulk_sum": 0,
                "square_boundary_sum": 1,
                "hex_boundary_sum": 1,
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
