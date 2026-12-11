#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Whole-Brain Supercritical Hopf Model, Linear Approximation & Errata Audit
Problem ID: hopf-whole-brain-its-linear-41598024531050
Source: Ponce-Alvarez A, Deco G (2024), Scientific Reports 14:2615
        (PMC10831083, Eqs. 1-8, 12, 16-17, 21-22).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact Hopf normal form radial & angular identities (Eqs. 1-5)
    x, y, a, w, sig = sp.symbols("x y a w sig", real=True)
    dx = (a - x**2 - y**2) * x - w * y
    dy = (a - x**2 - y**2) * y + w * x
    dr2 = sp.simplify(2 * x * dx + 2 * y * dy)
    r2 = x**2 + y**2
    assert sp.simplify(dr2 - 2 * r2 * (a - r2)) == 0
    assert sp.simplify(x * dy - y * dx - w * r2) == 0

    # 2. Exact Jacobian at origin z = 0 (correcting Eq. 12 sign swap A_xy = -diag(w), A_yx = +diag(w))
    J = sp.Matrix([dx, dy]).jacobian([x, y]).subs({x: 0, y: 0})
    assert J == sp.Matrix([[a, -w], [w, a]])
    # Note: Ponce-Alvarez & Deco Eq. (12) printed A_xy = -A_yx = +diag(w) (opposite off-diagonal sign)
    assert J[0, 1] == -w and J[1, 0] == w

    # 3. Single-node exact Lyapunov covariance & Lorentzian PSD (Eqs. 16, 21-22)
    a_neg = sp.Symbol("a_neg", negative=True)
    sig_p = sp.Symbol("sig_p", positive=True)
    nu = sp.Symbol("nu", real=True)
    A1 = sp.Matrix([[a_neg, -w], [w, a_neg]])
    Qn = sig_p**2 * sp.eye(2)
    Cv = (-sig_p**2 / (2 * a_neg)) * sp.eye(2)
    assert sp.simplify(A1 * Cv + Cv * A1.T + Qn) == sp.zeros(2)

    # Frequency-domain cross-spectrum psi(nu) = (A + i*2*pi*nu*I)^{-1} Qn (A^T - i*2*pi*nu*I)^{-1}
    om_nu = 2 * sp.pi * nu
    M_inv = (A1 + sp.I * om_nu * sp.eye(2)).inv()
    psi = sp.simplify(M_inv * Qn * (A1.T - sp.I * om_nu * sp.eye(2)).inv())
    phi_x = sp.simplify(psi[0, 0])
    lorentz = sig_p**2 * (1 / (a_neg**2 + (om_nu - w) ** 2) + 1 / (a_neg**2 + (om_nu + w) ** 2)) / 2
    assert sp.simplify(phi_x - lorentz) == 0

    # 4. Published Erratum verification in Eq. (17): M_{ij} = -Q~_{ij}/(lam_i + conj(lam_j)), NOT (lam_i + conj(lam_i))
    lam1, lam2 = -sp.Integer(1), -sp.Integer(3)
    D = sp.diag(lam1, lam2)
    Qtilde = sp.Matrix([[1, 1], [1, 1]])
    M_corr = sp.Matrix([[ -Qtilde[i, j] / (D[i, i] + D[j, j]) for j in range(2)] for i in range(2)])
    M_printed = sp.Matrix([[ -Qtilde[i, j] / (D[i, i] + D[i, i]) for j in range(2)] for i in range(2)])
    assert sp.simplify(D * M_corr + M_corr * D.T + Qtilde) == sp.zeros(2)
    res_printed = sp.simplify(D * M_printed + M_printed * D.T + Qtilde)
    assert res_printed != sp.zeros(2)  # Printed Eq. (17) fails off-diagonal Lyapunov residual!

    # 5. Graph Laplacian coupling dissipation for symmetric N=2 connectome (Eq. 6)
    g, c12, x1, y1, x2, y2 = sp.symbols("g c12 x1 y1 x2 y2", real=True)
    coup_power = g * c12 * ((x2 - x1) * x1 + (y2 - y1) * y1 + (x1 - x2) * x2 + (y1 - y2) * y2)
    assert sp.simplify(coup_power + g * c12 * ((x1 - x2) ** 2 + (y1 - y2) ** 2)) == 0

    payload = {
        "problem_id": "hopf-whole-brain-its-linear-41598024531050",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "hopf_polar_radial_phase_identities_eqs1_5", "dr2_dt": "2*r^2*(a-r^2)", "phase_torque": "w*r^2", "ok": True},
            {"name": "origin_jacobian_sign_correction_eq12", "A_xy": "-diag(w)", "A_yx": "+diag(w)", "ok": True},
            {"name": "subcritical_lyapunov_variance_and_lorentzian_psd", "Cv_diag": "-sig^2/(2*a)", "psd_residual": 0, "ok": True},
            {"name": "lyapunov_eq17_erratum_counterexample", "corrected_denom": "lam_i+conj(lam_j)", "printed_residual_01": str(res_printed[0, 1]), "ok": True},
            {"name": "graph_laplacian_coupling_dissipation_eq6", "residual": 0, "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
