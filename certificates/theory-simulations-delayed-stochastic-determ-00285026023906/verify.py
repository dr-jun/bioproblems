#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Delayed Stochastic & Deterministic Prion-Like Neurodegeneration,
Hopf Bifurcation & Appendix D Partial-Fraction Correction
Problem ID: theory-simulations-delayed-stochastic-determ-00285026023906
Source: Boregowda G, Sharif O, Gutierrez D III, Simmons A, Pujo-Menjouet L, Oraby T,
        Lindstrom MR (2026), Theory and simulations of delayed stochastic and deterministic models
        of prion diseases, Journal of Mathematical Biology 92(5):75 (PMC13106245, PMID:42026378).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. QSS nondimensionalization (Eqs. 1-5)
    A, Yc, gamma, alpha, beta, Y = sp.symbols("A Yc gamma alpha beta Y", positive=True)
    Xqss = A / ((1 + Y / Yc) * (gamma * Y + alpha))
    assert sp.simplify(A / (1 + Y / Yc) - gamma * Xqss * Y - alpha * Xqss) == 0
    Ybar = A / beta
    eta_s = Ybar / Yc
    zeta_s = alpha * beta / (gamma * A)
    U_s = Y / Ybar
    dimless_lhs = sp.simplify((gamma * Xqss * Y - beta * Y) / (beta * Ybar))
    dimless_rhs = sp.simplify(U_s / ((1 + eta_s * U_s) * (U_s + zeta_s)) - U_s)
    assert sp.simplify(dimless_lhs - dimless_rhs) == 0

    # 2. Positive equilibrium U+, Lemma 9 linearization (B, C) & C^2 - B^2 factorization
    eta, zeta, U, Ut = sp.symbols("eta zeta U Ut", positive=True)
    f_del = U / ((1 + eta * Ut) * (U + zeta)) - U
    disc = (1 + eta * zeta)**2 + 4 * eta * (1 - zeta)
    uP = (-(1 + eta * zeta) + sp.sqrt(disc)) / (2 * eta)
    uM = (-(1 + eta * zeta) - sp.sqrt(disc)) / (2 * eta)

    # Vieta identities
    assert sp.simplify(uP + uM + (1 + eta * zeta) / eta) == 0
    assert sp.simplify(uP * uM - (zeta - 1) / eta) == 0
    assert sp.simplify((1 + eta * uP) * (uP + zeta) - 1) == 0

    # Exact partial derivatives B and C at (uP, uP)
    B_expr = sp.diff(f_del, U).subs({U: uP, Ut: uP})
    C_expr = sp.diff(f_del, Ut).subs({U: uP, Ut: uP})
    assert sp.simplify(B_expr + uP * (1 + eta * uP)) == 0
    assert sp.simplify(C_expr + eta * uP * (zeta + uP)) == 0

    # Lemma 9 factorization
    u = sp.Symbol("u", positive=True)
    B_u = -u * (1 + eta * u)
    C_u = -eta * u * (zeta + u)
    assert sp.simplify((C_u**2 - B_u**2) - u**2 * (eta * zeta - 1) * (eta * (zeta + u) + (1 + eta * u))) == 0

    # Theorem 10 Hopf benchmark (Fig. 5a: eta = 10, zeta = 0.21; exact vs printed 0.4327 / 5.5064)
    subs_hopf = {eta: 10, zeta: sp.Rational(21, 100)}
    B_sym_h = sp.simplify(B_expr.subs(subs_hopf))
    C_sym_h = sp.simplify(C_expr.subs(subs_hopf))
    omega_sym_h = sp.sqrt(C_sym_h**2 - B_sym_h**2)
    tau_sym_h = sp.acos(-B_sym_h / C_sym_h) / omega_sym_h
    assert sp.simplify(B_sym_h + C_sym_h * sp.cos(omega_sym_h * tau_sym_h)) == 0
    assert sp.simplify(omega_sym_h + C_sym_h * sp.sin(omega_sym_h * tau_sym_h)) == 0
    omega_val = float(omega_sym_h.evalf())
    tau_val = float(tau_sym_h.evalf())
    assert abs(omega_val - 0.441052) < 1e-5
    assert abs(tau_val - 5.343242) < 1e-5

    # 3. Appendix D partial-fraction correction & published erratum verification
    C1_true = zeta / (1 - zeta)
    C2_true = -1 / (eta * uP * (uP - uM))
    C3_true = 1 / (eta * uM * (uP - uM))
    assert sp.simplify(C1_true + C2_true + C3_true + 1) == 0

    f_scalar = U / ((1 + eta * U) * (U + zeta)) - U
    pf_sum = C1_true / U + C2_true / (U - uP) + C3_true / (U - uM)
    assert sp.simplify(pf_sum - 1 / f_scalar) == 0

    # Verify paper's Appendix D C1, C2 errata (missing -eta factor -> inverted signs!)
    C1_paper = zeta / (uP * uM)
    C2_paper = (1 + eta * uP) * (uP + zeta) / (uP * (uP - uM))
    assert sp.simplify(C1_paper + eta * C1_true) == 0
    assert sp.simplify(C2_paper + eta * C2_true) == 0

    # Witness at eta = 10, zeta = 1/5
    c1_t_w = sp.simplify(C1_true.subs({eta: 10, zeta: sp.Rational(1, 5)}))
    c1_p_w = sp.simplify(C1_paper.subs({eta: 10, zeta: sp.Rational(1, 5)}))
    assert c1_t_w == sp.Rational(1, 4) and c1_p_w == -sp.Rational(5, 2)

    # Section 4.4 synthetic connectome matrix row-sum audit
    omega_mat = sp.Matrix([
        [sp.Rational(4, 10), sp.Rational(2, 10), sp.Rational(2, 10)],
        [sp.Rational(1, 10), sp.Rational(3, 10), sp.Rational(5, 10)],
        [sp.Rational(3, 10), sp.Rational(1, 10), sp.Rational(7, 10)],
    ])
    row_offdiag = [
        omega_mat[0, 1] + omega_mat[0, 2],
        omega_mat[1, 0] + omega_mat[1, 2],
        omega_mat[2, 0] + omega_mat[2, 1],
    ]
    assert row_offdiag[0] == omega_mat[0, 0]
    assert row_offdiag[1] != omega_mat[1, 1]  # 0.6 != 0.3
    assert row_offdiag[2] != omega_mat[2, 2]  # 0.4 != 0.7

    payload = {
        "problem_id": "theory-simulations-delayed-stochastic-determ-00285026023906",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "qss_reduction_and_endemic_equilibrium",
                "qss_residual": 0,
                "ok": True,
            },
            {
                "name": "lemma9_and_theorem10_hopf_bifurcation",
                "fig5a_omega": round(omega_val, 6),
                "fig5a_tau_star": round(tau_val, 6),
                "ok": True,
            },
            {
                "name": "appendix_d_partial_fraction_correction_and_sec44_audit",
                "true_c1_plus_c2_plus_c3": -1,
                "witness_true_C1_at_eta10_zeta0p2": str(c1_t_w),
                "witness_paper_C1_at_eta10_zeta0p2": str(c1_p_w),
                "sec44_row2_offdiag_sum": str(row_offdiag[1]),
                "sec44_row2_diag": str(omega_mat[1, 1]),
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
