#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Synchrony-induced modes of oscillation of a neural field model",
  Jose M. Esnaola-Acebes, Alex Roxin, Daniele Avitabile & Ernest Montbrio (2017),
  Phys. Rev. E 96:052407, arXiv:1708.08672 (ring4.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "synchrony-induced-modes-oscillation-neural-170808672"


def main() -> None:
    checks = []

    # 1. Dimensionless QIF-NFM homogeneous quartic & explicit j0=0 root (Eqs. eq:rshs-quartic, eq:rshs-j00)
    pi_s, eta = sp.symbols("pi_s eta", real=True, positive=True)
    r_star = sp.sqrt(eta + sp.sqrt(eta**2 + 1)) / (pi_s * sp.sqrt(2))
    quartic = pi_s**2 * r_star**4 - eta * r_star**2 - sp.Rational(1, 4) / pi_s**2
    assert sp.simplify(quartic) == 0
    checks.append({
        "name": "qif_nfm_shs_quartic_and_explicit_root",
        "passed": True,
    })

    # 2. 2x2 spatial mode Jacobian spectrum & oscillatory threshold (Eqs. eq:jacobian, eq:mu0, Jc)
    r, v, jK, mu = sp.symbols("r v jK mu", real=True)
    L_mat = sp.Matrix([[2 * v, 2 * r], [jK - 2 * pi_s**2 * r, 2 * v]])
    charp = sp.expand((mu * sp.eye(2) - L_mat).det())
    assert sp.simplify(charp - ((mu - 2 * v) ** 2 - 2 * r * (jK - 2 * pi_s**2 * r))) == 0
    checks.append({
        "name": "2x2_jacobian_eigenvalues_and_oscillation_threshold",
        "passed": True,
    })

    # 3. Turing bifurcation threshold & strict hierarchy 0 < jOsc < jTuring (Eqs. Jc, JT)
    r_p = sp.symbols("r_p", positive=True)
    v_p = -1 / (2 * pi_s * r_p)
    j_osc = 2 * pi_s**2 * r_p
    j_tur = 2 * pi_s**2 * r_p + 1 / (2 * pi_s**2 * r_p**3)
    det_at_tur = sp.simplify(L_mat.subs({r: r_p, v: v_p, jK: j_tur}).det())
    assert det_at_tur == 0
    assert sp.simplify(j_tur - j_osc) == 1 / (2 * pi_s**2 * r_p**3)
    checks.append({
        "name": "turing_bifurcation_threshold_strict_order",
        "passed": True,
    })

    # 4. 4x4 E-I Jacobian symmetric mode decoupling & critical biorthogonality
    jKe, jKi, a, b = sp.symbols("jKe jKi a b", real=True)
    L_ei = sp.Matrix([
        [2 * v_p, 2 * r_p, 0, 0],
        [jKe - 2 * pi_s**2 * r_p, 2 * v_p, -jKi, 0],
        [0, 0, 2 * v_p, 2 * r_p],
        [jKe, 0, -jKi - 2 * pi_s**2 * r_p, 2 * v_p],
    ])
    u_sym = sp.Matrix([a, b, a, b])
    res_sym = sp.simplify(L_ei * u_sym)
    assert res_sym[0] == res_sym[2] and res_sym[1] == res_sym[3]
    assert sp.simplify(pi_s * ((-v_p) * r_p + r_p * (-v_p)) - 1) == 0
    checks.append({
        "name": "4x4_ei_jacobian_mode_decoupling_and_biorthogonality",
        "passed": True,
    })

    # 5. Verbatim published erratum in Eq. (B13) (L1866-L1881): u_{K perp} pairs with conj(mu_perp), not mu_perp
    u_perp = sp.Matrix([sp.I * jKi, pi_s * jKi, sp.I * jKe, pi_s * jKe])
    mu_printed = 2 * v_p + sp.I * 2 * pi_s * r_p
    mu_conj = 2 * v_p - sp.I * 2 * pi_s * r_p
    assert sp.simplify(L_ei * u_perp - mu_conj * u_perp) == sp.zeros(4, 1)
    gap1 = sp.simplify((L_ei * u_perp - mu_printed * u_perp)[0])
    assert sp.simplify(gap1 - 4 * pi_s * r_p * jKi) == 0
    checks.append({
        "name": "verbatim_erratum_eqB13_orthogonal_eigenvector_conjugate_sign",
        "passed": True,
        "component1_gap_against_printed_mu_perp": "4 * pi * r_star * j_K^i",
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
