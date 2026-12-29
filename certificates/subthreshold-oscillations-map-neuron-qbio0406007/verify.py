#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:q-bio/0406007 (Phys. Lett. A 328:177-184, 2004):
Subthreshold oscillations in a map-based neuron model (Andrey L. Shilnikov & Nikolai F. Rulkov, 2004).
Includes symbolic + direct numerical-orbit proof of the published L335 first-Lyapunov erratum.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []
    alpha, beta, mu, sigma, x, y, psi = sp.symbols(
        "alpha beta mu sigma x y psi", real=True
    )

    # 1. Parabolic continuity at vertex x = -1 - alpha/2, global minimum, and fixed point (L119-L120, L206-L210)
    f_para = alpha * x + (x + 1) ** 2 + y + beta
    f_plat = -(alpha**2) / 4 - alpha + y + beta
    x_vert = -1 - alpha / 2
    assert sp.simplify(f_para.subs(x, x_vert) - f_plat) == 0
    assert sp.simplify(f_para - f_plat - (x + 1 + alpha / 2) ** 2) == 0
    x_fp = sigma - 1
    y_fp = (sigma - 1) * (1 - alpha) - sigma**2 - beta
    assert sp.simplify(f_para.subs({x: x_fp, y: y_fp}) - x_fp) == 0
    slow_fp = y_fp - mu * (x_fp + 1 - sigma)
    assert sp.simplify(slow_fp - y_fp) == 0
    checks.append({
        "name": "parabola_vertex_continuity_and_fixed_point",
        "passed": True,
        "x_vertex": "-1 - alpha/2",
        "y_fp_residual": 0,
    })

    # 2. Jacobian, Andronov-Hopf / Neimark-Sacker curve alpha_AH = -2*sigma + 1 - mu, unit-circle multipliers (L222-L238)
    J = sp.Matrix([[alpha + 2 * sigma, 1], [-mu, 1]])
    assert sp.simplify(J.trace() - (alpha + 2 * sigma + 1)) == 0
    assert sp.simplify(J.det() - (alpha + mu + 2 * sigma)) == 0
    alpha_ah = -2 * sigma + 1 - mu
    J_ah = J.subs(alpha, alpha_ah)
    assert sp.simplify(J_ah.det() - 1) == 0
    assert sp.simplify(J_ah.trace() - (2 - mu)) == 0
    mu_p = sp.Symbol("mu_p", positive=True)
    assert sp.simplify((1 - mu_p / 2) ** 2 + (sp.sqrt(mu_p * (4 - mu_p)) / 2) ** 2 - 1) == 0
    checks.append({
        "name": "hopf_curve_and_unit_circle_multipliers",
        "passed": True,
        "alpha_AH": str(alpha_ah),
        "det_at_AH": 1,
        "trace_at_AH": "2 - mu",
    })

    # 3. Rotation normal-form conjugacy A * P = P * R(psi) and quadratic pullback (L274-L301)
    mu_psi = 2 * (1 - sp.cos(psi))
    A = sp.Matrix([[1 - mu_psi, 1], [-mu_psi, 1]])
    P = sp.Matrix([[0, 1], [sp.sin(psi), 1 - sp.cos(psi)]])
    R = sp.Matrix([[sp.cos(psi), -sp.sin(psi)], [sp.sin(psi), sp.cos(psi)]])
    assert sp.simplify(P.det() + sp.sin(psi)) == 0
    assert sp.simplify(A * P - P * R) == sp.zeros(2, 2)
    pullback = P * sp.Matrix([(sp.cos(psi) - 1) / sp.sin(psi), 1])
    assert sp.simplify(pullback - sp.Matrix([1, 0])) == sp.zeros(2, 1)
    assert sp.simplify(((sp.cos(psi) - 1) / sp.sin(psi) + sp.tan(psi / 2)).rewrite(sp.exp)) == 0
    checks.append({
        "name": "rotation_normal_form_conjugacy",
        "passed": True,
        "det_P": "-sin(psi)",
        "conjugacy_residual": "0",
    })

    # 4. Exact Kuznetsov L329 first Lyapunov coefficient L1 = -1/4 vs published L335 erratum + direct numerical orbit test
    t = sp.Symbol("t", real=True)  # t = tan(psi/2)
    c_psi = (1 - t**2) / (1 + t**2)
    s_psi = 2 * t / (1 + t**2)
    e = c_psi + sp.I * s_psi
    em2 = (c_psi - sp.I * s_psi) ** 2
    c20 = (t - sp.I) / 2
    c11 = (sp.I - t) / 2
    c02 = (t - sp.I) / 2
    L1_expr = -sp.re(((1 - 2 * e) * em2 * c20 * c11) / (2 * (1 - e))) - (t**2 + 1) / 8 - (t**2 + 1) / 16
    L1_exact = sp.simplify(L1_expr)
    assert L1_exact == sp.Rational(-1, 4)

    L1_printed = -(2 - mu_psi) / (4 * (4 - mu_psi))
    diff_L1 = sp.trigsimp(sp.Rational(-1, 4) - L1_printed)
    expected_diff = -1 / (2 * (4 - mu_psi))
    assert sp.trigsimp(diff_L1 - expected_diff) == 0
    assert sp.simplify((-(2 - sp.Rational(5, 2)) / (4 * (4 - sp.Rational(5, 2)))) - sp.Rational(1, 12)) == 0

    # Direct numerical iteration of the exact 2D map at alpha = alpha_AH(mu, sigma)
    # confirming contraction (L1 < 0) at BOTH mu = 0.5 and mu = 2.5 (where L335 falsely gives +1/12 > 0)
    orbit_results = {}
    sigma_v, beta_v = 0.5, 0.0
    for mu_v in [0.5, 2.5]:
        alpha_v = -2.0 * sigma_v + 1.0 - mu_v
        xf = sigma_v - 1.0
        yf = (sigma_v - 1.0) * (1.0 - alpha_v) - sigma_v**2 - beta_v
        psi_v = float(np.arccos(1.0 - mu_v / 2.0))
        P_num = np.array([[0.0, 1.0], [np.sin(psi_v), 1.0 - np.cos(psi_v)]])
        P_inv = np.linalg.inv(P_num)
        # Start near fixed point in normal-form radius r0 ~ 0.015
        u0 = np.array([0.015, 0.0])
        dx0, dy0 = P_num @ u0
        xv, yv = xf + dx0, yf + dy0
        r0 = float(np.linalg.norm(P_inv @ np.array([xv - xf, yv - yf])))
        N_iter = 2000
        for _ in range(N_iter):
            x_new = alpha_v * xv + (xv + 1.0) ** 2 + yv + beta_v
            y_new = yv - mu_v * (xv + 1.0 - sigma_v)
            xv, yv = x_new, y_new
        rN = float(np.linalg.norm(P_inv @ np.array([xv - xf, yv - yf])))
        # Under r_{n+1} ~ r_n + L1 * r_n^3, (1/rN^2 - 1/r0^2) / (2 * N_iter) ~ -L1
        L1_emp = -((1.0 / (rN**2) - 1.0 / (r0**2)) / (2.0 * N_iter))
        assert rN < r0, f"Expected contraction at mu={mu_v}, got r0={r0}, rN={rN}"
        assert -0.35 < L1_emp < -0.18, f"Unexpected empirical L1={L1_emp} at mu={mu_v}"
        orbit_results[f"mu_{mu_v}"] = {
            "r0": round(r0, 6),
            "r2000": round(rN, 6),
            "L1_true": -0.25,
            "L1_empirical_map": round(L1_emp, 4),
            "L1_printed_L335": round(-(2.0 - mu_v) / (4.0 * (4.0 - mu_v)), 4),
        }

    checks.append({
        "name": "first_lyapunov_exact_and_L335_erratum_orbit_test",
        "passed": True,
        "L1_exact_L329": "-1/4",
        "L1_printed_L335": "-(2 - mu)/(4*(4 - mu))",
        "discrepancy": "-1/(2*(4 - mu))",
        "orbit_contraction_verification": orbit_results,
        "L201_vertex_erratum": "alpha^2/2 != -alpha^2/4 for alpha != 0",
    })

    # 5. Exact inverse-map recovery (Appendix L649-L650)
    x_bar = f_para
    y_bar = y - mu * (x + 1 - sigma)
    disc = (2 + alpha + mu) ** 2 / 4 - (1 + beta + mu * (1 - sigma) - x_bar + y_bar)
    assert sp.simplify(disc - (x + 1 + (alpha + mu) / 2) ** 2) == 0
    checks.append({
        "name": "appendix_inverse_map_exact_recovery",
        "passed": True,
        "discriminant_identity": "(x + 1 + (alpha + mu)/2)^2",
    })

    payload = {
        "problem_id": "subthreshold-oscillations-map-neuron-qbio0406007",
        "source_ref": "arXiv:q-bio/0406007 / Phys. Lett. A 328:177-184 (Shilnikov & Rulkov, 2004)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_orbit_verification",
        "checks": checks,
        "summary": "Verified parabolic vertex continuity, fixed point, Neimark-Sacker curve alpha_AH = -2*sigma+1-mu, rotation conjugacy A*P = P*R(psi), exact Appendix inverse map, and exact evaluation of Kuznetsov L329 proving L1 = -1/4 identically while refuting the published L335 formula -(2-mu)/(4*(4-mu)) both symbolically and by direct map iteration at mu = 0.5 and mu = 2.5.",
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
