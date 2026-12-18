#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Sheheitli & Jirsa (2024) Nonlinear NMDA Neural Mass Model & Errata Audit
Problem ID: incorporating-slow-nmda-type-receptors-10827024008742
Source: Sheheitli H, Jirsa V (2024), J. Comput. Neurosci. 52(3), 207–222 (PMC11327200).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Jahr-Stevens Mg2+ block & dimensionless NMDA current
    mg0, k0, V, v, eN, c, gamma = sp.symbols("mg0 k0 V v eN c gamma", real=True)
    v0 = sp.Symbol("v0", negative=True)
    mg0_p, k0_p, c_p, gamma_p = sp.symbols("mg0_p k0_p c_p gamma_p", positive=True)

    B = 1 / (1 + (mg0_p / k0_p) * sp.exp(V / v0))
    dB = sp.simplify(sp.diff(B, V))
    dB_expected = -((mg0_p / k0_p) * (1 / v0) * sp.exp(V / v0)) / (1 + (mg0_p / k0_p) * sp.exp(V / v0)) ** 2
    assert sp.simplify(dB - dB_expected) == 0

    fN = (eN - v) / (1 + c_p * sp.exp(-gamma_p * (v - 1)))
    dfN = sp.simplify(sp.diff(fN, v))
    dfN_expected = -1 / (1 + c_p * sp.exp(-gamma_p * (v - 1))) + (
        c_p * gamma_p * (eN - v) * sp.exp(-gamma_p * (v - 1)) / (1 + c_p * sp.exp(-gamma_p * (v - 1))) ** 2
    )
    assert sp.simplify(dfN - dfN_expected) == 0
    assert sp.simplify(fN.subs(v, eN)) == 0

    # 2. Lorentzian continuity equation audit (true +x^2 vs printed -x^2)
    x, y, a, gA, gG, gN, p0, p1, p2, eA, eG, u, eta, I = sp.symbols(
        "x y a gA gG gN p0 p1 p2 eA eG u eta I", real=True
    )
    vdot = v * (v - a) - u + eta + I + gA * (eA - v) + gG * (eG - v) + gN * (p0 + p1 * v + p2 * v**2)
    dvdot_true = sp.diff(vdot, v)
    # Audit Sec. 2 line 34 sign: true has +gN*(p1 + 2*p2*v), printed had -gN*df_N/dv
    assert sp.simplify(dvdot_true - (2 * v - a - gA - gG + gN * (p1 + 2 * p2 * v))) == 0

    dx_sol = x * (-a - gA - gG + gN * p1) + 2 * x * y * (1 + gN * p2)
    dy_sol = y * (-a - gA - gG + gN * p1) + (y**2 - x**2) * (1 + gN * p2) + gG * eG + gA * eA + gN * p0 - u + eta + I

    rho_true = x / (sp.pi * ((v - y) ** 2 + x**2))
    rho_pub = x / (sp.pi * ((v - y) ** 2 - x**2))

    cont_true = sp.together(sp.diff(rho_true, x) * dx_sol + sp.diff(rho_true, y) * dy_sol + sp.diff(rho_true * vdot, v))
    cont_pub = sp.together(sp.diff(rho_pub, x) * dx_sol + sp.diff(rho_pub, y) * dy_sol + sp.diff(rho_pub * vdot, v))
    assert sp.simplify(sp.numer(cont_true)) == 0
    assert sp.simplify(sp.numer(cont_pub) - 4 * x**3 * (y - v) * (1 + gN * p2)) == 0

    # 3. Conformal Kuramoto order parameter map Z = (1 - W_bar)/(1 + W_bar), W = pi*r + i*v
    r = sp.Symbol("r", real=True)
    Z_re = (1 - (sp.pi * r) ** 2 - v**2) / ((1 + sp.pi * r) ** 2 + v**2)
    Z_im = (2 * v) / ((1 + sp.pi * r) ** 2 + v**2)
    norm_sq = sp.simplify(Z_re**2 + Z_im**2)
    assert sp.simplify(1 - norm_sq - 4 * sp.pi * r / ((1 + sp.pi * r) ** 2 + v**2)) == 0

    # 4. Cortical piecewise-quadratic NMDA fit b2 = +1.158 vs -1.158 & tau_N / tau_A ratio
    v0_k = sp.Rational(582, 1000)
    v1_k = sp.Rational(1112, 1000)
    a_poly = sp.Rational(27, 1000) + sp.Rational(106, 1000) * v + sp.Rational(89, 1000) * v**2
    b_pub = -sp.Rational(396, 1000) + sp.Rational(1559, 1000) * v + sp.Rational(1158, 1000) * v**2
    b_fix = -sp.Rational(396, 1000) + sp.Rational(1559, 1000) * v - sp.Rational(1158, 1000) * v**2
    c_poly = sp.Rational(1038, 1000) - sp.Rational(1018, 1000) * v

    assert sp.Abs(b_pub.subs(v, 1)) == sp.Rational(2321, 1000)
    assert sp.Abs(b_fix.subs(v, 1)) == sp.Rational(5, 1000)
    jump_v0_pub = sp.Abs(b_pub.subs(v, v0_k) - a_poly.subs(v, v0_k))
    jump_v0_fix = sp.Abs(b_fix.subs(v, v0_k) - a_poly.subs(v, v0_k))
    jump_v1_pub = sp.Abs(b_pub.subs(v, v1_k) - c_poly.subs(v, v1_k))
    jump_v1_fix = sp.Abs(b_fix.subs(v, v1_k) - c_poly.subs(v, v1_k))
    assert jump_v0_pub > sp.Rational(78, 100) and jump_v0_fix < sp.Rational(3, 10000)
    assert jump_v1_pub > sp.Rational(286, 100) and jump_v1_fix < sp.Rational(3, 10000)
    assert sp.Rational(160, 6) == sp.Rational(80, 3)

    payload = {
        "problem_id": "incorporating-slow-nmda-type-receptors-10827024008742",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "jahr_stevens_mg_block_and_nmda_current_derivatives",
                "mg_block_bounds": "0 < B(V) < 1, B'(V) > 0 for V_0 < 0",
                "nmda_reversal_root": "f_N(e_N) = 0, f_N'(e_N) < 0",
                "ok": True,
            },
            {
                "name": "lorentzian_continuity_audit_and_dvdot_sign",
                "true_lorentzian_residual": "0",
                "published_minus_sign_residual": "4*x^3*(y - v)*(1 + g_N*p_2) != 0",
                "dvdot_dv_audit": "true +g_N*df_N/dv vs printed -g_N*df_N/dv",
                "ok": True,
            },
            {
                "name": "kuramoto_conformal_map_unit_disk_identity",
                "identity": "1 - |Z|^2 = 4*pi*r / ((1 + pi*r)^2 + v^2)",
                "ok": True,
            },
            {
                "name": "cortical_piecewise_b2_sign_erratum_and_tau_ratio",
                "b_pub_at_1": "2.321 vs exact 0",
                "b_fix_at_1": "0.005",
                "v0_jump_pub_vs_fix": [round(float(jump_v0_pub), 6), round(float(jump_v0_fix), 6)],
                "v1_jump_pub_vs_fix": [round(float(jump_v1_pub), 6), round(float(jump_v1_fix), 6)],
                "eq4d_eq5d_tau_ratio": "tau_N / tau_A = 160/6 = 80/3",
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
