#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: HIV/AIDS Drug Resistance, Vertical Transmission & Optimal Control Audit
Problem ID: hiv-aids-compartmental-drug-resistance-41598025269439
Source: Peter OJ, Teklu SW, Balogun GB, Bolarin G, Asfaw MD (2025),
        Scientific Reports 15, DOI 10.1038/s41598-025-26943-9, PMC12717074.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    B, q, mu, al, sig, th, xi, om, eta, delt, rho, kappa = sp.symbols(
        "B q mu al sig th xi om eta delt rho kappa", positive=True
    )
    k1, k2p, k3, k4, k5 = sp.symbols("k1 k2p k3 k4 k5", positive=True)
    t1, t2, t3, t4 = sp.symbols("t1 t2 t3 t4", positive=True)

    # 1. Exact 5x5 NGM determinant factorization & Theorem 4 refutation
    V = sp.Matrix([
        [k1, 0, 0, 0, 0],
        [-al, k2p, 0, 0, 0],
        [0, -th, k3, 0, 0],
        [0, 0, -om, k4, 0],
        [-sig, -xi, 0, -eta, k5],
    ])
    F_pub = sp.Matrix([
        [B, B * t1, B * t2, B * t3, B * t4],
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
    ])
    F_true = sp.Matrix([
        [B, B * t1, B * t2, B * t3, B * t4],
        [q * mu, q * mu, q * mu, q * mu, q * mu],
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
    ])
    Vinv = V.inv()
    K_true = F_true * Vinv
    R_hh, R_hv = sp.simplify(K_true[0, 0]), sp.simplify(K_true[0, 1])
    R_vh, R_vv = sp.simplify(K_true[1, 0]), sp.simplify(K_true[1, 1])
    R0_pub = (B / k1) * (
        1 + al * t1 / k2p + al * th * t2 / (k2p * k3) + al * th * om * t3 / (k2p * k3 * k4)
    ) + (B * t4 / k5) * (sig / k1 + al * xi / (k1 * k2p) + al * th * om * eta / (k1 * k2p * k3 * k4))
    assert sp.simplify(R_hh - R0_pub) == 0
    det_I_M2 = (1 - R_hh) * (1 - R_vv) - R_hv * R_vh
    assert sp.simplify((V - F_true).det() - V.det() * det_I_M2) == 0

    # Explicit positive rational counterexample to Theorem 4
    ce = {
        B: sp.Rational(1, 6), q: sp.Rational(1, 2), mu: sp.Rational(1, 10),
        al: sp.Rational(1, 10), sig: sp.Rational(1, 10), th: sp.Rational(1, 10),
        xi: sp.Rational(1, 10), om: sp.Rational(1, 10), eta: sp.Rational(1, 10),
        delt: sp.Rational(1, 100), t1: sp.Rational(1, 2), t2: sp.Rational(1, 3),
        t3: sp.Rational(1, 4), t4: sp.Rational(1, 5),
    }
    ce.update({
        k1: ce[al] + ce[sig] + ce[mu],
        k2p: ce[th] + ce[xi] + ce[mu],
        k3: ce[om] + ce[mu],
        k4: ce[eta] + ce[mu],
        k5: ce[delt] + ce[mu],
    })
    r0_ce = R_hh.subs(ce)
    rvv_ce = R_vv.subs(ce)
    det_ce = sp.simplify(det_I_M2.subs(ce))
    assert r0_ce == sp.Rational(11885, 14256) and r0_ce < 1
    assert rvv_ce == sp.Rational(127, 264) and rvv_ce < 1
    assert det_ce == sp.Rational(-4789, 28512) and det_ce < 0
    M2_ce = sp.Matrix([[R_hh, R_hv], [R_vh, R_vv]]).subs(ce)
    true_r0_ce = max(float(sp.re(e)) for e in M2_ce.eigenvals().keys())
    assert true_r0_ce > 1.0

    # 2. Refutation of Eq. (41) Lyapunov weights, Eq. (45) sign fix, and exact dual restoration
    c_pub = sp.Matrix([
        1, al / k2p, al * th / (k2p * k3), al * th * om / (k2p * k3 * k4),
        (sig + al * xi / k2p + al * th * om * eta / (k2p * k3 * k4)) / k5,
    ])
    lyap_pub_Ia = sp.simplify((c_pub.T * (F_pub - V))[0])
    # At B=0, k1=12, k2p=1, k3=k4=k5=2, al=10, th=om=sig=xi=eta=1:
    val_pub = lyap_pub_Ia.subs({B: 0, k1: 12, k2p: 1, k3: 2, k4: 2, k5: 2, al: 10, th: 1, om: 1, sig: 1, xi: 1, eta: 1})
    assert val_pub > 0

    c_star = (sp.Matrix([[1, t1, t2, t3, t4]]) * Vinv).T
    assert sp.simplify(c_star.T * (F_pub - V) - (R0_pub - 1) * sp.Matrix([[1, t1, t2, t3, t4]])) == sp.zeros(1, 5)

    Ib = sp.symbols("Ib", positive=True)
    assert sp.simplify(th * Ib / (1 + rho * Ib) - th * Ib - (-th * rho * Ib**2 / (1 + rho * Ib))) == 0

    # 3. Pontryagin adjoint Eq. (17) audit (double-counted lam_S * phi)
    S, Ia, T, R, A = sp.symbols("S Ia T R A", positive=True)
    lamS, lamIa, lamIb, lamT, lamR, lamA = sp.symbols("lamS lamIa lamIb lamT lamR lamA", real=True)
    u1, u2, u3 = sp.symbols("u1 u2 u3", real=True)
    N = S + Ia + Ib + T + R + A
    Iinf = Ia + Ib + T + R + A
    phi = B * (Ia + t1 * Ib + t2 * T + t3 * R + t4 * A) / N
    H = (
        lamS * (kappa * (1 - q * Iinf / N) - phi * S - mu * S)
        + lamIa * (phi * S - (u1 + sig + mu) * Ia)
        + lamIb * (u1 * Ia + q * kappa * Iinf / N - u2 * Ib / (1 + rho * Ib) - (xi + mu) * Ib)
        + lamT * (u2 * Ib / (1 + rho * Ib) - (om * (1 - u3) + mu) * T)
        + lamR * (om * (1 - u3) * T - (eta + mu) * R)
        + lamA * (sig * Ia + xi * Ib + eta * R - (delt + mu) * A)
    )
    dlamS_exact = -sp.diff(H, S)
    dlamS_pub = lamS * (phi + mu) - (lamIa - lamS) * sp.diff(phi * S, S) - (lamIb - lamS) * kappa * q * sp.diff(Iinf / N, S)
    assert sp.simplify((dlamS_pub - dlamS_exact) - lamS * phi) == 0

    payload = {
        "problem_id": "hiv-aids-compartmental-drug-resistance-41598025269439",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "theorem4_refutation_rank2_ngm_vertical_transmission",
                "R0_pub_counterexample": str(r0_ce),
                "R_vv_counterexample": str(rvv_ce),
                "det_I2_minus_M2": str(det_ce),
                "true_R0_spectral_radius": round(true_r0_ce, 6),
                "ok": True,
            },
            {
                "name": "theorem7_lyapunov_audit_and_exact_dual_restoration",
                "published_eq41_dL_at_R0_0": str(val_pub),
                "eq45_saturation_sign": "negative (-theta*rho*Ib^2/(1+rho*Ib))",
                "dual_weights_identity": "c_star^T (F_pub - V) = (R0_pub - 1) [1, t1, t2, t3, t4]",
                "ok": True,
            },
            {
                "name": "pontryagin_adjoint_eq17_double_count_audit",
                "dlamS_pub_minus_exact": "+lambda_S * phi",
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
