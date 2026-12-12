#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Skin Barrier Homeostasis in Atopic Dermatitis (KLK5-LEKTI-PAR2)
Problem ID: skin-barrier-homeostasis-atopic-nalpone0019895
Source: Tanaka RJ, Ono M, Harrington HA (2011), Skin Barrier Homeostasis in Atopic Dermatitis:
        Feedback Regulation of Kallikrein Activity, PLoS ONE 6(5):e19895 (PMC3102059, PMID:21647431).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    C, L, Ks, K, P, Ps = sp.symbols("C L Ks K P Ps", nonnegative=True)
    ka, kd, k, kP = sp.symbols("ka kd k kP", positive=True)
    dL, dK, dLK, dKs, dP, dPs = sp.symbols("dL dK dLK dKs dP dPs", positive=True)
    tL, CK, CP, mP, mL, fKS, fLS, fK, fL, S, lam = sp.symbols(
        "tL CK CP mP mL fKS fLS fK fL S lam", positive=True
    )

    # 1. Refute published Eq. 6 minus-sign erratum (p. 11)
    printed_dPs = -kP * Ks * P / (Ks + CP) - dPs * Ps
    # At any positive Ps > 0 with Ks, P >= 0, printed_dPs < 0 strictly -> no positive steady state
    assert float(printed_dPs.subs({kP: 10, CP: 50, dPs: sp.Rational(1, 2), Ks: 1, P: 20, Ps: 0})) < 0
    assert float(printed_dPs.subs({kP: 10, CP: 50, dPs: sp.Rational(1, 2), Ks: 1, P: 20, Ps: 1})) < 0

    # 2. Corrected 6-ODE system (Model 1), stoichiometric balances & non-inflammatory equilibrium E0
    FK = fKS * S + fK * Ps
    FL = mL + fLS * S + fL * Ps
    F = sp.Matrix([
        ka * Ks * L - kd * C - dLK * C,
        -ka * Ks * L + kd * C - dL * L + tL * FL,
        -ka * Ks * L + kd * C + k * Ks * K / (Ks + CK) - dKs * Ks,
        -k * Ks * K / (Ks + CK) - dK * K + FK,
        -kP * Ks * P / (Ks + CP) - dP * P + mP,
        kP * Ks * P / (Ks + CP) - dPs * Ps,
    ])
    assert sp.simplify(F[4] + F[5] - (mP - dP * P - dPs * Ps)) == 0
    assert sp.simplify(F[0] + F[1] - (tL * FL - dLK * C - dL * L)) == 0
    assert sp.simplify(F[0] + F[2] + F[3] - (FK - dLK * C - dKs * Ks - dK * K)) == 0

    L0 = tL * (mL + fLS * S) / dL
    K0 = fKS * S / dK
    P0 = mP / dP
    E0 = {C: 0, L: L0, Ks: 0, K: K0, P: P0, Ps: 0}
    assert sp.simplify(F.subs(E0)) == sp.zeros(6, 1)

    # 3. Exact 6x6 Jacobian at E0 & characteristic polynomial factorization
    J = F.jacobian([C, L, Ks, K, P, Ps]).subs(E0)
    charpoly = sp.expand((lam * sp.eye(6) - J).det())
    a1 = kd + dLK + ka * L0 + dKs - k * K0 / CK
    a0 = dLK * ka * L0 + (kd + dLK) * (dKs - k * K0 / CK)
    expected_char = sp.expand((lam + dL) * (lam + dK) * (lam + dP) * (lam + dPs) * (lam ** 2 + a1 * lam + a0))
    assert sp.simplify(charpoly - expected_char) == 0

    # 4. Exact closed-form inflammation threshold S+ & Table 1 HC / AD-LEKTI / AD-pH verification
    S_plus = sp.simplify(sp.solve(a0, S)[0])
    S_plus_formula = (dK * CK * ((kd + dLK) * dKs + dLK * ka * tL * mL / dL)) / (
        k * fKS * (kd + dLK) - dK * CK * dLK * ka * tL * fLS / dL
    )
    assert sp.simplify(S_plus - S_plus_formula) == 0

    hc = {
        ka: 1, kd: 1, k: 10, dL: sp.Rational(1, 2), dK: 1, dLK: 1, dKs: 1,
        tL: 1, CK: 50, mL: 1, fKS: sp.Rational(1, 2), fLS: sp.Rational(1, 20),
    }
    ad_lekti = {**hc, tL: sp.Rational(1, 2)}
    ad_ph = {**hc, ka: 3, kd: sp.Rational(1, 400), k: 50}
    s_hc = S_plus_formula.subs(hc)
    s_lekti = S_plus_formula.subs(ad_lekti)
    s_ph = S_plus_formula.subs(ad_ph)
    assert s_hc == 40
    assert s_lekti == 20
    assert s_ph == sp.Rational(5602, 161)
    assert s_lekti < s_ph < s_hc

    payload = {
        "problem_id": "skin-barrier-homeostasis-atopic-nalpone0019895",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "printed_eq6_minus_sign_erratum_refuted",
                "printed_dPAR2star_at_zero": str(printed_dPs.subs({kP: 10, CP: 50, dPs: sp.Rational(1, 2), Ks: 1, P: 20, Ps: 0})),
                "positive_inflammatory_eq_possible_under_printed_sign": False,
                "ok": True,
            },
            {
                "name": "corrected_6d_jacobian_factorization_at_E0",
                "decoupled_eigenvalues": ["-dL", "-dK", "-dP", "-dPs"],
                "charpoly_factorization_residual": 0,
                "ok": True,
            },
            {
                "name": "closed_form_inflammation_threshold_S_plus",
                "S_plus_HC": int(s_hc),
                "S_plus_AD_LEKTI": int(s_lekti),
                "S_plus_AD_pH_exact": str(s_ph),
                "S_plus_AD_pH_numeric": round(float(s_ph), 6),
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
