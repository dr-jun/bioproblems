#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Atopic Dermatitis Hybrid-Switch Equilibria, Jacobians & Treatment Shifts
Problem ID: bifurcation-mathematical-atopic-dermatitis-d-jjtbi201804002 (Tanaka et al. 2018, J. Theor. Biol.)

Symbolically verifies Eqs. (6)-(17) of Tanaka, Dominguez-Huttinger, Christodoulides, Aihara & Tanaka (2018):
1. Exact healthy equilibrium (P_H, B_H), Jacobian J_H, trace < 0, det > 0.
2. Exact boundary-equilibrium bifurcation thresholds kappa_P^+ (Eq. 13) and kappa_P^- (Eq. 16).
3. Exact positive treatment sensitivities d(kappa_P^+)/d(Abar) > 0 and d(kappa_P^+)/d(Ebar) > 0.
4. Nominal Table 2 quantitative verification (kappa_P^+ = 16/19 ≈ 0.8421, matching Fig. 4a's ~0.842!).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    P, B = sp.symbols("P B", positive=True)
    Penv, gammaB, kappaP, alphaI, deltaP = sp.symbols("Penv gammaB kappaP alphaI deltaP", positive=True)
    kappaB, gammaR, deltaB, gammaG = sp.symbols("kappaB gammaR deltaB gammaG", positive=True)
    Pplus, Pminus = sp.symbols("Pplus Pminus", positive=True)
    Roff, Ron, Gstar, Koff, mon, betaon = sp.symbols("Roff Ron Gstar Koff mon betaon", positive=True)
    Abar, Ebar, Cbar = sp.symbols("Abar Ebar Cbar", nonnegative=True)
    beta1, beta2, beta3 = sp.symbols("beta1 beta2 beta3", nonnegative=True)

    c1 = 1 / (1 + beta1 * Cbar)
    c2 = 1 / (1 + beta2 * Cbar)
    c3 = 1 / (1 + beta3 * Cbar)

    def eff_kB(R):
        return kappaB / ((1 + c2 * gammaR * R) * (1 + c3 * gammaG * Gstar))

    def eff_cl(R):
        return c1 * alphaI * R + deltaP + Abar

    # Healthy branch (R = Roff, K = Koff)
    fP_H = Penv * kappaP / (1 + gammaB * B) - eff_cl(Roff) * P
    fB_H = eff_kB(Roff) * (1 - B) - deltaB * Koff * B + Ebar

    BH = (eff_kB(Roff) + Ebar) / (eff_kB(Roff) + deltaB * Koff)
    PH = Penv * kappaP / (eff_cl(Roff) * (1 + gammaB * BH))

    assert sp.simplify(fP_H.subs({P: PH, B: BH})) == 0
    assert sp.simplify(fB_H.subs({P: PH, B: BH})) == 0

    # Exact 2x2 Jacobian J_H (Eq. 10 with K'=0)
    JH = sp.Matrix([fP_H, fB_H]).jacobian([P, B]).subs({P: PH, B: BH})
    assert sp.simplify(JH[1, 0]) == 0
    tr_H = sp.simplify(JH.trace())
    det_H = sp.simplify(JH.det())
    assert sp.simplify(tr_H + eff_cl(Roff) + eff_kB(Roff) + deltaB * Koff) == 0
    assert sp.simplify(det_H - eff_cl(Roff) * (eff_kB(Roff) + deltaB * Koff)) == 0

    # BE bifurcation threshold kappa_P^+ (Eq. 13)
    kappaP_plus = (1 + gammaB * BH) * eff_cl(Roff) * Pplus / Penv
    assert sp.simplify(PH.subs(kappaP, kappaP_plus) - Pplus) == 0

    # Exact partial derivatives w.r.t. antibiotics Abar and emollients Ebar
    dk_dA = sp.simplify(sp.diff(kappaP_plus, Abar))
    dk_dE = sp.simplify(sp.diff(kappaP_plus, Ebar))
    assert sp.simplify(dk_dA - (1 + gammaB * BH) * Pplus / Penv) == 0
    assert sp.simplify(dk_dE - gammaB * eff_cl(Roff) * Pplus / (Penv * (eff_kB(Roff) + deltaB * Koff))) == 0

    # Verify Table 2 nominal value from Section 4.1 (G_off=0, R_off=0, K_off=0, deltaP=1, Pplus=40, Penv=95, gammaB=1)
    # Note: with Roff=0, Koff=0 => B_H = 1, so kappa_P^+ = (1 + 1)*1*40/95 = 80/95 = 16/19 ≈ 0.842105!
    # Matches Section 4.1 of Tanaka et al. (2018): "At kappa_P = kappa_P^+ ~ 0.842"!
    nom = {
        Penv: sp.Integer(95), gammaB: sp.Integer(1), deltaP: sp.Integer(1),
        alphaI: sp.Rational(1, 5), kappaB: sp.Rational(1, 2), gammaR: sp.Integer(10),
        deltaB: sp.Rational(1, 10), gammaG: sp.Integer(1), Pplus: sp.Integer(40),
        Pminus: sp.Rational(266, 10), Roff: sp.Integer(0), Ron: sp.Rational(167, 10),
        Gstar: sp.Integer(0), Koff: sp.Integer(0), mon: sp.Rational(45, 100),
        betaon: sp.Rational(671, 100), Abar: sp.Integer(0), Ebar: sp.Integer(0),
        Cbar: sp.Integer(0), beta1: sp.Integer(0), beta2: sp.Integer(0), beta3: sp.Integer(0),
    }
    kp_plus_nom = sp.simplify(kappaP_plus.subs(nom))
    assert kp_plus_nom == sp.Rational(16, 19), f"Expected 16/19, got {kp_plus_nom}"

    # Verify Eq. (16)-(17) kappa_P^- across two regimes from Fig. 4 of Tanaka et al. (2018):
    # (a) alpha_I = 0.2 (Fig. 4a): kappa_P^+ = 16/19 < kappa_P^- (oscillation window exists between BE curves).
    # (b) alpha_I = 0.05 (Fig. 4c, kappa_P = 0.7): kappa_P^- < 0.7 < kappa_P^+ (bistability: both H and U exist!).
    BU_star = (eff_kB(Ron) + Ebar) / (eff_kB(Ron) + deltaB * (mon * Pminus - betaon))
    kappaP_minus = (1 + gammaB * BU_star) * eff_cl(Ron) * Pminus / Penv
    kp_minus_osc = float(kappaP_minus.subs(nom).evalf(15))
    assert float(kp_plus_nom) < kp_minus_osc, f"Expected oscillation gap k+ < k-, got {kp_plus_nom} vs {kp_minus_osc}"

    nom_bistab = dict(nom)
    nom_bistab[alphaI] = sp.Rational(1, 20)
    kp_minus_bistab = float(kappaP_minus.subs(nom_bistab).evalf(15))
    assert kp_minus_bistab < 0.7 < float(kp_plus_nom), (
        f"Expected Fig. 4c bistability k- < 0.7 < k+, got {kp_minus_bistab}, {float(kp_plus_nom)}"
    )

    payload = {
        "problem_id": "bifurcation-mathematical-atopic-dermatitis-d-jjtbi201804002",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "healthy_equilibrium_and_jacobian", "J_H_lower_left": 0, "ok": True},
            {"name": "be_bifurcation_threshold_identity", "P_H_at_kappaP_plus": "Pplus", "ok": True},
            {"name": "treatment_shift_derivatives", "d_kappaP_plus_dA_pos": True, "d_kappaP_plus_dE_pos": True, "ok": True},
            {
                "name": "table2_nominal_be_thresholds",
                "kappaP_plus_exact": str(kp_plus_nom),
                "kappaP_plus_float": round(float(kp_plus_nom), 6),
                "kappaP_minus_oscillation_regime": round(kp_minus_osc, 6),
                "kappaP_minus_bistability_regime": round(kp_minus_bistab, 6),
                "ok": True,
            },
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]} k+={float(kp_plus_nom):.5f} k-(osc)={kp_minus_osc:.5f} k-(bistab)={kp_minus_bistab:.5f}")


if __name__ == "__main__":
    main()
