#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Amyloid-Beta Intracellular Calcium Conservation & PMCA Saturation
Problem ID: mathematical-model-amyloid-beta-nalpone0202503
Source: Latulippe J, Lotito D, Murby D (2018), A mathematical model for the effects of amyloid
        beta on intracellular calcium, PLoS ONE 13(8):e0202503 (PMC6105003, PMID:30133494).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    c, ce, p, a, jER = sp.symbols("c c_e p a J_ER", nonnegative=True)
    gam, a1, a2, kb, Vpm, Kpm = sp.symbols("gamma a1 a2 k_beta V_pm K_pm", positive=True)
    K1, K2, K3, K4, K5 = sp.symbols("K1 K2 K3 K4 K5", positive=True)
    k1, k2, kd, ka = sp.symbols("k1 k2 k_d k_alpha", positive=True)

    # 1. Exact cytosol-ER total calcium conservation (Eqs. 18-19, ps = 0) & basal Ca2+ equilibrium
    Jin = a1 + a2 * p + kb * a ** 4
    Jpm = Vpm * c ** 2 / (Kpm ** 2 + c ** 2)
    Jserca = (c - K1 * ce) / (K2 + K3 * c + K4 * ce + K5 * c * ce)
    dc_dt = jER - Jserca + Jin - Jpm
    dce_dt = -gam * (jER - Jserca)
    assert sp.simplify(dc_dt + dce_dt / gam - (Jin - Jpm)) == 0

    c_star = Kpm * sp.sqrt(Jin / (Vpm - Jin))
    assert sp.simplify((Jin - Jpm).subs(c, c_star)) == 0

    # Table 1 exact PMCA saturation threshold a_crit(0) = ((Vpm - a1)/kb)^(1/4) = 2.797^(1/4)
    tbl = {
        gam: sp.Rational(54, 10),
        a1: sp.Rational(3, 1000),
        a2: sp.Rational(2, 100),
        kb: sp.Integer(1),
        Vpm: sp.Rational(28, 10),
        Kpm: sp.Rational(425, 1000),
        K1: sp.Rational(1, 10000),
        K2: sp.Rational(7, 1000),
        K3: sp.Rational(6, 100),
        K4: sp.Rational(14, 10000),
        K5: sp.Rational(7, 1000),
        k1: sp.Rational(13, 1000),
        k2: sp.Rational(18, 100),
        kd: sp.Rational(13, 100),
        ka: sp.Rational(75, 100),
    }
    a_crit_p0 = ((tbl[Vpm] - tbl[a1]) / tbl[kb]) ** sp.Rational(1, 4)
    a_crit_float = float(a_crit_p0)
    assert 1.293 < a_crit_float < 1.294

    # 2. Bidirectional 4-state Markov SERCA pump derivatives (Eq. 10)
    dJ_dc = sp.factor(sp.diff(Jserca, c))
    dJ_dce = sp.factor(sp.diff(Jserca, ce))
    num_dc, den_dc = sp.fraction(dJ_dc)
    num_dce, den_dce = sp.fraction(dJ_dce)
    assert sp.simplify(num_dc - (K1 * K3 * ce + K1 * K5 * ce ** 2 + K2 + K4 * ce)) == 0
    assert sp.simplify(num_dce + (K1 * K2 + K1 * K3 * c + K4 * c + K5 * c ** 2)) == 0
    assert sp.simplify(Jserca.subs(ce, c / K1)) == 0

    # 3. Exact Eq. (17) RyR sensitivity derivative audit (partial k3 / partial a < 0)
    k3 = k1 + k2 * c ** 3 / ((kd + ka * a) ** 3 + c ** 3)
    dk3_da = sp.factor(sp.diff(k3, a))
    expected_dk3 = -3 * k2 * ka * c ** 3 * (kd + ka * a) ** 2 / ((kd + ka * a) ** 3 + c ** 3) ** 2
    assert sp.simplify(dk3_da - expected_dk3) == 0
    assert sp.simplify(k3.subs(c, kd + ka * a) - (k1 + k2 / 2)) == 0
    ec50_a0 = (kd + ka * 0).subs(tbl)
    ec50_a1 = (kd + ka * 1).subs(tbl)
    assert ec50_a0 == sp.Rational(13, 100)
    assert ec50_a1 == sp.Rational(88, 100)

    payload = {
        "problem_id": "mathematical-model-amyloid-beta-nalpone0202503",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "cytosol_er_conservation_and_pmca_saturation_asymptote",
                "basal_ca_formula": "K_pm*sqrt(J_in/(V_pm - J_in))",
                "table1_a_crit_p0_exact": "(2797/1000)^(1/4)",
                "table1_a_crit_p0_numeric": round(a_crit_float, 6),
                "paper_reported_asymptote": 1.293,
                "ok": True,
            },
            {
                "name": "bidirectional_serca_monotonicity_and_reversal",
                "dJ_SERCA_dc_sign": "strictly_positive",
                "dJ_SERCA_dce_sign": "strictly_negative",
                "reversal_ratio": "c_e = c / K_1",
                "ok": True,
            },
            {
                "name": "ryr_eq17_sensitivity_derivative_audit",
                "dk3_da_sign": "strictly_negative_for_k_alpha_gt_0",
                "ec50_a0_uM": str(ec50_a0),
                "ec50_a1_uM": str(ec50_a1),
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
