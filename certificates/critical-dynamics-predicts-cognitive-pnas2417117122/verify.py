#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Critical Brain Dynamics, Baseline-Invariant TCs & ASM/SWS Perturbations
Problem ID: critical-dynamics-predicts-cognitive-pnas2417117122
Source: Müller PM, Miron G, Holtkamp M, Meisel C (2025), Critical dynamics predicts cognitive
        performance and provides a common framework for heterogeneous mechanisms impacting
        cognition, PNAS 122(14):e2417117122 (PMC12002245, PMID:40178891).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Gaussian spatial coupling kernel G(r; sigma) = exp(-r^2 / (2 sigma^2))
    r, sigma = sp.symbols("r sigma", positive=True)
    G = sp.exp(-r**2 / (2 * sigma**2))
    assert sp.simplify(G.subs(r, 0) - 1) == 0
    dG = sp.diff(G, r)
    assert sp.simplify(dG - (-(r / sigma**2) * G)) == 0
    assert sp.simplify(dG.subs({r: 2, sigma: 4}) + sp.Rational(1, 8) * sp.exp(-sp.Rational(1, 8))) == 0

    # 2. Baseline-invariant lag-1 temporal correlation TC_1(lam) = 1 - ln(2) / ln(lam)
    lam, b, k = sp.symbols("lam b k", positive=True)
    A = (1 - b) * lam**k + b
    tc1 = 1 - sp.log(2) / sp.log(lam)
    tc0 = -sp.log(2) / sp.log(lam)
    assert sp.simplify(tc1 - (tc0 + 1)) == 0

    # Verify exact half-maximum crossing: A(tc1) = b + (A(1) - b) / 2 identically in b
    lhs = sp.simplify(A.subs(k, tc1))
    rhs = sp.simplify(b + (A.subs(k, 1) - b) / 2)
    assert sp.simplify(lhs - rhs) == 0

    # Derivative & critical divergence as lam -> 1^-
    dtc1 = sp.simplify(sp.diff(tc1, lam))
    expected_dtc1 = sp.log(2) / (lam * sp.log(lam)**2)
    assert sp.simplify(dtc1 - expected_dtc1) == 0
    assert sp.limit(tc1, lam, 1, dir="-") == sp.oo

    # 3. ASM excitatory scaling (f_exc) & SWS off-periods (p_Off) perturbations
    lamE, lamI, fExc, pOff = sp.symbols("lamE lamI fExc pOff", positive=True)
    lam_asm = fExc * lamE - lamI
    lam_sws = (1 - pOff) * lam
    lam_comb = (1 - pOff) * (fExc * lamE - lamI)

    assert sp.simplify(sp.diff(lam_asm, fExc) - lamE) == 0
    assert sp.simplify(sp.diff(lam_sws, pOff) + lam) == 0
    assert sp.simplify(sp.diff(tc1.subs(lam, lam_sws), pOff) +
                       sp.log(2) / ((1 - pOff) * sp.log((1 - pOff) * lam)**2)) == 0

    # Concrete balanced critical network witness: lamE=5/4, lamI=1/4, fExc=9/10, pOff=1/10
    w_asm = lam_asm.subs({lamE: sp.Rational(5, 4), lamI: sp.Rational(1, 4), fExc: sp.Rational(9, 10)})
    w_sws = lam_sws.subs({lam: 1, pOff: sp.Rational(1, 10)})
    w_comb = lam_comb.subs({lamE: sp.Rational(5, 4), lamI: sp.Rational(1, 4),
                            fExc: sp.Rational(9, 10), pOff: sp.Rational(1, 10)})
    assert w_asm == sp.Rational(7, 8)
    assert w_sws == sp.Rational(9, 10)
    assert w_comb == sp.Rational(63, 80)
    assert w_comb < w_asm < w_sws < 1
    assert float(tc1.subs(lam, w_comb)) < float(tc1.subs(lam, w_asm)) < float(tc1.subs(lam, w_sws))

    payload = {
        "problem_id": "critical-dynamics-predicts-cognitive-pnas2417117122",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "gaussian_kernel_derivative_and_peak",
                "dG_dr": str(dG),
                "ok": True,
            },
            {
                "name": "baseline_invariant_lag1_tc_and_critical_divergence",
                "tc1_formula": str(tc1),
                "dtc1_dlam": str(expected_dtc1),
                "limit_as_lam_to_1_minus": "oo",
                "ok": True,
            },
            {
                "name": "asm_and_sws_tc_shortening_witness",
                "lam_asm_witness": str(w_asm),
                "lam_sws_witness": str(w_sws),
                "lam_combined_witness": str(w_comb),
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
