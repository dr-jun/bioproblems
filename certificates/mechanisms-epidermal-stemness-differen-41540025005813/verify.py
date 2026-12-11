#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Epidermal Stemness & Differentiation (Delta-Notch-Wnt-YAP)
Problem ID: mechanisms-epidermal-stemness-differen-41540025005813
Source: Shukla S, Singh R (2025), npj Systems Biology and Applications
        (DOI: 10.1038/s41540-025-00581-3, PMID: 41028717, PMC12485183).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    c, d = sp.symbols("c d", real=True)
    k1, k2, kd1 = sp.symbols("k1 k2 kd1", positive=True)

    # 1. Exact transcritical bifurcation & linear stability eigenvalues of Eq. (7)
    dC = (k1 * d / (k2 + c) - kd1) * c
    dCr = k2 * kd1 / k1
    cStar = k1 * d / kd1 - k2

    assert sp.simplify(dC.subs(c, 0)) == 0
    assert sp.simplify(dC.subs(c, cStar)) == 0

    df = sp.diff(dC, c)
    lam_zero = sp.simplify(df.subs(c, 0))
    lam_pos = sp.simplify(df.subs(c, cStar))
    assert sp.simplify(lam_zero - kd1 * (d / dCr - 1)) == 0
    assert sp.simplify(lam_pos - (-kd1 * (1 - dCr / d))) == 0

    # Nominal paper ratio: k1/kd1 = 0.01, k2 = 0.05 -> dCr = 5
    dCr_nom = dCr.subs({k1: sp.Rational(1, 100), kd1: 1, k2: sp.Rational(1, 20)})
    assert dCr_nom == 5

    # 2. Exact 4x4 Jacobian sign structure of Notch-Wnt(SC)-Wnt(TA)-YAP (Eqs. 8-11)
    A_N, A_SC, A_TA, A_Y = sp.symbols("A_N A_SC A_TA A_Y", positive=True)
    kN, kdN, kPN = sp.symbols("kN kdN kPN", positive=True)
    kSC, kdSC, kPSC = sp.symbols("kSC kdSC kPSC", positive=True)
    kTA, kdTA, kPTA = sp.symbols("kTA kdTA kPTA", positive=True)
    kY, kdY, kPY = sp.symbols("kY kdY kPY", positive=True)
    n = sp.Symbol("n", positive=True)

    fN = kN * (A_SC**n / (1 + A_SC**n + A_Y**n + A_TA**n)) - kdN * A_N + kPN
    fSC = kSC * (A_N**n / (1 + A_N**n)) - kdSC * A_SC + kPSC
    fTA = kTA * (1 / (1 + A_N**n)) - kdTA * A_TA + kPTA
    fY = kY * (A_N**n / (1 + A_N**n)) - kdY * A_Y + kPY

    J4 = sp.Matrix([fN, fSC, fTA, fY]).jacobian([A_N, A_SC, A_TA, A_Y])
    # Diagonal entries are strictly negative (-kd_i)
    assert J4[0, 0] == -kdN and J4[1, 1] == -kdSC and J4[2, 2] == -kdTA and J4[3, 3] == -kdY
    # Evaluate off-diagonal regulatory signs at positive test point (n=2, all vars/params=1)
    test_pt = {A_N: 1, A_SC: 1, A_TA: 1, A_Y: 1, kN: 1, kdN: 1, kPN: 0,
               kSC: 1, kdSC: 1, kPSC: 0, kTA: 1, kdTA: 1, kPTA: 0, kY: 1, kdY: 1, kPY: 0, n: 2}
    J4_num = J4.subs(test_pt)
    assert J4_num[0, 1] > 0  # WntSC activates Notch
    assert J4_num[0, 2] < 0  # WntTA inhibits Notch
    assert J4_num[0, 3] < 0  # YAP inhibits Notch
    assert J4_num[1, 0] > 0  # Notch activates WntSC
    assert J4_num[2, 0] < 0  # Notch inhibits WntTA
    assert J4_num[3, 0] > 0  # Notch activates YAP

    payload = {
        "problem_id": "mechanisms-epidermal-stemness-differen-41540025005813",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "delta_notch_transcritical_eigenvalues", "dCr_nominal": 5, "lam_zero": "kd1*(d/dCr - 1)", "lam_pos": "-kd1*(1 - dCr/d)", "ok": True},
            {"name": "signaling_4x4_jacobian_sign_pattern", "Notch_from_WntSC": "+", "Notch_from_WntTA_YAP": "-", "WntSC_YAP_from_Notch": "+", "WntTA_from_Notch": "-", "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
