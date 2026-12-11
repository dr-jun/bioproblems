#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Sodium-Potassium Ion Dynamics & Seizure Excitability
Problem ID: influence-sodium-potassium-dynamics-excitabi-s1082700801324
Source: Cressman JR Jr, Ullah G, Ziburkus J, Schiff SJ, Barreto E (2009),
        J. Comput. Neurosci. 26(2):159-170 (DOI: 10.1007/s10827-008-0132-4, PMC2704057).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    Nai, Ko, IK, INa = sp.symbols("Nai Ko IK INa", real=True)
    rho, Gglia, eps, beta, gamma, koInf, RTF = sp.symbols(
        "rho Gglia eps beta gamma koInf RTF", positive=True
    )
    Ki0, Nai0, Nao0 = sp.symbols("Ki0 Nai0 Nao0", positive=True)

    # Eqs. (2)-(5), (10)
    Ipump = rho / ((1 + sp.exp((25 - Nai) / 3)) * (1 + sp.exp(sp.Rational(11, 2) - Ko)))
    Iglia = Gglia / (1 + sp.exp((18 - Ko) / sp.Rational(5, 2)))
    Idiff = eps * (Ko - koInf)

    dKo = -gamma * IK - 2 * beta * Ipump - Iglia - Idiff
    dNai = (gamma / beta) * INa - 3 * Ipump

    # 1. Exact 3:2 electrogenic ATPase cancellation: 3*dKo - 2*beta*dNai is strictly independent of rho
    combo = sp.simplify(3 * dKo - 2 * beta * dNai)
    expected_combo = -3 * gamma * IK - 2 * gamma * INa - 3 * Iglia - 3 * Idiff
    assert sp.simplify(combo - expected_combo) == 0
    assert sp.diff(combo, rho) == 0

    # 2. Exact strict positivity of partial derivatives of Ipump and Iglia
    dIpump_dNai = sp.simplify(sp.diff(Ipump, Nai))
    dIpump_dKo = sp.simplify(sp.diff(Ipump, Ko))
    dIglia_dKo = sp.simplify(sp.diff(Iglia, Ko))
    # Evaluate at nominal physiological point Nai=18, Ko=4, rho=1.25, Gglia=66
    subs_nom = {Nai: 18, Ko: 4, rho: sp.Rational(5, 4), Gglia: 66, eps: sp.Rational(4, 3),
                beta: 7, gamma: sp.Rational(33, 100), koInf: 4, RTF: sp.Rational(2664, 100),
                Ki0: 140, Nai0: 18, Nao0: 144}
    assert sp.N(dIpump_dNai.subs(subs_nom)) > 0
    assert sp.N(dIpump_dKo.subs(subs_nom)) > 0
    assert sp.N(dIglia_dKo.subs(subs_nom)) > 0

    # 3. Exact Nernst potential derivatives (Eqs. 3, 5, 10)
    Ki = Ki0 + (Nai0 - Nai)
    Nao = Nao0 - beta * (Nai - Nai0)
    VNa = RTF * sp.log(Nao / Nai)
    VK = RTF * sp.log(Ko / Ki)

    dVNa_dNai = sp.simplify(sp.diff(VNa, Nai))
    dVK_dKo = sp.simplify(sp.diff(VK, Ko))
    dVK_dNai = sp.simplify(sp.diff(VK, Nai))

    assert sp.simplify(dVNa_dNai - (-RTF * (Nao0 + beta * Nai0) / (Nai * Nao))) == 0
    assert sp.simplify(dVK_dKo - RTF / Ko) == 0
    assert sp.simplify(dVK_dNai - RTF / Ki) == 0

    vna_nom = float(sp.N(VNa.subs(subs_nom)))
    vk_nom = float(sp.N(VK.subs(subs_nom)))
    assert 54.0 < vna_nom < 57.0
    assert -96.0 < vk_nom < -93.0

    payload = {
        "problem_id": "influence-sodium-potassium-dynamics-excitabi-s1082700801324",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "electrogenic_3to2_atpase_cancellation", "d_combo_drho": 0, "ok": True},
            {"name": "pump_glia_strict_partial_monotonicity", "evaluated_at": "Nai=18,Ko=4", "ok": True},
            {"name": "nernst_exact_derivatives_eq3_eq5_eq10", "VNa_rest_mV": round(vna_nom, 2), "VK_rest_mV": round(vk_nom, 2), "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
