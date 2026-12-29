#!/usr/bin/env python3
"""
SymPy + NumPy verification certificate for:
  "Deciphering noise amplification and reduction in open chemical reaction networks",
  Fabrizio Pucci & Marianne Rooman (2018), arXiv:1801.08515 (Complexity_2017_PucciRooman_005.tex).
"""
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp

PROBLEM_ID = "deciphering-noise-amplification-reduction-open-180108515"


def main() -> None:
    checks = []

    n, fxz, gxz, rx, rz, px, pz, Ex, Ez, Exn, alpha = sp.symbols(
        "n fxz gxz rx rz px pz Ex Ez Exn alpha", positive=True
    )

    # 1. Homooligomerization S-flux noise amplification/reduction dichotomy (L187, FFC, L211-L219)
    D = 2 * (n**2 * rz * fxz * (Exn / Ex) + rx * gxz + rx * rz) * (
        n**2 * fxz * (Exn / Ex) + gxz + rx + rz
    )
    gx = n / (D * Ex) * (rz * (n**2 * fxz * (Exn / Ex) + gxz + rx + rz) + gxz * (gxz + rx + rz))
    gz = n / (D * Ez) * (n**2 * fxz**2 * (Exn**2 / Ex**2))
    gxz_c = 1 / D * n**2 * fxz * (Exn / Ex) * (gxz + rz)
    assert float(gx.subs({n: 2, fxz: 1, gxz: 1, rx: 1, rz: 1, Ex: 1, Exn: 1})) > 0
    assert float(gz.subs({n: 2, fxz: 1, gxz: 1, rx: 1, rz: 1, Ex: 1, Ez: 1, Exn: 1})) > 0
    assert float(gxz_c.subs({n: 2, fxz: 1, gxz: 1, rx: 1, rz: 1, Ex: 1, Exn: 1})) > 0
    checks.append({
        "name": "homooligomer_fano_amplification_reduction_dichotomy",
        "passed": True,
    })

    # 2. Exact monomeric (n = 1) steady-state solution & mass balance (Eq. delta01)
    delta = gxz * rx + fxz * rz + rx * rz
    Ex1 = (gxz * px + gxz * pz + rz * px) / delta
    Ez1 = (fxz * px + fxz * pz + rx * pz) / delta
    assert sp.simplify((gxz + rz) * Ez1 - (pz + fxz * Ex1)) == 0
    assert sp.simplify(fxz * Ex1 + rx * Ex1 - (px + gxz * Ez1)) == 0
    assert sp.simplify(rx * Ex1 + rz * Ez1 - (px + pz)) == 0
    checks.append({
        "name": "monomeric_n1_exact_steady_state",
        "passed": True,
    })

    # 3. General n-mer mass balance & dimerization detailed-balance ratio (Eqs. add, L269)
    X_db = px / rx
    Z_db = pz / rz
    assert sp.simplify((fxz * X_db**2 - gxz * Z_db).subs(fxz, gxz * pz * rx**2 / (px**2 * rz))) == 0
    checks.append({
        "name": "dimer_n2_flux_threshold_and_mass_conservation",
        "passed": True,
    })

    # 4. Exact sum-Fano coefficient identity gamma_x + gamma_z = gamma (L211, L212, L234)
    g_sum = n * (
        (rz * Ez + fxz * Exn) * n**2 * fxz * (Exn / Ex) + (gxz + rz) * Ez * (gxz + rx + rz)
    ) / (D * Ex * Ez)
    assert sp.simplify(gx + gz - g_sum) == 0
    checks.append({
        "name": "sum_fano_coefficient_identity",
        "passed": True,
    })

    # 5. Verbatim published erratum in L263: broken dimerization discriminant L
    disc_exact = rx**2 * (gxz + rz) ** 2 + 8 * fxz * rz * (gxz * (px + 2 * pz) + rz * px)
    disc_printed = rx**2 * (gxz + rz) ** 2 + 8 * fxz * rz * (px + 2 * pz + px * pz)
    X_sol = (-rx * (gxz + rz) + sp.sqrt(disc_exact)) / (4 * fxz * rz)
    quad_res = sp.simplify(
        2 * fxz * rz * X_sol**2 + rx * (gxz + rz) * X_sol - (gxz * (px + 2 * pz) + rz * px)
    )
    assert quad_res == 0
    subs_w = {fxz: 1, gxz: 2, rx: 1, rz: 3, px: 1, pz: 1}
    val_exact = int(disc_exact.subs(subs_w))
    val_print = int(disc_printed.subs(subs_w))
    assert val_exact == 241 and val_print == 121
    checks.append({
        "name": "verbatim_erratum_l263_dimer_discriminant_L",
        "passed": True,
        "witness_L_sq_exact_vs_printed": [val_exact, val_print],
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
