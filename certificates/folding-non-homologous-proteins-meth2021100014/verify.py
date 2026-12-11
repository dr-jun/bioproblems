#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: C-I-TASSER Deep-Learning Contact-Guided Protein Folding
Problem ID: folding-non-homologous-proteins-meth2021100014
Source: Zheng W, Zhang C, Li Y, Pearce R, Bell EW, Zhang Y (2021),
        Cell Reports Methods 1(3):100014 (PMC8336924, STAR Methods Eqs. S13-S15, S18, S21, S22).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Local C-alpha orthonormal frame (Equations S13-S15)
    u1, u2, u3, v1, v2, v3 = sp.symbols("u1 u2 u3 v1 v2 v3", real=True)
    u = sp.Matrix([u1, u2, u3])
    v = sp.Matrix([v1, v2, v3])
    add_v = u + v
    sub_v = u - v
    crs_v = u.cross(v)
    # Exact algebraic orthogonality modulo |u|^2 = |v|^2 = 1
    assert sp.simplify(add_v.dot(sub_v) - (u.dot(u) - v.dot(v))) == 0
    assert sp.simplify(add_v.dot(crs_v)) == 0
    assert sp.simplify(sub_v.dot(crs_v)) == 0
    assert sp.simplify(add_v.dot(add_v) + sub_v.dot(sub_v) - 2 * (u.dot(u) + v.dot(v))) == 0

    # 2. Smooth 4-branch sinusoidal contact restraint potential E_Scon(d) (Equation S21)
    U, dCut, D, dMax, d = sp.symbols("U dCut D dMax d", positive=True)
    e_mid1 = -sp.Rational(1, 2) * U * (1 - sp.sin((d - (dCut + D) / 2) / (D - dCut) * sp.pi))
    e_mid2 = sp.Rational(1, 2) * U * (1 + sp.sin((d - (D + dMax) / 2) / (dMax - D) * sp.pi))

    # C^0 continuity at dCut, D, dMax
    assert sp.simplify(e_mid1.subs(d, dCut) + U) == 0
    assert sp.simplify(e_mid1.subs(d, D)) == 0
    assert sp.simplify(e_mid2.subs(d, D)) == 0
    assert sp.simplify(e_mid2.subs(d, dMax) - U) == 0
    # C^1 smoothness: exact zero derivatives at all three switching thresholds
    de1 = sp.diff(e_mid1, d)
    de2 = sp.diff(e_mid2, d)
    assert sp.simplify(de1.subs(d, dCut)) == 0
    assert sp.simplify(de1.subs(d, D)) == 0
    assert sp.simplify(de2.subs(d, D)) == 0
    assert sp.simplify(de2.subs(d, dMax)) == 0

    # 3. REMC geometric temperature ladder constant adjacent ratio (Equation S18)
    tMin, tMax, N, i = sp.symbols("tMin tMax N i", positive=True)
    Ti = tMin * (tMax / tMin)**((i - 1) / (N - 1))
    Ti1 = tMin * (tMax / tMin)**(i / (N - 1))
    ratio = sp.simplify(sp.powsimp(Ti1 / Ti, force=True))
    assert sp.simplify(ratio - (tMax / tMin)**(1 / (N - 1))) == 0

    # 4. TM-score convexity in u = (d_i / d_0)^2 (Equation S22 -> Jensen lower bound vs RMSD)
    u_var = sp.Symbol("u_var", nonnegative=True)
    f = 1 / (1 + u_var)
    f2 = sp.simplify(sp.diff(f, u_var, 2))
    assert sp.simplify(f2 - 2 / (1 + u_var)**3) == 0
    # Strict outlier demonstration: 9 residues at d=0 and 1 outlier at d=10*d0 -> RMSD^2/d0^2 = 10
    # TM = 9/10 + 1/(10*101) = 910/1010 = 0.90099 >> 1/(1+10) = 0.09091
    tm_ex = sp.Rational(9, 10) + sp.Rational(1, 1010)
    jensen_lb = sp.Rational(1, 11)
    assert tm_ex > jensen_lb

    payload = {
        "problem_id": "folding-non-homologous-proteins-meth2021100014",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "local_ca_orthonormal_frame_eqs_s13_s15", "orthogonal_residuals": [0, 0, 0], "parallelogram": "4", "ok": True},
            {"name": "contact_restraint_c1_smoothness_eq_s21", "switching_values": ["-U", "0", "U"], "switching_derivs": [0, 0, 0, 0], "ok": True},
            {"name": "remc_geometric_ladder_eq_s18", "adjacent_ratio": "(tMax/tMin)^(1/(N-1))", "ok": True},
            {"name": "tmscore_vs_rmsd_jensen_convexity_eq_s22", "f_second_deriv": "2/(1+u)^3", "outlier_tm": "910/1010", "rmsd_jensen_lb": "1/11", "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
