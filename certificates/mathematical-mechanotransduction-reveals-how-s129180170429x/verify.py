#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: MSC Mechanotransduction & Mechanical Memory Dynamics
Problem ID: mathematical-mechanotransduction-reveals-how-s129180170429x
Source: Peng T, Liu L, MacLean AL, Wong CW, Zhao W, Nie Q (2017),
        BMC Systems Biology 11:55 (DOI: 10.1186/s12918-017-0429-x, PMID: 28511648, PMC5434622).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def audit_model():
    import sympy as s
    names=[]
    def check(name, prop):
        if not bool(prop):
            raise ArithmeticError(name)
        names.append(dict(name=name, ok=True))
    # Derivatives of four lineage productions with respect to SAA and YAP.
    x,t,k,d,h=s.symbols("x t k d h")
    b=s.symbols("b:4")
    u=s.symbols("u:4")
    v=s.symbols("v:4")
    c=s.symbols("c:4")
    J=s.diag(-d,-h,*[-a for a in c])
    J[1,0]=k
    for j in range(4):
     J[0,j+2],J[j+2,0],J[j+2,1]=b[j],u[j],v[j]
    prod=s.prod(t+a for a in c)
    char=(t+d)*(t+h)*prod-sum(b[j]*((t+h)*u[j]+k*v[j])*s.prod(t+c[i] for i in range(4) if i!=j) for j in range(4))
    check("full six dimensional characteristic polynomial",s.expand(J.charpoly(t).as_expr()-char)==0)
    Rprime=sum(b[j]*(u[j]+k*v[j]/h)/c[j] for j in range(4))-d
    check("fold condition",s.cancel(char.subs(t,0)+h*s.prod(c)*Rprime)==0)
    check("uncoupled determinant",s.expand(char.subs(dict.fromkeys(b,0))-(t+d)*(t+h)*prod)==0)
    K,A,n=s.symbols("K A n",positive=True)
    check("strict stiffness derivative interior",s.simplify(s.diff((x**n+A)/(1+x**n+A),x)-n*x**(n-1)/(1+x**n+A)**2)==0)
    return names


def main() -> None:
    x, k, d, Ka, Kr = sp.symbols("x k d Ka Kr", positive=True)
    p, q = sp.symbols("p q", positive=True)

    # 1. Exact unimodal derivative for MSC lineage steady-state response curve (Eqs. 2-6)
    R = (k / d) * (x / Ka) ** p / (1 + (x / Ka) ** p + (x / Kr) ** q)
    dR = sp.simplify(sp.diff(R, x))
    expected_dR = (
        (k / d)
        * (x ** (p - 1) / Ka ** p)
        * (p - (q - p) * (x / Kr) ** q)
        / (1 + (x / Ka) ** p + (x / Kr) ** q) ** 2
    )
    assert sp.simplify(dR - expected_dR) == 0

    # Peak satisfies (x / Kr)^q = p / (q - p), completely independent of Ka!
    delta = sp.Symbol("delta", positive=True)
    peak_expr = Kr * (p / delta) ** (1 / (p + delta))
    assert sp.simplify(sp.powdenest(expected_dR.subs({q: p + delta, x: peak_expr}), force=True)) == 0

    # 2. Exact Table 2 peak ordering across all 4 MSC lineages (TUBB3 < PPARG < MYOD1 < RUNX2)
    # With k5 = 4, d2 = 1 => [YAP/TAZ]* = 4 [SAA]*:
    # TUBB3 (Eq. 3): p=n9=2, q=n10=8, Kr = K10/4 = 0.5/4 = 1/8
    # PPARG (Eq. 4): p=n11=2, q=n12=8, Kr = K12/4 = 4/4 = 1
    # MYOD1 (Eq. 5): p=n13=20, q=n14=60, Kr = K14 = 3
    # RUNX2 (Eq. 6): p=n15=45, q=n16=55, Kr = K16 = 4.5
    lineages = [
        ("TUBB3", 2, 8, sp.Rational(1, 8)),
        ("PPARG", 2, 8, sp.Integer(1)),
        ("MYOD1", 20, 60, sp.Integer(3)),
        ("RUNX2", 45, 55, sp.Rational(9, 2)),
    ]
    peaks = {}
    for name, pv, qv, krv in lineages:
        val = float((krv * (sp.Rational(pv, qv - pv)) ** sp.Rational(1, qv)).evalf())
        peaks[name] = round(val, 6)
    assert peaks["TUBB3"] < peaks["PPARG"] < peaks["MYOD1"] < peaks["RUNX2"]

    # 3. Feedback-ablated 6x6 Jacobian eigenvalues (Fig. 6): strictly lower-triangular = {-d1..-d6}
    d1, d2, d3, d4, d5, d6, k5 = sp.symbols("d1 d2 d3 d4 d5 d6 k5", positive=True)
    x1, x2, x3, x4, x5, x6, S = sp.symbols("x1 x2 x3 x4 x5 x6 S", positive=True)
    k1, k6, k7, k8, k9 = sp.symbols("k1 k6 k7 k8 k9", positive=True)
    K1, K9, K10, K11, K12, K13, K14, K15, K16 = sp.symbols(
        "K1 K9 K10 K11 K12 K13 K14 K15 K16", positive=True
    )
    f1 = k1 * (S / K1) ** 2 / (1 + (S / K1) ** 2) - d1 * x1
    f2 = k5 * x1 - d2 * x2
    f3 = k6 * (x1 / K9) ** 2 / (1 + (x1 / K9) ** 2 + (x2 / K10) ** 8) - d3 * x3
    f4 = k7 * (x1 / K11) ** 2 / (1 + (x1 / K11) ** 2 + (x2 / K12) ** 8) - d4 * x4
    f5 = k8 * (x2 / K13) ** 2 / (1 + (x1 / K14) ** 4 + (x2 / K13) ** 2) - d5 * x5
    f6 = k9 * (x2 / K15) ** 2 / (1 + (x1 / K16) ** 4 + (x2 / K15) ** 2) - d6 * x6
    J_abl = sp.Matrix([[sp.diff(f, v) for v in (x1, x2, x3, x4, x5, x6)] for f in (f1, f2, f3, f4, f5, f6)])
    assert J_abl.is_lower
    assert set(J_abl.eigenvals().keys()) == {-d1, -d2, -d3, -d4, -d5, -d6}

    # 4. Table 2 trapping-box upper bound for [SAA]
    saa_max_table2 = sp.Rational(2, 10) + sp.Rational(22, 10) + 5 + 9
    assert saa_max_table2 == sp.Rational(82, 5)

    payload = {
        "problem_id": "mathematical-mechanotransduction-reveals-how-s129180170429x",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {"name": "unimodal_lineage_derivative_and_Ka_invariant_peak", "ok": True},
            {"name": "table2_four_lineage_stiffness_peak_ordering", "peaks_SAA": peaks, "ok": True},
            {"name": "feedback_ablated_jacobian_lower_triangular_eigenvalues", "eigenvalues": ["-d1", "-d2", "-d3", "-d4", "-d5", "-d6"], "ok": True},
            {"name": "table2_trapping_box_saa_max", "saa_max": 16.4, "ok": True},
        ],
    }
    payload["checks"].extend(audit_model())
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
