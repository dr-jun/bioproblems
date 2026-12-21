#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Niche-Controlled Proliferation of Leukemic Stem Cells
Problem ID: niche-controlled-proliferation-leukemi-11538026017861
Source: Harnisch C, Uschner F, Roeder I, Glauche I, Fassoni AC (2026),
        Bulletin of Mathematical Biology, DOI 10.1007/s11538-026-01786-1, PMC13789009.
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
    q,a,r,b,z=s.symbols('q a r b z')
    x,y=1-a-b,1-q-r
    F=[]
    for Q,A,v,p,w in [(q,a,1,2,s.Rational(1,4)),(r,b,16,1,s.Rational(1,2))]:
        f=4*y*A-v*x*Q
        F.extend([f,-f+x*(p*A+v*w*Q)-s.Rational(5,3)*A])
    F=s.Matrix(F)
    J=F.jacobian([q,a,r,b])
    for e,h in [([2,1,0,0],(6*z**2+31*z+12)*(9*z**2+117*z+32)/54),([0,0,1,2],(3*z**2+62*z+48)*(9*z**2+36*z+1)/27)]:
        point=dict(zip([q,a,r,b],[s.Rational(i,3) for i in e]))
        check('equilibrium '+str(e),F.subs(point)==s.zeros(4,1))
        check('characteristic polynomial '+str(e),s.expand(J.subs(point).charpoly(z).as_expr()-h)==0)
        check('all eigenvalues negative '+str(e),all(t.is_negative for t in J.subs(point).eigenvals()))
    check('zero net flux on Q capacity',s.simplify((F[0]+F[2]).subs(r,1-q)+(1-a-b)*(q+16*(1-q)))==0)
    return names


def main() -> None:
    tAQ, tQA, KQ, KA, pA, pQ, dA, c = sp.symbols("tAQ tQA KQ KA pA pQ dA c", positive=True)
    NQ, NA = sp.symbols("NQ NA", positive=True)

    # 1. Hoffmann monoclonal model (Eqs. 8-12)
    fQ1 = tAQ * (1 - NQ / KQ) * NA - tQA * (1 - NA / KA) * NQ
    fA1 = -fQ1 + (pA * (1 - NA / KA) - dA - c) * NA
    al1 = (pA - dA - c) / pA
    NA1 = al1 * KA
    NQ1 = KQ / (1 + (tQA / tAQ) * (KQ / KA) * (1 - al1) / al1)
    assert sp.simplify(fQ1.subs({NQ: NQ1, NA: NA1})) == 0
    assert sp.simplify(fA1.subs({NQ: NQ1, NA: NA1})) == 0
    JC1 = sp.Matrix([fQ1, fA1]).jacobian([NQ, NA]).subs({NQ: NQ1, NA: NA1, dA: pA * (1 - al1) - c})
    assert sp.simplify(JC1.det() - (al1 * KA * tAQ / KQ + (1 - al1) * tQA) * pA * al1) == 0

    # 2. Reduced Pedersen monoclonal model (Eqs. 17-21)
    fQ2 = tAQ * (1 - NQ / KQ) * NA - tQA * NQ
    fA2 = -fQ2 + pA * tQA * NQ - (dA + c) * NA
    al2 = (pA * tAQ - dA - c) / (pA * tAQ)
    NQ2 = al2 * KQ
    NA2 = tQA * al2 * KQ / (tAQ * (1 - al2))
    assert sp.simplify(fQ2.subs({NQ: NQ2, NA: NA2})) == 0
    assert sp.simplify(fA2.subs({NQ: NQ2, NA: NA2})) == 0
    JC2 = sp.Matrix([fQ2, fA2]).jacobian([NQ, NA]).subs({NQ: NQ2, NA: NA2, dA: pA * tAQ * (1 - al2) - c})
    assert sp.simplify(JC2.det() - pA * tAQ * tQA * al2) == 0
    assert sp.simplify(-JC2.trace() - (tQA / (1 - al2) + tAQ * (1 + pA) * (1 - al2))) == 0

    # 3. Two-clone invasion blocks B_n & Published Typo Audits (Eqs. 18, 20, 29)
    tAQn, tQAn, pAn, tAQl, tQAl, pAl, dAl = sp.symbols("tAQn tQAn pAn tAQl tQAl pAl dAl", positive=True)
    NQn, NAn, NQl, NAl = sp.symbols("NQn NAn NQl NAl", positive=True)
    aln, all_, al1_typo = sp.symbols("aln all al1_typo", real=True)

    # Hoffmann B_n
    fQl_H = tAQl * (1 - (NQn + NQl) / KQ) * NAl - tQAl * (1 - (NAn + NAl) / KA) * NQl
    fAl_H = -fQl_H + (pAl * (1 - (NAn + NAl) / KA) - dAl - c) * NAl
    NQn_s = KQ / (1 + (tQAn / tAQn) * (KQ / KA) * (1 - aln) / aln)
    Bn_H = sp.Matrix([fQl_H, fAl_H]).jacobian([NQl, NAl]).subs(
        {NQl: 0, NAl: 0, NQn: NQn_s, NAn: aln * KA, dAl: pAl * (1 - all_) - c}
    )
    assert sp.simplify(Bn_H.det() - (1 - aln) * tQAl * pAl * (aln - all_)) == 0
    d1_H_exact = sp.simplify(-Bn_H.trace())
    d1_H_pub = (
        (1 - aln) * tQAl
        + KQ * tAQl * tQAn * (1 - al1_typo) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn)
        + pAl * (aln - all_)
    )
    assert sp.simplify(
        (d1_H_exact - d1_H_pub)
        - KQ * tAQl * tQAn * (al1_typo - aln) / (aln * KA * tAQn + (1 - aln) * KQ * tQAn)
    ) == 0

    # Reduced Pedersen B_n
    fQl_P = tAQl * (1 - (NQn + NQl) / KQ) * NAl - tQAl * NQl
    fAl_P = -fQl_P + pAl * tQAl * NQl - (dAl + c) * NAl
    Bn_P = sp.Matrix([fQl_P, fAl_P]).jacobian([NQl, NAl]).subs(
        {NQl: 0, NAl: 0, NQn: aln * KQ, dAl: pAl * tAQl * (1 - all_) - c}
    )
    assert sp.simplify(Bn_P.det() - tQAl * tAQl * pAl * (aln - all_)) == 0
    d1_P_exact = sp.simplify(-Bn_P.trace())
    d1_P_pub = tQAl + tAQl * (1 - aln + pAn * (1 - all_))
    assert sp.simplify((d1_P_exact - d1_P_pub) - tAQl * (1 - all_) * (pAl - pAn)) == 0

    # 4. Unified model (Eq. 25, Appendix A) quadratic equilibrium & Dulac-Bendixson criterion
    fQ3 = tAQ * (1 - NQ / KQ) * NA - tQA * (1 - NA / KA) * NQ
    fA3 = -fQ3 + (pA * NA + pQ * tQA * NQ) * (1 - NA / KA) - (dA + c) * NA
    al3 = pA + tAQ * pQ - (dA + c)
    kap = tAQ * KA - tQA * KQ
    u_quad = (-kap * pA) * NA**2 + (kap * (al3 + pA) - KA * tAQ * (pA + tAQ * pQ)) * KA * NA + al3 * KA**2 * KQ * tQA
    assert sp.simplify(u_quad.subs(NA, 0) - al3 * KA**2 * KQ * tQA) == 0
    assert sp.simplify(u_quad.subs(NA, KA) - (-KA**3 * tAQ * (dA + c))) == 0
    div_dulac = sp.simplify(sp.diff(fQ3 / (NQ * NA), NQ) + sp.diff(fA3 / (NQ * NA), NA))
    assert sp.simplify(div_dulac - (-pA / (KA * NQ) - (pQ + 1) * tQA / NA**2 - tAQ / NQ**2)) == 0

    payload = {
        "problem_id": "niche-controlled-proliferation-leukemi-11538026017861",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "monoclonal_hoffmann_and_pedersen_stability",
                "hoffmann_c0": "(al*KA*tAQ/KQ + (1-al)*tQA) * pA * al",
                "pedersen_c0": "pA * tAQ * tQA * al",
                "ok": True,
            },
            {
                "name": "two_clone_competitive_exclusion_and_eq18_eq20_eq29_audit",
                "hoffmann_eq20_discrepancy": "KQ * tAQl * tQAn * (al1 - aln) / den",
                "pedersen_eq29_discrepancy": "tAQl * (1 - all) * (pAl - pAn)",
                "ok": True,
            },
            {
                "name": "unified_model_unique_equilibrium_and_dulac_bendixson",
                "u_at_KA": "-KA^3 * tAQ * (dA + c) < 0",
                "dulac_divergence": "-pA/(KA*NQ) - (pQ+1)*tQA/NA^2 - tAQ/NQ^2 < 0",
                "ok": True,
            },
        ],
    }
    payload["checks"].extend(audit_model())
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
