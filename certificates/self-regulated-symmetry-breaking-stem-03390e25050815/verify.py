#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Self-Regulated Symmetry Breaking Model for Stem Cell Differentiation
Problem ID: self-regulated-symmetry-breaking-stem-03390e25050815
Source: McElroy M, Green K, Voulgarakis NK (2023),
        Self-Regulated Symmetry Breaking Model for Stem Cell Differentiation,
        Entropy 25(5):815, DOI 10.3390/e25050815, PMC10217192.
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def first_lyapunov(F_expr, G_expr, x, y, omega):
    def d(expr, *vs):
        r = expr
        for v in vs:
            r = sp.diff(r, v)
        return r.subs({x: 0, y: 0})
    return sp.simplify(
        (d(F_expr, x, x, x) + d(F_expr, x, y, y) + d(G_expr, x, x, y) + d(G_expr, y, y, y)) / 16
        + (
            d(F_expr, x, y) * (d(F_expr, x, x) + d(F_expr, y, y))
            - d(G_expr, x, y) * (d(G_expr, x, x) + d(G_expr, y, y))
            - d(F_expr, x, x) * d(G_expr, x, x)
            + d(F_expr, y, y) * d(G_expr, y, y)
        ) / (16 * omega)
    )


def audit_model():
    import sympy as s
    names=[]
    def check(name, prop):
        if not bool(prop):
            raise ArithmeticError(name)
        names.append(dict(name=name, ok=True))
    D,m,M,G=s.symbols('D m M G',positive=True)
    y=s.Symbol('y',real=True)
    c=1-M**2-D
    logp=(M**2/D-1)*s.log(m)-m**2/(2*D)-(y-c)**2/(2*D*G)
    u=(1-y-m**2)*m-D*(2*m+m**2*s.diff(logp,m))
    v=G*(m**2-M**2)
    check('probability current',s.simplify(u-m*(c-y))==0)
    check('stationary forward equation',s.simplify(s.diff(u,m)+u*s.diff(logp,m)+s.diff(v,y)+v*s.diff(logp,y))==0)
    check('gamma transformation',s.simplify(s.diff(logp-s.log(2*m),m)-2*m*((M**2/(2*D)-1)/m**2-1/(2*D)))==0)
    check('threshold at the origin',s.simplify(s.diff(logp,m).subs(D,M**2)+m/M**2)==0)
    check('negative boundary drift',v.subs({m:0,G:1,M:1})==-1)
    u,r,H=s.symbols('u r H')
    check('action identity',s.expand((H+u+r)**2/4-u*(H+r)-(H-u+r)**2/4)==0)
    return names


def main() -> None:
    m, xi, G, M, x, y = sp.symbols("m xi G M x y", real=True)
    Gp, Mp = sp.symbols("Gp Mp", positive=True)

    # 1. Landau potential exact rational phase transition thresholds (Eq. 1)
    V2 = -(1 - xi) * m**2 / 2 - m**4 / 4 + m**6 / 6
    dV2 = -sp.diff(V2, m)
    # Coexistence V2 = 0, dV2 = 0 for m != 0
    sol2_coex = [s for s in sp.solve([V2, dV2], [m, xi], dict=True) if s[m] != 0]
    assert all(s[xi] == sp.Rational(19, 16) and s[m]**2 == sp.Rational(3, 4) for s in sol2_coex)
    # Saddle-node dV2 = 0, d2V2 = 0 for m != 0
    sol2_sn = [s for s in sp.solve([dV2, sp.diff(dV2, m)], [m, xi], dict=True) if s[m] != 0]
    assert all(s[xi] == sp.Rational(5, 4) and s[m]**2 == sp.Rational(1, 2) for s in sol2_sn)

    V3 = -(1 - xi) * m**2 / 2 - m**3 / 3 + m**4 / 4
    dV3 = -sp.diff(V3, m)
    sol3_coex = [s for s in sp.solve([V3, dV3], [m, xi], dict=True) if s[m] != 0]
    assert len(sol3_coex) == 1 and sol3_coex[0][xi] == sp.Rational(11, 9) and sol3_coex[0][m] == sp.Rational(2, 3)
    sol3_sn = [s for s in sp.solve([dV3, sp.diff(dV3, m)], [m, xi], dict=True) if s[m] != 0]
    assert len(sol3_sn) == 1 and sol3_sn[0][xi] == sp.Rational(5, 4) and sol3_sn[0][m] == sp.Rational(1, 2)

    # 2. Jacobians, traces, determinants, Hopf transversality & universal First Lyapunov Coefficients
    f1 = (1 - xi) * m - m**3
    f2 = (1 - xi) * m + m**3 - m**5
    f3 = (1 - xi) * m + m**2 - m**3
    g_fb = Gp * (m**2 - Mp**2)

    J1 = sp.Matrix([f1, g_fb]).jacobian([m, xi]).subs({m: Mp, xi: 1 - Mp**2})
    assert sp.simplify(J1.trace() - (-2 * Mp**2)) == 0
    assert sp.simplify(J1.det() - (2 * Gp * Mp**2)) == 0
    D1 = sp.simplify(J1.trace()**2 - 4 * J1.det())
    assert sp.simplify(D1 - 4 * Mp**2 * (Mp**2 - 2 * Gp)) == 0

    J2 = sp.Matrix([f2, g_fb]).jacobian([m, xi]).subs({m: Mp, xi: 1 + Mp**2 - Mp**4})
    tr2 = sp.simplify(J2.trace())
    det2 = sp.simplify(J2.det())
    assert sp.simplify(tr2 - 2 * Mp**2 * (1 - 2 * Mp**2)) == 0
    assert sp.simplify(det2 - 2 * Gp * Mp**2) == 0
    Mc2 = sp.sqrt(2) / 2
    assert sp.simplify(tr2.subs(Mp, Mc2)) == 0
    trans2 = sp.simplify(sp.diff(tr2, Mp).subs(Mp, Mc2))
    assert sp.simplify(trans2 - (-2 * sp.sqrt(2))) == 0

    # First Lyapunov coefficient for Model 2 at M = sqrt(2)/2
    om2 = sp.sqrt(Gp)
    F2_nf = sp.expand(f2.subs({m: Mc2 + x, xi: sp.Rational(5, 4) + sp.sqrt(2 * Gp) * y}) + om2 * y)
    G2_nf = sp.expand(g_fb.subs({m: Mc2 + x, Mp: Mc2}) / sp.sqrt(2 * Gp) - om2 * x)
    a2 = first_lyapunov(F2_nf, G2_nf, x, y, om2)
    assert a2 == -1

    # Model 3 at E+ and E-
    J3p = sp.Matrix([f3, g_fb]).jacobian([m, xi]).subs({m: Mp, xi: 1 + Mp - Mp**2})
    tr3p = sp.simplify(J3p.trace())
    det3p = sp.simplify(J3p.det())
    assert sp.simplify(tr3p - Mp * (1 - 2 * Mp)) == 0
    assert sp.simplify(det3p - 2 * Gp * Mp**2) == 0
    Mc3 = sp.Rational(1, 2)
    assert sp.simplify(tr3p.subs(Mp, Mc3)) == 0
    assert sp.simplify(sp.diff(tr3p, Mp).subs(Mp, Mc3)) == -1

    om3 = sp.sqrt(2 * Gp) / 2
    F3_nf = sp.expand(f3.subs({m: Mc3 + x, xi: sp.Rational(5, 4) + sp.sqrt(2 * Gp) * y}) + om3 * y)
    G3_nf = sp.expand(g_fb.subs({m: Mc3 + x, Mp: Mc3}) / sp.sqrt(2 * Gp) - om3 * x)
    a3 = first_lyapunov(F3_nf, G3_nf, x, y, om3)
    assert a3 == sp.Rational(-1, 8)

    J3m = sp.Matrix([f3, g_fb]).jacobian([m, xi]).subs({m: -Mp, xi: 1 - Mp - Mp**2})
    assert sp.simplify(J3m.trace() - (-Mp * (1 + 2 * Mp))) == 0
    assert sp.simplify(J3m.det() - 2 * Gp * Mp**2) == 0

    # 3. Errata audit: G-dependent spiral-node boundary & Model 3 positivity bound
    D2 = sp.simplify(tr2**2 - 4 * det2)
    D3p = sp.simplify(tr3p**2 - 4 * det3p)
    assert sp.solve(D2.subs(Mp, 1), Gp) == [sp.Rational(1, 2)]
    assert sp.solve(D3p.subs(Mp, 1), Gp) == [sp.Rational(1, 8)]
    # At paper's simulation value G = 0.05 = 1/20
    assert D2.subs({Mp: 1, Gp: sp.Rational(1, 20)}) == sp.Rational(18, 5)
    assert D2.subs({Mp: sp.Rational(9, 10), Gp: sp.Rational(1, 20)}) > 0
    assert D3p.subs({Mp: 1, Gp: sp.Rational(1, 20)}) == sp.Rational(3, 5)
    assert D3p.subs({Mp: sp.Rational(9, 10), Gp: sp.Rational(1, 20)}) > 0

    # Exact Model 3 E+ positivity root = golden ratio phi = (1 + sqrt(5))/2
    phi = (1 + sp.sqrt(5)) / 2
    assert sp.simplify((1 + Mp - Mp**2).subs(Mp, phi)) == 0
    assert (1 + sp.Rational(3, 2) - sp.Rational(3, 2)**2) == sp.Rational(1, 4) > 0

    payload = {
        "problem_id": "self-regulated-symmetry-breaking-stem-03390e25050815",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "exact_rational_landau_first_order_thresholds",
                "model2_xi_c1_exact": "19/16 (1.1875 vs paper's 1.18)",
                "model3_xi_c2_exact": "11/9 (1.2222... vs paper's 1.22)",
                "saddle_node_xi_c3_exact": "5/4 (1.25)",
                "ok": True,
            },
            {
                "name": "universal_supercritical_hopf_lyapunov_coefficients",
                "model2_Mc": "sqrt(2)/2",
                "model2_first_lyapunov_a2": int(a2),
                "model3_Mc": "1/2",
                "model3_first_lyapunov_a3": str(a3),
                "ok": True,
            },
            {
                "name": "published_stability_and_positivity_errata_audit",
                "model2_M1_boundary_G": "1/2 (at G=0.05, D2(1)=18/5 > 0, already node)",
                "model3_M1_boundary_G": "1/8 (at G=0.05, D3(1)=3/5 > 0, already node)",
                "model3_Eplus_positivity_bound": "(1 + sqrt(5))/2 ~= 1.618 (not 1.272)",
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
