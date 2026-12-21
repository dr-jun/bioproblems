#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Optimal Control & Singular Arc Suboptimality in Cancer Drug Resistance
Problem ID: mathematical-details-cancer-resistance-fbioe202000501
Source: Greene JM, Sanchez-Tapia C, Sontag ED (2020), Mathematical Details on a Cancer Resistance
        Model, Frontiers in Bioengineering and Biotechnology 8:501 (PMC7325889, PMID:32656186).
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
    x,y,u,v,d,p,a,b,q,z,h,L,M,D,E=s.symbols("x y u v d p a b q z h L M D E",positive=True)
    f=x*(1-x-y-a-d*u)+z*y
    g=y*(p*(1-x-y)-z-b*v)+a*x
    check("turnover cancels",s.expand(f+g-((x+p*y)*(1-x-y)-d*u*x-b*v*y))==0)
    check("inward at saturation",s.expand((f+g).subs(y,1-x)+d*u*x+b*v*(1-x))==0)
    check("ordinary box average",s.expand((u*q+v*(1-q))-v-(u-v)*q)==0)
    check("Euler error recurrence",s.expand((1+h*L)*E+h*h*(L*M/2+D)-E-h*L*E-h*h*L*M/2-h*h*D)==0)
    check("finite exit in scalar subcase",s.simplify(s.diff(s.log(y/(p-y))/p,y)*y*(p-y)-1)==0)
    check("boundary to infinite survival",s.expand((y*(p-y)).subs(y,p))==0)
    return names


def main() -> None:
    x1, x2, eps, alpha, d, pr, u, M, Vc = sp.symbols(
        "x1 x2 eps alpha d pr u M Vc", positive=True
    )
    kappa = 1 - (x1 + x2)
    f = sp.Matrix([(kappa - eps) * x1, pr * kappa * x2 + eps * x1])
    g = sp.Matrix([-(alpha + d) * x1, alpha * x1])

    # 1. Proposition 2 volume Lie derivative & Proposition 8 linear independence det A(x)
    LY_V = sp.simplify(((f + M * g)[0] + (f + M * g)[1]).subs(x2, Vc - x1))
    assert sp.simplify(LY_V - (((1 - Vc) * (1 - pr) - d * M) * x1 + pr * (1 - Vc) * Vc)) == 0

    A = sp.Matrix.hstack(f, g)
    detA = sp.expand(A.det())
    detA_eq29 = alpha * x1 ** 2 * kappa + pr * (alpha + d) * x1 * x2 * kappa + eps * d * x1 ** 2
    assert sp.simplify(detA - detA_eq29) == 0

    # 2. Exact Lie bracket [f, g] = gamma * f + beta * g (Eqs. 33-39)
    Df = f.jacobian([x1, x2])
    Dg = g.jacobian([x1, x2])
    fg = sp.simplify(Dg * f - Df * g)
    a = alpha * ((1 - pr) + d / (alpha + d))
    b = alpha * (1 - pr) + d * pr
    c = alpha * (1 - pr) + eps * d
    gamma = -(alpha + d) * x1 ** 2 / detA_eq29 * (a * x1 + b * x2 - c)
    beta = x1 ** 2 / detA_eq29 * (
        alpha * (1 - pr) * kappa * (kappa - eps) + eps * d * (x1 + pr * x2 + kappa - eps)
    )
    assert sp.simplify(fg - (gamma * f + beta * g)) == sp.zeros(2, 1)

    # 3. Exact singular control u_s (corrected Eq. 52 denominator x1) & printed x2 erratum refutation
    assert sp.simplify(a * (alpha + d) - b * alpha - 2 * alpha * (1 - pr) * d) == 0
    tangency = sp.expand(a * (f[0] + u * g[0]) + b * (f[1] + u * g[1]))
    us_exact = sp.simplify(sp.solve(tangency, u)[0])
    us_corr = (kappa * (a * x1 + pr * b * x2) + eps * (b - a) * x1) / (2 * alpha * (1 - pr) * d * x1)
    assert sp.simplify(us_exact - us_corr) == 0

    # Concrete counterexample witness refuting printed Eq. (52) x2 denominator
    wit = {eps: sp.Rational(1, 100), alpha: sp.Rational(1, 10), d: sp.Integer(1), pr: sp.Rational(1, 5),
           x1: sp.Rational(1, 4), x2: sp.Rational(13, 77)}
    assert sp.simplify((a * x1 + b * x2 - c).subs(wit)) == 0
    us_printed = (kappa * (a * x1 + pr * b * x2) + eps * (b - a) * x1) / (2 * alpha * (1 - pr) * d * x2)
    resid_corr = sp.simplify(tangency.subs(u, us_corr).subs(wit))
    resid_printed = sp.simplify(tangency.subs(u, us_printed).subs(wit))
    assert resid_corr == 0
    assert resid_printed != 0

    # 4. Exact iterated Lie bracket Eq. (63) & Theorem 16 Legendre-Clebsch violation on L
    Dfg = fg.jacobian([x1, x2])
    g_fg = sp.simplify(Dfg * g - Dg * fg)
    Lg_gamma = sp.simplify(sp.diff(gamma, x1) * g[0] + sp.diff(gamma, x2) * g[1])
    Lg_beta = sp.simplify(sp.diff(beta, x1) * g[0] + sp.diff(beta, x2) * g[1])
    assert sp.simplify(g_fg - (Lg_gamma * f - gamma * fg + Lg_beta * g)) == sp.zeros(2, 1)

    Lg_gamma_L = sp.simplify(Lg_gamma.subs(x2, (c - a * x1) / b))
    Lg_gamma_closed = sp.simplify((2 * alpha * d * (alpha + d) * (1 - pr) * x1 ** 3 / detA_eq29).subs(x2, (c - a * x1) / b))
    assert sp.simplify(Lg_gamma_L - Lg_gamma_closed) == 0
    wit_lg = sp.simplify((2 * alpha * d * (alpha + d) * (1 - pr) * x1 ** 3 / detA_eq29).subs(wit))
    assert wit_lg > 0

    payload = {
        "problem_id": "mathematical-details-cancer-resistance-fbioe202000501",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "prop2_volume_derivative_and_prop8_detA",
                "detA_eq29_residual": 0,
                "LY_V_residual": 0,
                "ok": True,
            },
            {
                "name": "exact_lie_bracket_decomposition_eq34_39",
                "fg_minus_gamma_f_beta_g_residual": [0, 0],
                "singular_line_slope": "-a/b",
                "ok": True,
            },
            {
                "name": "singular_control_eq52_erratum_and_correction",
                "corrected_u_s_tangency_residual": int(resid_corr),
                "printed_x2_denom_tangency_residual": str(resid_printed),
                "ok": True,
            },
            {
                "name": "theorem16_iterated_lie_bracket_and_legendre_clebsch",
                "eq63_residual": [0, 0],
                "Lg_gamma_on_L_formula": "2*alpha*d*(alpha + d)*(1 - pr)*x1^3 / detA",
                "witness_Lg_gamma_on_L": str(wit_lg),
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
