#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Optimal Control of Combination Drug Regimens for CML
Problem ID: how-mathematically-optimize-drug-regimens-s109280189568y
Source: Moore H (2018), How to mathematically optimize drug regimens using optimal control,
Journal of Pharmacokinetics and Pharmacodynamics 45:127-137 (DOI: 10.1007/s10928-018-9568-y).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    Tn, Te, C = sp.symbols("Tn Te C", positive=True)
    u1, u2 = sp.symbols("u1 u2", real=True)
    l1, l2, l3 = sp.symbols("l1 l2 l3", real=True)
    sn, dn, kn, eta, an, ae, de, ge, rc, Cmax, dc, gc = sp.symbols(
        "sn dn kn eta an ae de ge rc Cmax dc gc", positive=True
    )
    B1, B2, B3, B4 = sp.symbols("B1 B2 B3 B4", positive=True)

    # 1. State equations Eqs. (1)-(3) and Hamiltonian Eq. (5)
    fTn = sn - u2 * dn * Tn - kn * Tn * (C / (C + eta))
    fTe = an * kn * Tn * (C / (C + eta)) + ae * Te * (C / (C + eta)) - u2 * de * Te - ge * C * Te
    fC = (1 - u1) * rc * C * sp.log(Cmax / C) - u2 * dc * C - gc * C * Te
    H = C + (B1 / 2) * u1**2 + (B2 / 2) * u2**2 + l1 * fTn + l2 * fTe + l3 * fC

    # Published adjoint equations Eqs. (7)-(9)
    adj1_pub = l1 * (u2 * dn + kn * C / (C + eta)) - l2 * an * kn * C / (C + eta)
    adj2_pub = l3 * gc * C - l2 * (ae * C / (C + eta) - u2 * de - ge * C)
    adj3_pub = (
        l1 * kn * Tn * eta / (C + eta) ** 2
        - 1
        - l2 * (an * kn * Tn * eta / (C + eta) ** 2 + ae * Te * eta / (C + eta) ** 2 - ge * Te)
        - l3 * ((1 - u1) * rc * (sp.log(Cmax / C) - 1) - u2 * dc - gc * Te)
    )
    assert sp.simplify(-sp.diff(H, Tn) - adj1_pub) == 0
    assert sp.simplify(-sp.diff(H, Te) - adj2_pub) == 0
    assert sp.simplify(-sp.diff(H, C) - adj3_pub) == 0

    # Transversality from Bolza terminal payoff phi = B3*C - B4*Tn (Eq. 4)
    phi = B3 * C - B4 * Tn
    assert sp.diff(phi, Tn) == -B4
    assert sp.diff(phi, Te) == 0
    assert sp.diff(phi, C) == B3

    # 2. Control stationarity Eqs. (10)-(13), Hessian, and quadratic completion
    dH_du1 = sp.diff(H, u1)
    dH_du2 = sp.diff(H, u2)
    assert sp.simplify(dH_du1 - (B1 * u1 - l3 * rc * C * sp.log(Cmax / C))) == 0
    assert sp.simplify(dH_du2 - (B2 * u2 - l1 * dn * Tn - l2 * de * Te - l3 * dc * C)) == 0

    u1_star = (l3 * rc * C * sp.log(Cmax / C)) / B1
    u2_star = (l1 * dn * Tn + l2 * de * Te + l3 * dc * C) / B2
    H_star = H.subs({u1: u1_star, u2: u2_star})
    assert sp.simplify((H - H_star) - ((B1 / 2) * (u1 - u1_star) ** 2 + (B2 / 2) * (u2 - u2_star) ** 2)) == 0

    hess_u = sp.hessian(H, (u1, u2))
    assert hess_u == sp.Matrix([[B1, 0], [0, B2]])

    # Terminal-time switching threshold at (l1, l2, l3) = (-B4, 0, B3)
    u2_tf = sp.simplify(u2_star.subs({l1: -B4, l2: 0, l3: B3}))
    assert sp.simplify(u2_tf - (B3 * dc * C - B4 * dn * Tn) / B2) == 0

    # 3. Autonomous Hamiltonian conservation law along interior extremals (dH/dt = 0)
    du1_dt, du2_dt = sp.symbols("du1_dt du2_dt", real=True)
    dH_dt = (
        sp.diff(H, Tn) * fTn
        + sp.diff(H, Te) * fTe
        + sp.diff(H, C) * fC
        + sp.diff(H, l1) * adj1_pub
        + sp.diff(H, l2) * adj2_pub
        + sp.diff(H, l3) * adj3_pub
        + sp.diff(H, u1) * du1_dt
        + sp.diff(H, u2) * du2_dt
    )
    assert sp.simplify(dH_dt.subs({u1: u1_star, u2: u2_star})) == 0

    # 4. Untreated Gompertz proliferation peak & strict concavity (Eq. 3)
    g = rc * C * sp.log(Cmax / C)
    dg = sp.diff(g, C)
    d2g = sp.simplify(sp.diff(g, C, 2))
    assert sp.simplify(dg - rc * (sp.log(Cmax / C) - 1)) == 0
    assert sp.simplify(d2g - (-rc / C)) == 0
    C_peak = Cmax / sp.E
    assert sp.simplify(dg.subs(C, C_peak)) == 0
    assert sp.simplify(g.subs(C, C_peak) - rc * Cmax / sp.E) == 0

    # Disease-free equilibrium at C -> 0+, u2 > 0
    u2_pos = sp.Symbol("u2_pos", positive=True)
    Tn_r, Te_r = sp.symbols("Tn_r Te_r", real=True)
    dfe = sp.solve(
        [fTn.subs({Tn: Tn_r, Te: Te_r, C: 0, u2: u2_pos}), fTe.subs({Tn: Tn_r, Te: Te_r, C: 0, u2: u2_pos})],
        (Tn_r, Te_r),
        dict=True,
    )
    assert len(dfe) == 1 and dfe[0][Tn_r] == sn / (u2_pos * dn) and dfe[0][Te_r] == 0

    # 5. Example 1 / Discussion AUC vs quadratic toxicity gap witness (linear tapering dose)
    t, tf, a = sp.symbols("t tf a", positive=True)
    # "Hit early, hit hard" linear taper u(t) = 2*a*(1 - t/tf) has exact same AUC = a*tf as constant u_c(t) = a
    u_taper = 2 * a * (1 - t / tf)
    auc_taper = sp.integrate(u_taper, (t, 0, tf))
    quad_taper = sp.integrate(u_taper**2, (t, 0, tf))
    quad_const = sp.integrate(a**2, (t, 0, tf))
    assert sp.simplify(auc_taper - a * tf) == 0
    assert sp.simplify(quad_taper - sp.Rational(4, 3) * quad_const) == 0

    # Table 1 quantitative check: (37.9 - 28.7) / 37.9 = 92/379 ~= 24.27% ("about 25% better")
    t1_rel_gain = (sp.Rational(379, 10) - sp.Rational(287, 10)) / sp.Rational(379, 10)
    assert t1_rel_gain == sp.Rational(92, 379)

    payload = {
        "problem_id": "how-mathematically-optimize-drug-regimens-s109280189568y",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "pontryagin_adjoints_eq7_to_eq9_and_transversality",
                "eq7_err": "0",
                "eq8_err": "0",
                "eq9_err": "0",
                "transversality": "lambda1(tf) = -B4, lambda2(tf) = 0, lambda3(tf) = B3",
                "ok": True,
            },
            {
                "name": "legendre_clebsch_strong_convexity_and_terminal_switching",
                "hessian_u": "diag(B1, B2) > 0",
                "quadratic_completion_exact": True,
                "u2_terminal_threshold": "C(tf) / Tn(tf) > (B4 * dn) / (B3 * dc)",
                "ok": True,
            },
            {
                "name": "autonomous_hamiltonian_conservation_and_gompertz_peak",
                "dH_dt_along_interior_extremal": "0",
                "gompertz_peak": "C_peak = C_max / e, g(C_peak) = r_c * C_max / e, g''(C) = -r_c / C < 0",
                "dfe_at_C_zero": "(Tn*, Te*) = (s_n / (u2 * d_n), 0)",
                "ok": True,
            },
            {
                "name": "auc_vs_quadratic_toxicity_gap_and_table1_check",
                "taper_vs_const_same_auc_quad_ratio": "4/3",
                "table1_constrained_vs_best_fixed_gain": "92/379 (~24.27%)",
                "ok": True,
            },
        ],
    }
    payload["source_sha256"]="9d3db68aafe1d41c91699477a27b80b1d2ecef3f77233cee83061e84d42a5075"
    payload["checks"].extend(check_horizon())
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


def check_horizon():
    s=sp
    checks=[]
    def check(name, value, expected=0):
        difference = s.factor(value - expected)
        if difference != 0:
            raise AssertionError((name, difference))
        checks.append(dict(name=name, result=str(s.factor(value)), ok=True))

    a,b,c,d,e,f,g,t=s.symbols('a b c d e f g t',positive=True)
    F=b*t/(1-a*t)
    L=t*(c*F+e)/(1-d*t)
    G=f*F+g*L
    check('state equality',F-t*(a*F+b))
    check('adjoint equality',L-t*(c*F+d*L+e))
    check('closed gain',G,(f*b*t*(1-d*t)+g*t*(c*b*t+e*(1-a*t)))/((1-a*t)*(1-d*t)))
    check('derivative F',s.diff(F,t),b/(1-a*t)**2)
    check('derivative L',s.diff(L,t),(c*F+e)/(1-d*t)**2+t*c*s.diff(F,t)/(1-d*t))
    check('critical example',G.subs({a:0,d:0,b:1,c:1,e:0,g:1,f:0,t:1}),1)
    check('past critical',G.subs({a:0,d:0,b:1,c:1,e:0,g:1,f:0,t:2}),4)
    return checks


if __name__ == "__main__":
    main()
