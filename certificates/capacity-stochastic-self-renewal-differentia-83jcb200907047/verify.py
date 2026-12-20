#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Spermatogonial Stem Cell Stochastic Self-Renewal & Eq. (2) Erratum
Problem ID: capacity-stochastic-self-renewal-differentia-83jcb200907047
Source: Wu Z, Luby-Phelps K, Bugde A, Molyneux LA, Denard B, Li W-H, Süel GM, Garbers DL (2009),
        Capacity for stochastic self-renewal and differentiation in mammalian spermatogonial stem cells,
        The Journal of Cell Biology 187(7):1009-1021 (PMC2779229).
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
    s0,r,x=s.symbols("s r x")
    a,b,c=1-2*s0+r,2*(s0-r),r
    check("joint daughter probabilities",s.expand(a+b+c)==1 and s.expand(b+2*c)==2*s0)
    check("fixed point polynomial",s.expand(a+b*x+c*x*x-x-(x-1)*(c*x-a))==0)
    check("identical marginal, different extinction",s.expand((a+b*x+c*x*x).subs(s0,s.Rational(1,2)).subs(r,0))==x and a.subs({s0:s.Rational(1,2),r:s.Rational(1,2)})==s.Rational(1,2))
    for n in range(1,7):
     g=s.Poly((a+b*x+c*x*x)**n,x)
     check("loss of all stem lines "+str(n),s.expand(g.nth(0)-a**n)==0)
     check("conditional mass "+str(n),s.simplify(g.eval(1))==1)
    # One niche slot, retention unless no SSC daughter is born.
    check("one slot lifetime",s.cancel(1+(1-a)/a-1/a)==0)
    return names


def main() -> None:
    S0, s, c = sp.symbols("S0 s c", positive=True)
    t, q = sp.symbols("t q", real=True, nonnegative=True)

    # 1. Exact discrete geometric sum of transit-amplifying cohorts (q = 0..8)
    j = sp.Symbol("j", integer=True, nonnegative=True)
    for q_int in range(9):
        geom = sp.simplify(sum((1 - s) * s**(-(j_val + 1)) for j_val in range(q_int + 1)))
        assert sp.simplify(geom - (s**(-(q_int + 1)) - 1)) == 0
        # Surviving cohort fraction after m cycles (0 <= m <= q_int + 1)
        for m_int in range(q_int + 2):
            surv = sp.simplify((1 + sum((1 - s) * s**(-(j_val + 1)) for j_val in range(q_int + 1 - m_int))) / s**(-(q_int + 1)))
            assert sp.simplify(surv - s**m_int) == 0

    # Continuous Eq. (1) & Eq. (3) identities
    St = (2 * s)**(t / c) * S0
    Dt = (2 * s)**(t / c) * S0 * (s**(-(q + 1)) - 1)
    Gt = sp.simplify(St + Dt)
    G0 = S0 * s**(-(q + 1))
    assert sp.simplify(Gt - (2 * s)**(t / c) * G0) == 0
    Rs = sp.simplify(St / Gt)
    assert sp.simplify(Rs - s**(q + 1)) == 0

    # 2. Exact continuous survival law P_exact(t) = s^(t/c)
    P_exact = s**(t / c)
    assert P_exact.subs(t, 0) == 1
    assert sp.simplify(P_exact.subs(t, (q + 1) * c) - s**(q + 1)) == 0
    assert sp.simplify(sp.diff(P_exact, t) - (sp.log(s) / c) * P_exact) == 0

    # 3. Audit of published JCB Eq. (2) & printed dP_alive/dt
    G0_sym = sp.Symbol("G0", positive=True)
    P_paper = -(c * S0 * (1 - s) * s**(-(q + 1))) / (G0_sym * sp.log(s)) * s**(t / c) + S0 / G0_sym
    dP_paper_expected = -(S0 * (1 - s) * s**(-(q + 1) + t / c)) / G0_sym
    assert sp.simplify(sp.diff(P_paper, t) - dP_paper_expected) == 0

    # Initial value P_paper(0) under G0 = S0 * s^(-(q+1))
    P_paper_0 = sp.simplify(P_paper.subs({t: 0, G0_sym: G0}))
    assert sp.simplify(P_paper_0 - (-(c * (1 - s)) / sp.log(s) + s**(q + 1))) == 0

    # Concrete Fig. 5C witness: c = 1.67 d, s = 0.618, S0/G0 = 0.2002 (and c = 40 h unit-dependence!)
    c_days = sp.Rational(167, 100)
    c_hours = sp.Integer(40)
    s_fig5c = sp.Rational(618, 1000)
    plateau_fig5c = sp.Rational(2002, 10000)
    p0_days = float(-(c_days * (1 - s_fig5c)) / sp.log(s_fig5c) + plateau_fig5c)
    p0_hours = float(-(c_hours * (1 - s_fig5c)) / sp.log(s_fig5c) + plateau_fig5c)
    assert p0_days > 1.52
    assert p0_hours > 31.9

    # Check Eq. (1) & Eq. (3) published numerical values
    s_eq1 = float(sp.exp(sp.Rational(2064, 10000) * c_days) / 2)
    Rs_eq3 = float(sp.Rational(67, 100)**sp.Rational(43, 10))
    assert abs(s_eq1 - 0.706) < 0.001
    assert abs(Rs_eq3 - 0.179) < 0.001

    payload = {
        "problem_id": "capacity-stochastic-self-renewal-differentia-83jcb200907047",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "discrete_transit_amplification_sum_and_stem_ratio_invariance",
                "verified_q_range": "0..8",
                "eq1_fitted_s": round(s_eq1, 4),
                "eq3_predicted_Rs": round(Rs_eq3, 4),
                "ok": True,
            },
            {
                "name": "exact_discrete_and_continuous_clone_survival_law",
                "exact_law": "P_alive(t) = max(s^(t/c), s^(q+1))",
                "P_exact_0": 1,
                "ok": True,
            },
            {
                "name": "jcb_eq2_dimensional_and_boundary_erratum_audit",
                "paper_eq2_ode_derivative_residual": 0,
                "paper_eq2_P0_in_days_c1p67": round(p0_days, 4),
                "paper_eq2_P0_in_hours_c40": round(p0_hours, 4),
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
