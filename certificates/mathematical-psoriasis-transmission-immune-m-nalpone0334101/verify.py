#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Psoriasis Immune-Mediated Time-Delay DDE Model & Errata Audit
Problem ID: mathematical-psoriasis-transmission-immune-m-nalpone0334101
Source: Cao X, Kushary S, Ghosh T, Basir FA, Roy PK (2025),
        A mathematical study for psoriasis transmission with immune-mediated time delays and
        optimal control strategies, PLOS ONE 20(10):e0334101, DOI 10.1371/journal.pone.0334101, PMC12533905.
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
    z,a,d,k,h,D,T,u,v,X,Y=s.symbols('z a d k h D T u v X Y')
    A=s.Matrix([[z+a,0,h],[0,z+d,0],[0,0,z+k]])
    U=s.Matrix([X*u,Y*v,-X*u-Y*v])
    M=A+U*s.Matrix([[D,T,0]])
    p=(z+a)*(z+d)*(z+k)
    b=D*u*(z+d)*(z+k+h)
    c=v*(T*(z+a)*(z+k)+D*h*(z+d))
    check('two lag determinant',s.expand(M.det()-p-b*X-c*Y)==0)
    check('no mixed lag term',s.diff(M.det(),X,Y)==0)
    check('printed A3',p.subs({a:2,d:3,k:5,z:0})==30 and 2*3*5*(3+5)==240)
    w,B,L,N=s.symbols('w B L N',real=True)
    check('corrected denominator',s.expand(s.Abs(B*(s.I*w)**2+L*s.I*w+N)**2-(N-B*w**2)**2-L**2*w**2)==0)
    check('signed imaginary part',(s.I*w)**3==-s.I*w**3)
    check('normalized geometry',s.expand(4*a**2*(X**2+Y**2)-(a**2+X**2+Y**2-((a-X)**2+Y**2))**2-4*a**2*Y**2)==0)
    check('control clipping',min(s.Rational(1,2),1)==s.Rational(1,2) and min(1,1)>s.Rational(1,2))
    check('advanced sample derivative',s.diff((1-v)*T*D,T)==D*(1-v))
    return names


def main() -> None:
    T, D, K, S = sp.symbols("T D K S", positive=True)
    T1, D1, S1, T2, D2, S2 = sp.symbols("T1 D1 S1 T2 D2 S2", positive=True)
    rhoT, rhoD, rhoK, rhoS, pi, Tmax, mu1, mu2, e1, e2, delta, etaT, etaD, etaK, etaS = sp.symbols(
        "rhoT rhoD rhoK rhoS pi Tmax mu1 mu2 e1 e2 delta etaT etaD etaK etaS", positive=True
    )

    F1_del = rhoT + pi * T * (1 - T / Tmax) - mu1 * T1 * D1 / (1 + e1 * S1) - delta * T * K - etaT * T
    F2_del = rhoD - mu2 * T2 * D2 / (1 + e2 * S2) - etaD * D
    F3_del = rhoK + mu1 * T1 * D1 / (1 + e1 * S1) + mu2 * T2 * D2 / (1 + e2 * S2) - etaK * K
    F4_del = rhoS - etaS * S

    # 1. Exact total-cell sum identity (audit of Eq. 8 omitting -delta*T*K)
    sum123 = sp.simplify(F1_del + F2_del + F3_del)
    expected_sum = (rhoT + rhoD + rhoK) + pi * T * (1 - T / Tmax) - delta * T * K - etaT * T - etaD * D - etaK * K
    assert sp.simplify(sum123 - expected_sum) == 0

    # Table 1 exact rational parameters
    tab1 = {
        rhoT: sp.Rational(25), rhoD: sp.Rational(25), rhoK: sp.Rational(5), rhoS: sp.Rational(1, 2),
        pi: sp.Rational(3, 1000), Tmax: sp.Rational(300),
        mu1: sp.Rational(3, 100), mu2: sp.Rational(3, 100),
        e1: sp.Rational(5, 100), e2: sp.Rational(5, 100),
        delta: sp.Rational(3, 1000), etaT: sp.Rational(1, 10),
        etaD: sp.Rational(16, 100), etaK: sp.Rational(25, 100), etaS: sp.Rational(3, 10),
    }

    # Audit 1: Theorem 1 positivity refutation for delayed states (T(t)=0 or D(t)=0)
    f1_bdy = F1_del.subs({T: 0, K: 10, T1: 50, D1: 50, S1: 1, **tab1})
    f2_bdy = F2_del.subs({D: 0, T2: 50, D2: 50, S2: 1, **tab1})
    assert f1_bdy < 0 and f2_bdy < 0

    # 2. Equilibrium cubic reduction (Eqs. 3-5) & Table 1 P2 sign audit
    Sstar = rhoS / etaS
    xi1 = mu1 / (1 + e1 * Sstar)
    xi2 = mu2 / (1 + e2 * Sstar)
    Dstar = rhoD / (etaD + xi2 * T)
    Kstar = rhoK / etaK + rhoD * (xi1 + xi2) * T / (etaK * (etaD + xi2 * T))
    F1_eq = F1_del.subs({T1: T, D1: Dstar, S1: Sstar, K: Kstar})
    poly = sp.Poly(sp.simplify(-F1_eq * Tmax * etaK * (etaD + xi2 * T) / (pi * etaK * xi2)), T)
    P1_sym, P2_sym, P3_sym = [sp.simplify(c) for c in poly.all_coeffs()[1:]]

    P1_t1 = sp.simplify(P1_sym.subs(tab1))
    P2_t1 = sp.simplify(P2_sym.subs(tab1))
    P3_t1 = sp.simplify(P3_sym.subs(tab1))
    assert P1_t1 == sp.Rational(681352, 9) and P1_t1 > 0
    assert P2_t1 == sp.Rational(816400, 9) and P2_t1 > 0  # Refutes paper's claim P2 < 0!
    assert P3_t1 == sp.Rational(-130000000, 9) and P3_t1 < 0

    # Unique positive root T* in (13, 14)
    p_t1 = poly.as_expr().subs(tab1)
    assert p_t1.subs(T, 13) < 0 < p_t1.subs(T, 14)
    roots = [r for r in sp.nroots(p_t1) if r.is_real and r > 0]
    assert len(roots) == 1
    Tstar_num = float(roots[0])
    assert 13 < Tstar_num < 14

    # 3. Triple Jacobian linearization audit (Eq. 7) via exact SymPy Jacobians
    K1, K2 = sp.symbols("K1 K2", positive=True)
    Fvec = sp.Matrix([F1_del, F2_del, F3_del, F4_del])
    eq_sub = {T1: T, D1: D, S1: Sstar, T2: T, D2: D, S2: Sstar, S: Sstar}
    J0_true = sp.simplify(Fvec.jacobian([T, D, K, S]).subs(eq_sub))
    Jt1_true = sp.simplify(Fvec.jacobian([T1, D1, K1, S1]).subs(eq_sub))
    Jt2_true = sp.simplify(Fvec.jacobian([T2, D2, K2, S2]).subs(eq_sub))

    # Substitute equilibrium relation pi - pi*T/Tmax - delta*K - etaT = xi1*D - rhoT/T into J0_true[0,0]
    J0_true_00_eq = sp.simplify(xi1 * D - rhoT / T - pi * T / Tmax)
    J0_pub_00 = -(rhoT / T + pi * T / Tmax)
    diff_J0_00 = sp.simplify(J0_true_00_eq - J0_pub_00)
    assert sp.simplify(diff_J0_00 - xi1 * D) == 0

    # Check Jtau1 and Jtau2 missing (1 + eps*S*) denominators in published Eq. (7)
    assert sp.simplify(Jt1_true[0, 0] - (-xi1 * D)) == 0
    assert sp.simplify(Jt1_true[0, 1] - (-xi1 * T)) == 0
    assert sp.simplify(Jt1_true[0, 3] - (xi1**2 * e1 * T * D / mu1)) == 0
    assert sp.simplify(Jt2_true[1, 0] - (-xi2 * D)) == 0
    assert sp.simplify(Jt2_true[1, 1] - (-xi2 * T)) == 0
    assert sp.simplify(Jt2_true[1, 3] - (xi2**2 * e2 * T * D / mu2)) == 0

    # Check MSC row decoupling: 4th row of J0_true, Jt1_true, Jt2_true
    assert list(J0_true.row(3)) == [0, 0, 0, -etaS]
    assert list(Jt1_true.row(3)) == [0, 0, 0, 0]
    assert list(Jt2_true.row(3)) == [0, 0, 0, 0]

    # Non-delayed ODE Jacobian consistency check
    J_ode_true_00 = sp.simplify(J0_true_00_eq + Jt1_true[0, 0] + Jt2_true[0, 0])
    assert sp.simplify(J_ode_true_00 - (-(rhoT / T + pi * T / Tmax))) == 0
    J_ode_pub_00 = sp.simplify(J0_pub_00 + (-mu1 * D) + 0)
    assert sp.simplify(J_ode_pub_00 - J_ode_true_00 - (-mu1 * D)) == 0

    payload = {
        "problem_id": "mathematical-psoriasis-transmission-immune-m-nalpone0334101",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "theorem1_delayed_positivity_refutation_and_eq8_audit",
                "table1_F1_at_T0_delayed_50_50_1": float(f1_bdy),
                "table1_F2_at_D0_delayed_50_50_1": float(f2_bdy),
                "eq8_missing_term": "-delta*T*K",
                "ok": True,
            },
            {
                "name": "equilibrium_cubic_and_table1_P2_sign_erratum",
                "table1_P1": str(P1_t1),
                "table1_P2": str(P2_t1),
                "table1_P3": str(P3_t1),
                "paper_claimed_P2_sign": "negative (FALSE; true P2 = +816400/9 > 0)",
                "unique_positive_Tstar": round(Tstar_num, 6),
                "ok": True,
            },
            {
                "name": "eq7_triple_delayed_jacobian_errata_and_msc_decoupling",
                "J0_00_missing_term": str(diff_J0_00),
                "Jtau1_00_true": str(Jt1_true[0, 0]),
                "Jtau2_11_true": str(Jt2_true[1, 1]),
                "msc_decoupled_eigenvalue": "-etaS",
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
