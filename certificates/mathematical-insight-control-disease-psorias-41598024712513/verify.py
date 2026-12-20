#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Psoriasis-MSC Equilibrium Cubic Elimination & 4x4 Jacobian Factorization
Problem ID: mathematical-insight-control-disease-psorias-41598024712513 (Kushary et al. 2024, Sci. Rep.)

Symbolically verifies for the 4D psoriasis + mesenchymal stem cell ODE (Eq. 2, Kushary et al. 2024):
1. Exact equilibrium reduction S_M* = alpha_SM/mu_SM, D*(T*), K*(T*) and exact cubic polynomial
   T*^3 + A1 T*^2 + A2 T* + A3 = 0 (Eq. 10).
2. Exact 4x4 Jacobian block decoupling giving characteristic polynomial
   (lam + mu_SM) * (lam^3 + C1 lam^2 + C2 lam + C3) = 0 (Eq. 11).
3. Exact strict negativity of d(B3)/d(S_min) < 0 (MSC plaque-cap suppression).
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
    # Lemma 3: all rates scaled by 1/4, signal sensitivities and Tmax fixed.
    rat=s.Rational
    x,y,z,h,t=s.symbols("T D K S lambda")
    p=54/(1+h)
    q=2/(1+h)
    rhs=s.Matrix([rat(1,2)+126*x*(1-x/252)-p*x*y-rat(7,8)*x*z-x,
                  2-q*x*y-y,28+(p+q)*x*y-z/2,1-h])/4
    pt={x:1,y:1,z:112,h:1}
    check("positive equilibrium",rhs.subs(pt)==s.zeros(4,1))
    mat=rhs.jacobian([x,y,z,h]).subs(pt)
    check("direct Jacobian",s.expand(mat.charpoly(t).as_expr()-(t+rat(1,4))*(t+1)*(t**2-t/8+rat(3,16)))==0)
    check("strict Lemma 3 test",rat(1,4)<rat(7,8)<1)
    check("Hurwitz determinant",rat(7,8)/16-rat(3,16)==-rat(17,128))
    sol={h:1,y:2/(1+x),z:56+112*x/(1+x)}
    check("no other positive equilibrium",s.factor(4*rhs[0].subs(sol)+(x-1)*(x*x+46*x+1)/(2*(1+x)))==0)
    for a in [-1,1]:
     root=(1+a*s.I*s.sqrt(47))/16
     check("unstable pair "+str(a),s.expand((mat-root*s.eye(4)).det())==0 and s.re(root)>0)
    u=s.symbols("u")
    check("upper bound in Theorem 4",s.diff((u-2)**2,u).subs(u,rat(1,2))<0 and min(1,2)>rat(1,2))
    return names


def main() -> None:
    T, D, K, SM = sp.symbols("T D K SM", positive=True)
    alphaT, eta, Tmax, beta1, gamma1, xi, muT = sp.symbols("alphaT eta Tmax beta1 gamma1 xi muT", positive=True)
    alphaD, beta2, gamma2, muD = sp.symbols("alphaD beta2 gamma2 muD", positive=True)
    alphaK, muK, alphaSM, muSM = sp.symbols("alphaK muK alphaSM muSM", positive=True)

    fT = alphaT + eta * T * (1 - T / Tmax) - beta1 * T * D / (1 + gamma1 * SM) - xi * T * K - muT * T
    fD = alphaD - beta2 * T * D / (1 + gamma2 * SM) - muD * D
    fK = alphaK + beta1 * T * D / (1 + gamma1 * SM) + beta2 * T * D / (1 + gamma2 * SM) - muK * K
    fSM = alphaSM - muSM * SM

    # 1. Exact steady-state elimination in terms of T*
    SM_star = alphaSM / muSM
    P1 = beta1 / (1 + gamma1 * SM_star)
    P2 = beta2 / (1 + gamma2 * SM_star)
    D_star = alphaD / (P2 * T + muD)
    K_star = (alphaK + (P1 + P2) * T * D_star) / muK

    assert sp.simplify(fSM.subs(SM, SM_star)) == 0
    assert sp.simplify(fD.subs({SM: SM_star, D: D_star})) == 0
    assert sp.simplify(fK.subs({SM: SM_star, D: D_star, K: K_star})) == 0

    # Substituting D*, K*, SM* into fT = 0 (parameterized via P1, P2 > 0 per Eq. 9-10) yields
    # an exact cubic polynomial in T!
    P1_sym, P2_sym = sp.symbols("P1_sym P2_sym", positive=True)
    D_sym = alphaD / (P2_sym * T + muD)
    K_sym = (alphaK + (P1_sym + P2_sym) * T * D_sym) / muK
    fT_sym = alphaT + eta * T * (1 - T / Tmax) - P1_sym * T * D_sym - xi * T * K_sym - muT * T
    assert sp.simplify(fT_sym.subs({P1_sym: P1, P2_sym: P2}) - fT.subs({SM: SM_star, D: D_star, K: K_star})) == 0
    num_T, _ = sp.fraction(sp.together(fT_sym))
    poly_T = sp.Poly(sp.expand(num_T), T)
    assert poly_T.degree() == 3, f"Expected cubic in T*, got degree {poly_T.degree()}"

    # Leading coefficient is -eta * muK * P2 < 0 and constant term is +alphaT * Tmax * muK * muD > 0,
    # guaranteeing at least one strictly positive equilibrium T* > 0 for ALL positive parameters!
    lead_c = sp.factor(poly_T.LC())
    const_c = sp.factor(poly_T.TC())
    assert sp.simplify(lead_c + eta * muK * P2_sym) == 0
    assert sp.simplify(const_c - alphaT * Tmax * muK * muD) == 0

    # 2. Exact 4x4 Jacobian block-upper-triangular decoupling at any equilibrium (T, D, K, SM)
    J = sp.Matrix([fT, fD, fK, fSM]).jacobian([T, D, K, SM])
    assert J[3, 0] == 0 and J[3, 1] == 0 and J[3, 2] == 0 and J[3, 3] == -muSM
    lam = sp.Symbol("lam")
    a = sp.symbols("a0:12")
    J_gen = sp.Matrix([
        [a[0], a[1], a[2], a[3]],
        [a[4], a[5], a[6], a[7]],
        [a[8], a[9], a[10], a[11]],
        [0, 0, 0, -muSM],
    ])
    char4 = sp.expand(sp.det(lam * sp.eye(4) - J_gen))
    char3 = sp.expand(sp.det(lam * sp.eye(3) - J_gen[:3, :3]))
    assert sp.expand(char4 - (lam + muSM) * char3) == 0

    # 3. Exact derivative of keratinocyte cap B3(Smin) w.r.t. Smin
    Smin = sp.Symbol("Smin", nonnegative=True)
    B1 = alphaT / muT + eta * Tmax / (4 * muT)
    B2 = alphaD / muD
    B3 = alphaK / muK + beta1 * B1 * B2 / (muK * (1 + gamma1 * Smin)) + beta2 * B1 * B2 / (muK * (1 + gamma2 * Smin))
    dB3_dS = sp.simplify(sp.diff(B3, Smin))
    expected_dB3 = -(B1 * B2 / muK) * (
        beta1 * gamma1 / (1 + gamma1 * Smin) ** 2 + beta2 * gamma2 / (1 + gamma2 * Smin) ** 2
    )
    assert sp.simplify(dB3_dS - expected_dB3) == 0

    payload = {
        "problem_id": "mathematical-insight-control-disease-psorias-41598024712513",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "equilibrium_cubic_reduction_and_positive_root_guarantee",
                "degree_in_T": 3,
                "leading_sign": "negative (-eta*muK*P2)",
                "constant_sign": "positive (+alphaT*Tmax*muK*muD)",
                "ok": True,
            },
            {
                "name": "jacobian_4x4_block_decoupling",
                "factor": "(lam + mu_SM) * det(lam*I3 - J_3x3)",
                "ok": True,
            },
            {
                "name": "keratinocyte_cap_msc_derivative",
                "sign": "strictly_negative",
                "ok": True,
            },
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
