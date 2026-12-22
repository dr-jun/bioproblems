"""Independent mathematical checks. 0712.0545, Sections 2–6, Eqs. 1, 4, 12 and Discussion, existing H1–H3."""
import hashlib
import json
from pathlib import Path
import sympy as s
from sympy import Rational as Q

checks = []
def check(label, condition):
    if not bool(condition):
        raise ArithmeticError(label)
    checks.append(dict(name=label, ok=True))

def same(label, lhs, rhs):
    check(label, s.simplify(lhs-rhs) == 0)

z, t, a, b, g, h, r, u, v, K, B, k = s.symbols('z t a b g h r u v K B k', positive=True)
f=u**2/(K**2+u**2+v**2)-u
same('intracellular slope',s.diff(f,u),2*u*(K**2+v**2)/(K**2+u**2+v**2)**2-1)
same('signal coupling',s.diff(f,v),-2*v*u**2/(K**2+u**2+v**2)**2)
same('Hill slope',s.diff(u**B/(k**B+u**B),u),B*k**B*u**(B-1)/(k**B+u**B)**2)
M=s.Matrix([[a/t,0,-b/t],[0,g/t,-h/t],[u,v,-r]])
P=(t*z-a)*(t*z-g)*(z+r)+b*u*(t*z-g)+h*v*(t*z-a)
same('two-cluster collective characteristic polynomial', (z*s.eye(3)-M).det()*t**2,P)
same('identical slopes recover transverse mode',P.subs(g,a),(t*z-a)*((t*z-a)*(z+r)+b*u+h*v))
same('synchronous imaginary crossing',((t*z-a)*(z+r)+b*u).subs({a:t*r,z:s.I*h}),b*u-t*(h**2+r**2))
x=s.symbols('x')
F=x**2/(Q(1,100)+x**2+Q(4,25))-x+Q(1,25)
f0=s.together(F).as_numer_denom()[0]
check('three distinct benchmark roots in the invariant interval',s.Poly(f0,x).count_roots(Q(1,25),Q(26,25))==3)

import sympy as sp


def main() -> None:
    # 1. Benchmark single-cell bistability (Eq. 1: K_u=0.1, A_u=0.04, tau=10, v=0.4)
    u = sp.Symbol("u", real=True)
    Ku, Au, tau, v_bench = sp.Rational(1, 10), sp.Rational(1, 25), sp.Integer(10), sp.Rational(2, 5)
    f_bench = (u**2 / (Ku**2 + v_bench**2 + u**2) - u + Au) / tau
    vals = [float(f_bench.subs(u, x)) for x in [sp.Rational(1, 20), sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(9, 10)]]
    assert vals[0] > 0 and vals[1] < 0 and vals[2] > 0 and vals[3] < 0

    # 2. Model II exact N1 = -A*N + B and simplified A(v)
    c2, u1b, u2b, Kvb, N, N1, v = sp.symbols("c2 u1b u2b Kvb N N1 v", positive=True)
    h1 = u1b / (Kvb + u1b)
    h2 = u2b / (Kvb + u2b)
    A_m2 = sp.simplify(h2 / (h1 - h2))
    A_m2_text = sp.simplify((u2b / Kvb + u2b / u1b) / (1 - u2b / u1b))
    assert sp.simplify(A_m2 - A_m2_text) == 0
    B_m2 = v / (c2 * (h1 - h2))
    sig_m2 = c2 * (N1 * h1 + (N - N1) * h2)
    assert sp.simplify(sig_m2.subs(N1, -A_m2 * N + B_m2) - v) == 0

    # 3. Model III exact N1/N = A_tilde + B_tilde/N and beta -> infinity limit
    cv1, cv2 = sp.symbols("cv1 cv2", positive=True)
    A_t = 1 / (1 + ((cv1 * u1b - cv2 * Kvb * v) / (cv2 * Kvb * v - cv1 * u2b)) * ((Kvb + u2b) / (Kvb + u1b)))
    B_t = v / (cv1 * (h1 - h2) + cv2 * Kvb * v * (1 / (Kvb + u2b) - 1 / (Kvb + u1b)))
    g3 = cv1 * (N1 * h1 + (N - N1) * h2) - cv2 * v * (N1 * (1 - h1) + (N - N1) * (1 - h2)) - v
    assert sp.simplify(g3.subs(N1, N * (A_t + B_t / N))) == 0
    # Infinite-Hill limit (u2 < Kv < u1 => u2b/Kvb -> 0, Kvb/u1b -> 0)
    eps1, eps2 = sp.symbols("eps1 eps2", positive=True)
    A_t_scaled = sp.simplify(A_t.subs(u2b, eps2 * Kvb).subs(Kvb, eps1 * u1b))
    A_inf = sp.simplify(A_t_scaled.subs({eps1: 0, eps2: 0}))
    assert sp.simplify(A_inf - v / (cv1 / cv2 + v)) == 0

    # 4. Furusawa-Kaneko medium nutrient balance (Eq. 22)
    Denv, D, V, S, xbar, X = sp.symbols("Denv D V S xbar X", positive=True)
    X_sol = (xbar + (V * Denv / D) * (S / N)) / (1 + (V * Denv / D) * (1 / N))
    assert sp.simplify(Denv * (S - X_sol) - (D / V) * N * (X_sol - xbar)) == 0
    assert sp.simplify((X_sol - xbar) - (S - xbar) / (1 + (D / (V * Denv)) * N)) == 0

    payload = {
        "problem_id": "regulative-differentiation-bifurcation-interac-07120545",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "single_cell_feedback_bistability_sign_changes",
                "benchmark_f_values": [round(x, 6) for x in vals],
                "ok": True,
            },
            {
                "name": "model_ii_size_regulation_slope_identity",
                "A_simplified": "((u2/Kv)^beta + (u2/u1)^beta) / (1 - (u2/u1)^beta)",
                "ok": True,
            },
            {
                "name": "model_iii_proportion_preservation_and_beta_inf_limit",
                "A_inf": "v / (cv1/cv2 + v)",
                "ok": True,
            },
            {
                "name": "fk_medium_nutrient_convex_combination_and_decay",
                "distance_to_cluster_mean": "|S - xbar| / (1 + (D/(V*Denv))*N)",
                "ok": True,
            },
        ],
    }
    payload["checks"].extend(checks)
    payload["source_sha256"] = "a7d2521ba5679a94053fccd1f8f51285a75ff2588648dc18fb9d4e08c7661fc7"
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
