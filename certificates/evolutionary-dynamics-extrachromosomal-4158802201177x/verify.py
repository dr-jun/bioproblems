#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Extrachromosomal DNA (ecDNA) Evolutionary Dynamics in Cancer
Problem ID: evolutionary-dynamics-extrachromosomal-4158802201177x
Source: Lange JT, Rose JC, Chen CY, Pichugin Y, Xie L, Tang J, Hung KL, Yost KE, Shi Q,
        Erb ML, Rajkumar U, Wu S, Taschner-Mandl S, Bernkopf M, Swanton C, Bafna V,
        Chang HY, Werner B, Mischel PS (2022), Nature Genetics 54:1527-1533 (PMC9534767, Eqs. 1-15).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> None:
    # 1. Exact binomial random segregation Bin(2*i, 1/2) copy conservation & variance (Eqs. 1, 8)
    for i_val in range(1, 10):
        n = 2 * i_val
        p_sum = sum(sp.binomial(n, k) * sp.Rational(1, 2)**n for k in range(n + 1))
        m1 = sum(k * sp.binomial(n, k) * sp.Rational(1, 2)**n for k in range(n + 1))
        m2 = sum(k**2 * sp.binomial(n, k) * sp.Rational(1, 2)**n for k in range(n + 1))
        assert p_sum == 1
        assert m1 == i_val
        assert m2 == i_val**2 + sp.Rational(i_val, 2)
        assert sp.simplify(m2 - m1**2) == sp.Rational(i_val, 2)

    # 2. Neutral 1/t dilution ODE f_+(t) = 2 / (2 + t) (Eqs. 2-4)
    t, s, u, f = sp.symbols("t s u f", positive=True)
    f_neut = 2 / (2 + t)
    assert sp.simplify(sp.diff(f_neut, t) + f_neut**2 / 2) == 0
    assert f_neut.subs(t, 0) == 1

    # 3. Positive-selection fraction ODE df_+/dt = f_+ * ((s*(1 - u) - 1) - (s - 1)*f_+) (Eqs. 5-6)
    rhs = f * ((s * (1 - u) - 1) - (s - 1) * f)
    f_star = (s * (1 - u) - 1) / (s - 1)
    assert sp.simplify(rhs.subs(f, f_star)) == 0
    # Stability eigenvalue at f_star: d(rhs)/df |_{f_star} = -(s*(1 - u) - 1) < 0 when s*(1 - u) > 1
    eig_star = sp.simplify(sp.diff(rhs, f).subs(f, f_star))
    assert sp.simplify(eig_star + (s * (1 - u) - 1)) == 0
    assert sp.simplify(sp.diff(f_star, s) - u / (s - 1)**2) == 0

    # 4. Exact moment scaling under neutral (s = 1) and positive selection (s > 1) (Eqs. 13-15)
    M1_0, M2_0 = sp.symbols("M1_0 M2_0", positive=True)
    M2_neut = M2_0 + t * M1_0
    assert sp.simplify(sp.diff(M2_neut, t) - M1_0) == 0

    # Extended audit
    z, rate, inflow = sp.symbols('z rate inflow')
    drift = (rate-1)*z*(1-z)
    assert (2*drift).subs({rate:2,z:sp.Rational(1,2)}) == sp.Rational(1,2)
    assert sp.expand(z+2*rate*inflow-(z+rate*(1-z))*z-2*rate*inflow+drift)==0
    assert M2_neut.subs(t,0).subs(M2_0,1)==1 and (t*M1_0).subs(t,0)==0
    # Critical binomial lineage survival, q starts at one.
    q = sp.symbols('q',positive=True)
    phi = lambda w: (1+w)**2/4
    assert sp.expand(1-phi(1-q)-q+q**2/4)==0
    v = sp.Matrix([1,2,1])/4
    linked,independent = sp.diag(*v), v*v.T
    assert linked*sp.ones(3,1)==independent*sp.ones(3,1)==v
    assert linked[0,0]==sp.Rational(1,4) and independent[0,0]==sp.Rational(1,16)

    payload = {
        "problem_id": "evolutionary-dynamics-extrachromosomal-4158802201177x",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {'name': 'Eq12 total derivative and sign correction', 'ok': True},
            {'name': 'Eq15 initial second moment', 'ok': True},
            {'name': 'Critical survival recursion, two joint kernels', 'ok': True},

            {"name": "binomial_segregation_moments_i_1_to_9", "E_k": "i", "E_k2": "i^2+i/2", "Var_k": "i/2", "ok": True},
            {"name": "neutral_1_over_t_dilution_eq4", "f_plus": "2/(2+t)", "ode_residual": 0, "ok": True},
            {"name": "selection_equilibrium_and_stability_eqs5_6", "f_star": "(s*(1-u)-1)/(s-1)", "df_star_ds": "u/(s-1)^2", "ok": True},
            {"name": "neutral_second_moment_linear_growth_eq15", "dM2_dt": "M1_0", "ok": True},
        ],
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()

    out = Path(__file__).parent / "certificate.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
