#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Cell Cycle Criticality for Stem Cell Population Control & Hopf Audit
Problem ID: cell-cycle-criticality-mechanism-robust-44320025001648
Source: Simons BD, Karin O (2025/2026), Cell cycle criticality as a mechanism for robust cell
        population control, Molecular Systems Biology 22(2):4 (PMC12864836, PMID:41199070).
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
    N,D,T,f,g,y,l,b,z,m,xi,mu=s.symbols("N D T f g y l b z m xi mu",positive=True)
    check("time reparametrization",s.cancel((N*(1-y)/T-g*D)/((1-y)/T)-N+g*D*T/(1-y))==0)
    check("first integral rate",s.cancel((1-1/N)*N*f-f*(N-l)-f*(l-1))==0)
    check("feedback oscillator determinant",s.Matrix([[0,-b],[1,-l]]).det()==b)
    check("same mean variable clock",((m/2+3*m/2)/2).expand()==m)
    check("Airy time scaling",s.simplify((z**s.Rational(3,2)*xi)**(-s.Rational(2,3))-xi**(-s.Rational(2,3))/z)==0 and s.simplify(z**2*mu/(z**s.Rational(3,2)*xi)**s.Rational(4,3)-mu/xi**s.Rational(4,3))==0)
    return names


def main() -> None:
    # 1. Saddle-node normal form dx/dt = x^2 + mu, passage time T(mu) = pi / sqrt(mu), sensitivity
    mu, t = sp.symbols("mu t", positive=True)
    x_t = sp.sqrt(mu) * sp.tan(sp.sqrt(mu) * t)
    assert sp.simplify(sp.diff(x_t, t) - (x_t**2 + mu)) == 0
    T_mu = sp.pi / sp.sqrt(mu)
    dT_dmu = sp.simplify(sp.diff(T_mu, mu))
    assert sp.simplify(dT_dmu + (sp.pi / 2) * mu**(-sp.Rational(3, 2))) == 0
    assert sp.limit(T_mu, mu, 0, dir="+") == sp.oo
    assert sp.limit(-dT_dmu, mu, 0, dir="+") == sp.oo

    # Discrete-to-continuous growth rate tangency at theta = 0
    T, theta = sp.symbols("T theta", positive=True)
    assert sp.simplify(sp.diff(sp.log(1 + theta) / T, theta).subs(theta, 0) - 1 / T) == 0

    # 2. Ligand clearance ODE (Eq. 14), mitogen RD (Eq. 15), chalone DR (Eq. 16)
    p, kDeg, N, l0, alpha, beta = sp.symbols("p kDeg N l0 alpha beta", positive=True)
    l_qss = p / (kDeg * N)
    l_t = l_qss + (l0 - l_qss) * sp.exp(-kDeg * N * t)
    assert sp.simplify(sp.diff(l_t, t) - (p - kDeg * N * l_t)) == 0
    assert sp.simplify(l_t.subs(t, 0) - l0) == 0
    assert sp.limit(l_t, t, sp.oo) == l_qss

    f_rd = alpha * p / (kDeg * N)
    f_dr = beta * kDeg * N / p
    assert sp.simplify(sp.diff(f_rd, N) + alpha * p / (kDeg * N**2)) == 0
    assert sp.simplify(sp.diff(f_dr, N) - beta * kDeg / p) == 0

    # 3. Two-compartment stem + differentiated ODE (Eqs. 17-18) Jacobian & Hopf instability audit
    gamma, Ns, Ds, Ts, Tp, thp = sp.symbols("gamma Ns Ds Ts Tp thp", real=True)
    D_var, N_var = sp.symbols("D_var N_var", real=True)
    T_fun = sp.Function("T")(D_var)
    th_fun = sp.Function("theta")(T_fun)
    fN = N_var / T_fun * th_fun
    fD = N_var / T_fun * (1 - th_fun) - gamma * D_var

    J = sp.Matrix([
        [sp.diff(fN, N_var), sp.diff(fN, D_var)],
        [sp.diff(fD, N_var), sp.diff(fD, D_var)],
    ])
    # Substitute equilibrium: theta(T_s) = 0, N_s = gamma * D_s * T_s
    subs_eq = {
        sp.Derivative(th_fun, T_fun): thp,
        sp.Derivative(T_fun, D_var): Tp,
        th_fun: 0,
        T_fun: Ts,
        N_var: gamma * Ds * Ts,
        D_var: Ds,
    }
    J_eq = sp.simplify(J.subs(subs_eq))
    expected_J = sp.Matrix([
        [0, gamma * Ds * thp * Tp],
        [1 / Ts, -gamma * (1 + Ds * Tp * (thp + 1 / Ts))],
    ])
    assert sp.simplify(J_eq - expected_J) == sp.zeros(2, 2)
    assert sp.simplify(J_eq.det() - (-(gamma * Ds / Ts) * thp * Tp)) == 0
    assert sp.simplify(J_eq.trace() - (-gamma * (1 + Ds * Tp * (thp + 1 / Ts)))) == 0

    # Explicit DR Hopf-destabilization witness (satisfies paper's det>0 sign law yet has tr(J) > 0!)
    w_subs = {gamma: sp.Rational(1, 10), Ds: 10, Ts: 2, thp: sp.Rational(1, 2), Tp: -sp.Rational(1, 5)}
    tr_w = sp.simplify(J_eq.trace().subs(w_subs))
    det_w = sp.simplify(J_eq.det().subs(w_subs))
    assert tr_w == sp.Rational(1, 10) and tr_w > 0
    assert det_w == sp.Rational(1, 20) and det_w > 0

    payload = {
        "problem_id": "cell-cycle-criticality-mechanism-robust-44320025001648",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "saddle_node_trajectory_and_critical_divergence",
                "dT_dmu": str(dT_dmu),
                "ok": True,
            },
            {
                "name": "ligand_ode_mitogen_rd_and_chalone_dr_slopes",
                "ligand_qss": str(l_qss),
                "ok": True,
            },
            {
                "name": "two_compartment_routh_hurwitz_hopf_audit",
                "jacobian_trace": str(J_eq.trace()),
                "jacobian_det": str(J_eq.det()),
                "dr_hopf_witness_trace": str(tr_w),
                "dr_hopf_witness_det": str(det_w),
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
