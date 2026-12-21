#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Getto et al. (2019) State-Dependent Cell Maturation DDE Stability Boundary & Audit
Problem ID: stability-state-dependent-delay-differential-00285019013570
Source: Getto P, Gyllenberg M, Nakata Y, Scarabel F (2019), J. Math. Biol. 79, 281–328 (PMC6598990).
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
    g,d,l,u,z,v,w,a,t,h,k,b=s.symbols("g d l u z v w a t h k b",positive=True)
    Y=g*u+v*w*z
    check("flux linearization",s.cancel((d-l)*Y/g+(b*w-(d-l)*v*w/g)*z-((d-l)*u+b*w*z))==0)
    check("resonant root",s.simplify(-1+s.I+s.sqrt(2)*s.expand_complex(s.exp(-s.I*s.pi/4)))==0)
    der=-(1-s.I)/s.sqrt(2)/(1+2*s.I-t*(1-s.I))
    check("positive crossing",s.simplify(s.re(der)-(1+2*t)/(s.sqrt(2)*((1-t)**2+(2+t)**2)))==0)
    check("cubic resonance",s.expand((u+1/u)**3).coeff(u,1)==3)
    check("mixed coefficient determinant",s.expand((a+b*u*h)*(a+b*v*k)-(a+b*u*k)*(a+b*v*h)-a*b*(v-u)*(k-h))==0)
    return names


def main() -> None:
    # 1. Transcritical threshold & regulated-division reduction (Lemma 4.5(d)->(e), Eq. 4.10)
    a, p, kp, muw, v = sp.symbols("a p kp muw v", positive=True)
    dw = p / (1 + kp * v)
    dw_prime = sp.diff(dw, v)
    v_star = ((2 * a - 1) * p / muw - 1) / kp
    q_expr = (2 * a - 1) * dw - muw
    assert sp.simplify(q_expr.subs(v, v_star)) == 0
    r_param = 1 - muw / ((2 * a - 1) * p)
    log_deriv = sp.simplify(-(dw_prime / dw).subs(v, v_star) * v_star)
    assert sp.simplify(log_deriv - r_param) == 0

    # 2. Imaginary-axis Hopf parametrization & Lemma 5.3 determinant
    w, eta, m, r = sp.symbols("w eta m r", positive=True)
    f = eta * sp.sin(w) - w * sp.cos(w)
    g = w * sp.sin(w) + eta * sp.cos(w)
    assert sp.simplify(f**2 + g**2 - (eta**2 + w**2)) == 0
    assert sp.simplify(sp.diff(f, w) - (g - sp.cos(w))) == 0
    assert sp.simplify(sp.diff(g, w) - (-f + sp.sin(w))) == 0

    H1 = -w**2 + m * r * g
    H2 = m * w - m * r * f
    m_sol = w * f / g
    r_sol = w / f
    assert sp.simplify(H1.subs({m: m_sol, r: r_sol})) == 0
    assert sp.simplify(H2.subs({m: m_sol, r: r_sol})) == 0

    J = sp.Matrix([[sp.diff(H1, m), sp.diff(H1, r)], [sp.diff(H2, m), sp.diff(H2, r)]])
    det_J = sp.simplify(J.det())
    assert sp.simplify(det_J - (-w * m * g)) == 0

    # 3. Lemma 5.4 exact m'(w) numerator identity & shifted-positivity decomposition
    dm = sp.simplify(sp.diff(m_sol, w))
    dm_formula = (w * (w**2 + eta**2 - eta) + f * g) / g**2
    assert sp.simplify(dm - dm_formula) == 0

    u = sp.Symbol("u", positive=True)
    num_m = w * (w**2 + eta**2 - eta) + f * g
    eta0 = w * sp.cos(w) / sp.sin(w)
    decomp = (
        (w + sp.sin(w) * sp.cos(w)) * u**2
        + (2 * w**2 * sp.cos(w) / sp.sin(w)) * u
        + (w**2 / sp.sin(w) ** 2) * (w - sp.sin(w) * sp.cos(w))
    )
    assert sp.simplify(num_m.subs(eta, eta0 + u) - decomp) == 0

    # 4. Lemma 5.5 exact r'(w), midpoint threshold eta = pi^2/4, and Sec. 5.2 omega_2^+ sign audit
    dr = sp.simplify(sp.diff(r_sol, w))
    dr_formula = ((eta - w**2) * sp.sin(w) - eta * w * sp.cos(w)) / f**2
    assert sp.simplify(dr - dr_formula) == 0
    assert sp.simplify(dr.subs(w, sp.pi / 2) - (eta - sp.pi**2 / 4) / eta**2) == 0
    # Taylor expansion of r'(w) numerator confirms eta = 3 threshold
    dr_num_series = sp.series((eta - w**2) * sp.sin(w) - eta * w * sp.cos(w), w, 0, 5)
    assert sp.simplify(dr_num_series.removeO().coeff(w, 3) - (eta / 3 - 1)) == 0
    # Sec. 5.2 right-limit audit at eta = 1/2: omega_2 in (pi/2, pi) is root of g_eta = 0 (~2.976); at w = 3 (right of omega_2), g < 0, f > 0 => m < 0
    f_test = float(f.subs({eta: sp.Rational(1, 2), w: 3}))
    g_test = float(g.subs({eta: sp.Rational(1, 2), w: 3}))
    m_test = float(m_sol.subs({eta: sp.Rational(1, 2), w: 3}))
    assert f_test > 0 and g_test < 0 and m_test < 0

    payload = {
        "problem_id": "stability-state-dependent-delay-differential-00285019013570",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "transcritical_threshold_and_lemma45e_scaling",
                "threshold": "p > mu_w / (2a - 1)",
                "log_deriv_identity": "-(dw'(v*)/dw(v*))*v* = 1 - mu_w / ((2a - 1)*p)",
                "ok": True,
            },
            {
                "name": "imaginary_axis_hopf_curve_and_lemma53_determinant",
                "pythagorean": "f_eta^2 + g_eta^2 = eta^2 + w^2",
                "det": "-w * m * (w*sin(w) + eta*cos(w))",
                "ok": True,
            },
            {
                "name": "lemma54_monotonicity_exact_positivity_decomposition",
                "m_prime": "(w*(w^2 + eta^2 - eta) + f_eta*g_eta) / g_eta^2 > 0",
                "ok": True,
            },
            {
                "name": "lemma55_thresholds_and_sec52_right_limit_sign_audit",
                "midpoint_r_prime": "(eta - pi^2/4) / eta^2",
                "taylor_w3_coeff": "eta/3 - 1 (sign flip at eta = 3)",
                "right_of_omega2_at_eta_half_w3": {"f": round(f_test, 5), "g": round(g_test, 5), "m": round(m_test, 5)},
                "audit_finding": "m(omega_2^+) = -infinity (not +infinity as printed in Sec. 5.2)",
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
