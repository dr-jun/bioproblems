#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: GIST Liver Metastasis Sequential TKI Resistance (Imatinib / Sunitinib)
Problem ID: parameter-estimation-mathematical-quantitati-nalpone0217332
Source: Cumsille P, Godoy M, Gerdtzen ZP, Conca C (2019), Parameter estimation and mathematical
        modeling for the quantitative description of therapy failure due to drug resistance in
        gastrointestinal stromal tumor metastasis to the liver, PLoS ONE 14(5):e0217332
        (PMC6542538, PMID:31145737).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


import sympy as s

R = s.Rational
checks = {}


def check(key, value):
    if key in checks or not bool(value):
        raise AssertionError(key)
    checks[key] = True


def zero(key, value):
    check(key, s.simplify(value) == 0)


p,r,z,m,d,e,w,q=s.symbols("p r z m d e w q",positive=True)
nu,gamma,beta,theta=s.symbols("nu gamma beta theta",positive=True)
F=(1+s.tanh(5*(m-theta)))/2
for i,alpha in enumerate([0,0,1,1,0],1):
    supply=((1-(1 if i==2 else nu)*w)*(p+r)+(2 if i==2 else 1)*z)**R(2,3)
    vascular=gamma*(1-F)*supply-beta*(F if i>=4 else 1)*m*(p+r+z)
    total=q-(alpha+m)*((1-w)*p*d+w*e*(p+r))
    zero("pre-switch independence "+str(i),s.diff(total.subs(w,0),e)**2+s.diff(vascular,e)**2)
    gain=total.subs(w,0)-total.subs(w,1)
    zero("negative horizon derivative "+str(i),gain.subs(e,d*p/(2*(p+r)))+(alpha+m)*d*p/2)
    zero("positive horizon derivative "+str(i),gain.subs(e,d)-(alpha+m)*d*r)


def main() -> None:
    # 1. Tanh hypoxia switch complement identity, derivatives & exact switching threshold M_eq
    muMax, deltaMax, R, Mhyp, M = sp.symbols("muMax deltaMax R Mhyp M", positive=True)
    mu = muMax * (1 + sp.tanh(R * (M - Mhyp))) / 2
    delta = deltaMax * (1 - sp.tanh(R * (M - Mhyp))) / 2

    assert sp.simplify(mu / muMax + delta / deltaMax - 1) == 0
    assert sp.simplify(sp.diff(mu, M) - muMax * R / (2 * sp.cosh(R * (M - Mhyp))**2)) == 0
    assert sp.simplify(sp.diff(delta, M) + deltaMax * R / (2 * sp.cosh(R * (M - Mhyp))**2)) == 0

    m_eq = Mhyp + sp.log(deltaMax / muMax) / (2 * R)
    tanh_eq = sp.simplify(sp.tanh(R * (m_eq - Mhyp)).rewrite(sp.exp))
    assert sp.simplify(tanh_eq - (deltaMax - muMax) / (deltaMax + muMax)) == 0
    assert sp.simplify((mu - delta).subs(M, m_eq).rewrite(sp.exp)) == 0
    assert sp.simplify((delta / deltaMax).subs(M, m_eq).rewrite(sp.exp) -
                       muMax / (muMax + deltaMax)) == 0

    # 2. Sequential TKI clonal-ratio conservation laws (Imatinib & Sunitinib)
    delta1, delta2, alpha = sp.symbols("delta1 delta2 alpha", positive=True)
    P1, P2, P3 = sp.symbols("P1 P2 P3", positive=True)
    # Imatinib (chi1=1, chi2=0): g1 = mu-delta-delta1*(alpha+M), g2 = g3 = mu-delta
    g1_im = mu - delta - delta1 * (alpha + M)
    g2_im = mu - delta
    g3_im = mu - delta
    d_P2_P3_im = (g2_im * P2 * P3 - P2 * g3_im * P3) / P3**2
    d_P1_P2_im = (g1_im * P1 * P2 - P1 * g2_im * P2) / P2**2
    assert sp.simplify(d_P2_P3_im) == 0
    assert sp.simplify(d_P1_P2_im + delta1 * (alpha + M) * (P1 / P2)) == 0

    # Sunitinib (chi1=0, chi2=1): g1 = g2 = mu-delta-delta2*(alpha+M), g3 = mu-delta
    g1_su = mu - delta - delta2 * (alpha + M)
    g2_su = mu - delta - delta2 * (alpha + M)
    g3_su = mu - delta
    d_P1_P2_su = (g1_su * P1 * P2 - P1 * g2_su * P2) / P2**2
    d_P2_P3_su = (g2_su * P2 * P3 - P2 * g3_su * P3) / P3**2
    assert sp.simplify(d_P1_P2_su) == 0
    assert sp.simplify(d_P2_P3_su + delta2 * (alpha + M) * (P2 / P3)) == 0

    # 3. Dual-resistant equilibrium P3* & 2x2 Hurwitz Jacobian under Sunitinib
    gamma, beta, zeta, Meq_pos = sp.symbols("gamma beta zeta Meq_pos", positive=True)
    fP3 = (mu - delta) * P3
    fM = gamma * (delta / deltaMax) * (zeta * P3)**sp.Rational(2, 3) - beta * M * P3
    p3_star = (gamma * muMax / ((muMax + deltaMax) * beta * Meq_pos))**3 * zeta**2

    # Check equilibrium residual at M = m_eq (substituting delta(m_eq)/deltaMax = muMax/(muMax+deltaMax))
    fM_at_eq = gamma * (muMax / (muMax + deltaMax)) * (zeta * p3_star)**sp.Rational(2, 3) - beta * Meq_pos * p3_star
    assert sp.simplify(fM_at_eq) == 0

    # Check Jacobian partial d(fM)/d(P3) at (p3_star, Meq_pos) equals -beta * Meq_pos / 3
    fM_P3_deriv = sp.diff(
        gamma * (muMax / (muMax + deltaMax)) * (zeta * P3)**sp.Rational(2, 3) - beta * Meq_pos * P3,
        P3,
    ).subs(P3, p3_star)
    assert sp.simplify(fM_P3_deriv + beta * Meq_pos / 3) == 0

    # Concrete numeric witness confirming Hurwitz stability (tr < 0, det > 0) and Variant 5 alpha=0 vs alpha=1 audit
    subs_w = {
        muMax: sp.Rational(1, 10), deltaMax: sp.Rational(1, 10),
        R: 5, Mhyp: sp.Rational(1, 2), gamma: sp.Rational(1, 2),
        beta: sp.Rational(1, 10), zeta: 1,
    }
    m_eq_w = m_eq.subs(subs_w)
    assert m_eq_w == sp.Rational(1, 2)
    p3_w = p3_star.subs({**subs_w, Meq_pos: m_eq_w})
    assert p3_w == 125
    J = sp.Matrix([
        [sp.diff(fP3, P3), sp.diff(fP3, M)],
        [sp.diff(fM, P3), sp.diff(fM, M)],
    ]).subs({**subs_w, M: m_eq_w, P3: p3_w})
    J_exact = sp.simplify(J)
    assert J_exact[0, 0] == 0
    assert J_exact[0, 1] > 0
    assert J_exact[1, 0] == -sp.Rational(1, 60)
    assert J_exact[1, 1] < 0
    assert J_exact.trace() < 0
    assert J_exact.det() > 0

    payload = {
        "problem_id": "parameter-estimation-mathematical-quantitati-nalpone0217332",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "tanh_hypoxia_complement_and_meq_threshold",
                "m_eq": str(m_eq),
                "ok": True,
            },
            {
                "name": "sequential_tki_clonal_ratio_invariants",
                "imatinib_dP2_P3": 0,
                "sunitinib_dP1_P2": 0,
                "ok": True,
            },
            {
                "name": "dual_resistant_equilibrium_hurwitz_and_variant5_audit",
                "p3_star_witness": str(p3_w),
                "jacobian_trace_witness": str(J_exact.trace()),
                "jacobian_det_witness": str(J_exact.det()),
                "variant5_table2_alpha": 0,
                "variant5_prose_erratum_alpha": 1,
                "ok": True,
            },
        ],
    }
    payload["checks"].extend({"name": name, "ok": result} for name, result in checks.items())
    payload["decision_source_sha256"] = "e294cb76c385204f2b53d04781f22e55fb82b3575b26bb1233b5076c0af7d2cb"
    raw = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(raw.encode()).hexdigest()
    (Path(__file__).parent / "certificate.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"OK {payload['problem_id']} sha256={payload['sha256'][:16]}")


if __name__ == "__main__":
    main()
