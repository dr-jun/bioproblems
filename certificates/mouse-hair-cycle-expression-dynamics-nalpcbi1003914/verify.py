#!/usr/bin/env python3
"""
Tier L2 Symbolic Certificate: Mouse Hair Cycle Coupled Mesenchymal-Epithelial Phase Oscillators
Problem ID: mouse-hair-cycle-expression-dynamics-nalpcbi1003914
Source: Tasseff R, Bheda-Malge A, DiColandrea T, Bascom CC, Isfort RJ, Gelinas R (2014),
        Mouse Hair Cycle Expression Dynamics Modeled as Coupled Mesenchymal and Epithelial
        Oscillators, PLoS Computational Biology 10(11):e1003914 (PMC4222602).
"""
import hashlib
import json
from pathlib import Path
import sympy as sp


def main() -> dict:
    p, rp, rm, gam, Q, lam = sp.symbols("p r_p r_m gamma Q lambda", positive=True)
    q = 1 - p
    R = p * rp - q * rm

    # 1. Exact out-of-phase steady-state inversion (Eqs. 3 & 12)
    dr_p = -2 * gam * rp + R * (1 - rp**2)
    dr_m = -2 * gam * rm + Q * R * (1 - rm**2)
    sol = sp.solve([sp.Eq(dr_p, 0), sp.Eq(dr_m, 0)], [gam, Q], dict=True)[0]
    gam_inv = R * (1 - rp**2) / (2 * rp)
    Q_inv = rm * (1 - rp**2) / (rp * (1 - rm**2))
    assert sp.simplify(sol[gam] - gam_inv) == 0
    assert sp.simplify(sol[Q] - Q_inv) == 0

    # 2. Incoherent-state Jacobian eigenvalues & critical threshold p_c
    J0 = sp.Matrix([[p - 2 * gam, 1 - p], [-Q * p, -Q * (1 - p) - 2 * gam]])
    char_J0 = sp.factor((lam * sp.eye(2) - J0).det())
    expected_char = (lam + 2 * gam) * (lam - ((1 + Q) * p - (Q + 2 * gam)))
    assert sp.simplify(char_J0 - expected_char) == 0

    p_c = (Q + 2 * gam) / (1 + Q)
    p_minus_pc = sp.factor((p - p_c).subs({gam: gam_inv, Q: Q_inv}))
    expected_diff = (p * rp**3 * (1 - rm**2) - q * rm**3 * (1 - rp**2)) / ((rp + rm) * (1 - rp * rm))
    assert sp.simplify(p_minus_pc - expected_diff) == 0

    # 3. Exact 2x2 Jacobian trace & determinant at synchronized out-of-phase equilibrium (r_p, r_m)
    x, y = sp.symbols("x y", real=True)
    f_x = -2 * gam * x + (p * x - q * y) * (1 - x**2)
    f_y = -2 * gam * y + Q * (p * x - q * y) * (1 - y**2)
    J_sync = sp.Matrix([[sp.diff(f_x, x), sp.diff(f_x, y)],
                        [sp.diff(f_y, x), sp.diff(f_y, y)]]).subs({x: rp, y: rm, gam: gam_inv, Q: Q_inv})
    tr_expected = -R * ((1 - rp**2 * rm**2) + rp**2 * (1 - rm**2) + rm**2 * (1 - rp**2)) / (rp * (1 - rm**2))
    det_expected = 2 * (1 - rp**2) * R * (p * rp**3 * (1 + rm**2) - q * rm**3 * (1 + rp**2)) / (rp**2 * (1 - rm**2))
    assert sp.simplify(J_sync.trace() - tr_expected) == 0
    assert sp.simplify(J_sync.det() - det_expected) == 0

    # 4. Mouse hair cycle cluster counts witness (Cluster 1: 1452, Cluster 2: 2536, N = 3988)
    p_cfg1 = sp.Rational(2536, 3988)
    p_cfg2 = sp.Rational(1452, 3988)
    r_c2 = sp.Rational(97, 100)
    r_c1 = sp.Rational(95, 100)
    gam_cfg1 = gam_inv.subs({p: p_cfg1, rp: r_c2, rm: r_c1})
    gam_cfg2 = gam_inv.subs({p: p_cfg2, rp: r_c1, rm: r_c2})
    Q_cfg1 = Q_inv.subs({rp: r_c2, rm: r_c1})
    pc_cfg1 = p_c.subs({gam: gam_cfg1, Q: Q_cfg1})
    tr_cfg1 = tr_expected.subs({p: p_cfg1, rp: r_c2, rm: r_c1})
    det_cfg1 = det_expected.subs({p: p_cfg1, rp: r_c2, rm: r_c1})
    assert gam_cfg1 > 0 and gam_cfg2 < 0
    assert pc_cfg1 < p_cfg1
    assert tr_cfg1 < 0 and det_cfg1 > 0

    # 5. Coupling-ratio convention audit: prose K+ = -Q K- vs Eq. (3)/(12) K- = -Q K+
    assert Q_cfg1 != 1
    assert sp.simplify((Q_inv - 1) - (rm - rp) * (1 + rp * rm) / (rp * (1 - rm**2))) == 0

    payload = {
        "problem_id": "mouse-hair-cycle-expression-dynamics-nalpcbi1003914",
        "tier": "L2-certified",
        "tool": f"sympy-{sp.__version__}",
        "verified": True,
        "checks": [
            {
                "name": "out_of_phase_parameter_inversion_and_realizability_threshold",
                "config1_p_2536_over_3988_gamma": round(float(gam_cfg1), 6),
                "config2_p_1452_over_3988_gamma": round(float(gam_cfg2), 6),
                "ok": True,
            },
            {
                "name": "incoherent_eigenvalues_and_pc_threshold",
                "config1_Q": round(float(Q_cfg1), 6),
                "config1_pc": round(float(pc_cfg1), 6),
                "config1_p": round(float(p_cfg1), 6),
                "ok": True,
            },
            {
                "name": "routh_hurwitz_sync_stability_and_coupling_convention_audit",
                "config1_trace_J": round(float(tr_cfg1), 6),
                "config1_det_J": round(float(det_cfg1), 6),
                "prose_vs_eq12_convention_agrees_iff": "Q = 1 (r_p = r_m)",
                "ok": True,
            },
        ],
    }
    return payload

# PMC4222602, Eqs. 2–3 and 12, Limitations, sparse delayed extension in registered question
import sympy as sy
import json, hashlib
from pathlib import Path
R = sy.Rational
checks = []
def verify(label, test, result):
    if not test:
        raise AssertionError(label)
    checks.append(dict(name=label, ok=True, result=str(result)))

A,B,t,z,x,y,w,b,d=sy.symbols('A B t z x y w b d',real=True)
P=sy.Matrix([[z+A,-A*sy.exp(-z*t)],[-B*sy.exp(-z*t),z+B]])
verify('two delayed nodes neutral factor',P.det().subs(z,0)==0 and sy.simplify(sy.diff(P.det(),z).subs(z,0)-A-B-2*t*A*B)==0,P.det())
res=w*x**2+(1-w)*y**2-(w*x+(1-w)*y)**2
verify('finite measure second harmonic defect',sy.expand(res-w*(1-w)*(x-y)**2)==0,'second moment need not equal square')
verify('lift degree unchanged by periodic response',sy.trigsimp((x+2*sy.pi+A*sy.sin(x+2*sy.pi))-(x+A*sy.sin(x))-2*sy.pi)==0,2*sy.pi)

payload = main()
payload["checks"].extend(checks)
payload["source_sha256"] = "558f3276ceff570bb76ed50fa1bee905949d1dbf3e525f6084e8658590c361b5"
payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
Path(__file__).with_name("certificate.json").write_text(json.dumps(payload, indent=2)+"\n")
