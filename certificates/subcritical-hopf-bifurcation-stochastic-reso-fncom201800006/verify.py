#!/usr/bin/env python3
"""Independent SymPy verification for Fu, Kang & Xie (2018), Front. Comput. Neurosci. 12:6 (PMC5808182).

Verifies:
1. Equilibrium factorization (E01 and quadratic A v^2 + B v + C = 0).
2. 3x3 Jacobian characteristic polynomial at E01, Hurwitz stability window, Hopf thresholds A, B
   (phi_ext = +/- 9*sqrt(7)/10, exact rational frequency omega = 7/50), and transversality.
3. Exact 3D Kuznetsov first Lyapunov coefficient l1 at A and B: proves subcriticality
   (l1(A) ≈ +3.9895 > 0, l1(B) ≈ +7.7734 > 0) and strong asymmetry (l1(B) - l1(A) ≈ +3.7839 > 0).
4. Published-paper bifurcation audit: G, H (phi_ext = +/- 3*sqrt(210)/10 ≈ +/- 4.3474) are
   transcritical bifurcations (not saddle-node), while the true saddle-node fold points of E02/E03
   occur asymmetrically at phi_ext = -3/8 +/- sqrt(17755)/40 (≈ -3.7062, +2.9562).
"""
import hashlib
import json
import os
import sympy as sp


def main():
    v, w, phi, lam = sp.symbols("v w phi lam", real=True)
    a, eps, d, k, alpha, beta, k1, k2, phi_ext = sp.symbols(
        "a eps d k alpha beta k1 k2 phi_ext", real=True
    )

    fv = v * (v - a) * (1 - v) - w + k * (alpha + 3 * beta * phi**2) * v
    fw = eps * (v - d * w)
    fphi = k1 * v - k2 * phi + phi_ext

    # 1. Equilibrium factorization
    eq_v = sp.expand(fv.subs({w: v / d, phi: (k1 * v + phi_ext) / k2}))
    A_c = 3 * k * k1**2 * beta / k2**2 - 1
    B_c = 6 * k * k1 * beta * phi_ext / k2**2 + 1 + a
    C_c = 3 * k * beta * phi_ext**2 / k2**2 - a - 1 / d + k * alpha
    assert sp.simplify(eq_v - v * (A_c * v**2 + B_c * v + C_c)) == 0

    # 2. Characteristic polynomial at E01 = (0, 0, phi_ext / k2)
    J = sp.Matrix([fv, fw, fphi]).jacobian([v, w, phi])
    J_E01 = J.subs({v: 0, w: 0, phi: phi_ext / k2})
    A1 = -a + k * (alpha + 3 * beta * (phi_ext / k2) ** 2)
    cp = sp.simplify((lam * sp.eye(3) - J_E01).det() - (lam + k2) * ((lam - A1) * (lam + eps * d) + eps))
    assert cp == 0
    det_neg_J = sp.simplify((-J_E01).det() - (-eps * d * k2 * C_c))
    assert det_neg_J == 0

    # Paper parameter set
    params = {
        a: sp.Rational(1, 2),
        eps: sp.Rational(1, 50),
        d: sp.Integer(1),
        k: sp.Integer(1),
        alpha: sp.Rational(1, 10),
        beta: sp.Rational(1, 50),
        k1: sp.Rational(1, 2),
        k2: sp.Rational(9, 10),
    }
    hopf_sols = sp.solve(sp.simplify((A1 - eps * d).subs(params)), phi_ext)
    assert set(hopf_sols) == {-9 * sp.sqrt(7) / 10, 9 * sp.sqrt(7) / 10}
    omega_val = sp.sqrt((eps * (1 - eps * d**2)).subs(params))
    assert omega_val == sp.Rational(7, 50)

    # 3. Exact 3D Kuznetsov first Lyapunov coefficient
    om, mu, k1s, k2s, c2, m, q3 = sp.symbols("om mu k1s k2s c2 m q3", positive=True)
    m_real = sp.symbols("m_real", real=True)
    I = sp.I
    A_hopf = sp.Matrix([[mu, -1, 0], [om**2 + mu**2, -mu, 0], [k1s, 0, -k2s]])
    q_vec = sp.Matrix([1, mu - I * om, k1s / (k2s + I * om)])
    p_vec = sp.Matrix([(om + I * mu) / (2 * om), -I / (2 * om), 0])
    assert sp.simplify(A_hopf * q_vec - I * om * q_vec) == sp.zeros(3, 1)
    assert sp.simplify(A_hopf.T * p_vec + I * om * p_vec) == sp.zeros(3, 1)
    assert sp.simplify((p_vec.conjugate().T * q_vec)[0] - 1) == 0

    def B_op(x, y):
        return sp.Matrix([2 * c2 * x[0] * y[0] + m_real * (x[0] * y[2] + x[2] * y[0]), 0, 0])

    def C_op(x, y, z):
        return sp.Matrix(
            [-6 * x[0] * y[0] * z[0] + 2 * q3 * (x[0] * y[2] * z[2] + y[0] * x[2] * z[2] + z[0] * x[2] * y[2]), 0, 0]
        )

    qbar = q_vec.conjugate()
    u0 = A_hopf.inv() * B_op(q_vec, qbar)
    u2 = (2 * I * om * sp.eye(3) - A_hopf).inv() * B_op(q_vec, q_vec)
    G = (p_vec.conjugate().T * C_op(q_vec, q_vec, qbar))[0] - 2 * (p_vec.conjugate().T * B_op(q_vec, u0))[0] + (
        p_vec.conjugate().T * B_op(qbar, u2)
    )[0]
    l1_sym = sp.factor(sp.simplify(sp.re(G) / (2 * om)))

    # Uncoupled limit k1s = 0
    assert sp.simplify(l1_sym.subs(k1s, 0) - (2 * c2**2 * mu - 3 * om**2) / (2 * om**3)) == 0

    sub_base = {
        om: sp.Rational(7, 50),
        mu: sp.Rational(1, 50),
        k1s: sp.Rational(1, 2),
        k2s: sp.Rational(9, 10),
        c2: sp.Rational(3, 2),
        q3: sp.Rational(3, 50),
    }
    l1_A = sp.simplify(l1_sym.subs({**sub_base, m_real: -sp.Rational(3, 25) * sp.sqrt(7)}))
    l1_B = sp.simplify(l1_sym.subs({**sub_base, m_real: sp.Rational(3, 25) * sp.sqrt(7)}))
    expected_A = sp.Rational(19272822129075, 3276877321228) - sp.Rational(564915500, 789989711) * sp.sqrt(7)
    expected_B = sp.Rational(19272822129075, 3276877321228) + sp.Rational(564915500, 789989711) * sp.sqrt(7)
    assert sp.simplify(l1_A - expected_A) == 0
    assert sp.simplify(l1_B - expected_B) == 0
    assert float(sp.N(l1_A)) > 3.989
    assert float(sp.N(l1_B)) > 7.773
    assert float(sp.N(l1_B - l1_A)) > 3.783

    # 4. Transcritical audit for G, H and true asymmetric saddle-node fold points
    A_p = sp.simplify(A_c.subs(params))
    B_p = sp.simplify(B_c.subs(params))
    C_p = sp.simplify(C_c.subs(params))
    tc_sols = sp.solve(C_p, phi_ext)
    assert set(tc_sols) == {-3 * sp.sqrt(210) / 10, 3 * sp.sqrt(210) / 10}
    for s in tc_sols:
        cp_tc = sp.factor((lam * sp.eye(3) - J_E01.subs(params).subs(phi_ext, s)).det())
        assert sp.simplify(cp_tc - lam * (lam + sp.Rational(9, 10)) * (lam - sp.Rational(49, 50))) == 0
        assert sp.simplify(sp.diff(C_p, phi_ext).subs(phi_ext, s)) != 0
        assert sp.simplify(B_p.subs(phi_ext, s)) != 0

    disc_p = sp.simplify(B_p**2 - 4 * A_p * C_p)
    sn_sols = sp.solve(disc_p, phi_ext)
    expected_sn = {
        -sp.Rational(3, 8) - sp.sqrt(17755) / 40,
        -sp.Rational(3, 8) + sp.sqrt(17755) / 40,
    }
    assert set(sn_sols) == expected_sn

    payload = {
        "problem_id": "subcritical-hopf-bifurcation-stochastic-reso-fncom201800006",
        "verified": True,
        "checks": {
            "equilibrium_factorization": True,
            "charpoly_E01_factorization": True,
            "det_neg_J_E01_equals_minus_eps_d_k2_C": True,
            "hopf_thresholds_A_B": [float(sp.N(-9 * sp.sqrt(7) / 10)), float(sp.N(9 * sp.sqrt(7) / 10))],
            "exact_rational_hopf_frequency": "7/50",
            "kuznetsov_l1_A_exact": str(l1_A),
            "kuznetsov_l1_A_float": round(float(sp.N(l1_A)), 10),
            "kuznetsov_l1_B_exact": str(l1_B),
            "kuznetsov_l1_B_float": round(float(sp.N(l1_B)), 10),
            "l1_asymmetry_ratio_B_over_A": round(float(sp.N(l1_B / l1_A)), 6),
            "uncoupled_limit_verified": True,
            "transcritical_G_H_phi_ext": [float(sp.N(-3 * sp.sqrt(210) / 10)), float(sp.N(3 * sp.sqrt(210) / 10))],
            "true_saddle_node_phi_ext": [
                round(float(sp.N(-sp.Rational(3, 8) - sp.sqrt(17755) / 40)), 10),
                round(float(sp.N(-sp.Rational(3, 8) + sp.sqrt(17755) / 40)), 10),
            ],
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print("OK MemristiveFHNSubcriticalHopf verified; sha256 =", payload["sha256"])


if __name__ == "__main__":
    main()
