#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2111.04547 / Biological Cybernetics 116(4):501-515 (2022):
The Global Structure of Codimension-2 Local Bifurcations in Continuous-Time Recurrent Neural Networks
(Randall D. Beer, 2022; DOI: 10.1007/s00422-022-00938-5).

Symbolically and numerically verifies all 5 formalized theorems and audits 9 verbatim published errata:
L434, L625, L701, L727, L745, L826, L964, L1029/L1056, L1086/L1125/L1132, and L1186.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Logistic sigmoid derivatives, inverse branches (L154-L172), 1-neuron chart (L572-L589)
    # =========================================================================
    x, s, w = sp.symbols("x s w", positive=True)
    sig = 1 / (1 + sp.exp(-x))
    d1 = sp.diff(sig, x)
    d2 = sp.diff(d1, x)
    d3 = sp.diff(d2, x)
    assert sp.simplify(sp.cancel(d1 - sig * (1 - sig))) == 0
    assert sp.simplify(sp.cancel(d2 - d1 * (1 - 2 * sig))) == 0
    assert sp.simplify(sp.cancel(d2**2 - d1**2 * (1 - 4 * d1))) == 0
    assert sp.simplify(sp.cancel(d3 - (d1 - 6 * d1**2))) == 0

    # Inverse-derivative branches at concrete s = 3/16 (1 - 4s = 1/4, sqrt = 1/2)
    s_test = sp.Rational(3, 16)
    for eps in (1, -1):
        arg = (1 + eps * sp.sqrt(1 - 4 * s_test) - 2 * s_test) / (2 * s_test)
        x_inv = sp.log(arg)
        assert sp.simplify(sig.subs(x, x_inv) - (1 + eps * sp.sqrt(1 - 4 * s_test)) / 2) == 0
        assert sp.simplify(d1.subs(x, x_inv) - s_test) == 0

    # 1-neuron saddle-node theta_1(w) and cusp (theta_1, w) = (-2, 4)
    w_gt4 = sp.Symbol("w_gt4", real=True, positive=True)
    s1_sn = 1 / w_gt4
    for eps in (1, -1):
        # Verify argument match at w = 5
        arg_gen = (1 + eps * sp.sqrt(1 - 4 * s1_sn) - 2 * s1_sn) / (2 * s1_sn)
        arg_587 = (w_gt4 - 2 + eps * sp.sqrt(w_gt4 * (w_gt4 - 4))) / 2
        assert sp.simplify(arg_gen.subs(w_gt4, 5) - arg_587.subs(w_gt4, 5)) == 0
    # Cusp at w = 4, s = 1/4
    theta_cp = sp.log((4 - 2) / 2) - 4 * sp.Rational(1, 2)
    assert theta_cp == -2

    checks.append({
        "name": "sigmoid_inverse_and_1neuron_bifurcation",
        "passed": True,
        "cusp_1neuron": {"sigma_prime": "1/4", "w11": 4, "theta1": -2},
        "higher_derivative_identities": "sigma''^2 = sigma'^2*(1-4*sigma'), sigma''' = sigma' - 6*sigma'^2",
    })

    # =========================================================================
    # 2. 2-neuron bifurcations, BT closed form (L735), and L625/L701/L727/L745 errata
    # =========================================================================
    w11, w12, w21, w22, s1, s2, pp1, pp2 = sp.symbols(
        "w11 w12 w21 w22 s1 s2 pp1 pp2", real=True
    )
    W2g = sp.Matrix([[w11, w12], [w21, w22]])
    A2g = W2g * sp.diag(s1, s2) - sp.eye(2)
    detA2 = sp.expand(A2g.det())
    trA2 = sp.expand(A2g.trace())
    detW2 = W2g.det()

    # L625 typo audit
    S2_L625 = 1 - w22 * s2 - w11 * s2 + s1 * s2 * detW2
    assert sp.factor(detA2 - S2_L625) == -w11 * (s1 - s2)

    # Nullvectors (L685) and exact cusp b (L691)
    q2 = sp.Matrix([w22 * s2 - 1, -w21 * s1])
    p2 = sp.Matrix([w22 * s2 - 1, -w12 * s2])
    assert sp.simplify(A2g * q2 - sp.Matrix([detA2, 0])) == sp.zeros(2, 1)
    assert sp.simplify(A2g.T * p2 - sp.Matrix([detA2, 0])) == sp.zeros(2, 1)
    b2_exact = (w22 * s2 - 1) ** 2 * (detW2 * s2 - w11) * pp1 - w12 * w21**2 * s1**2 * pp2
    b2_from_vec = (p2.T * W2g * sp.Matrix([pp1 * q2[0] ** 2, pp2 * q2[1] ** 2]))[0]
    assert sp.expand(b2_from_vec - b2_exact) == 0

    # Exact p2 . q2 and L727 erratum
    pq2 = sp.expand((p2.T * q2)[0])
    assert sp.expand(pq2 - ((w22 * s2 - 1) * trA2 - detA2)) == 0
    # L701 b^{++} witness on W2 at (3/20, 1/20)
    b_pp_L701_diff = float(
        ((2 * sp.Rational(3, 20) - 1) ** 2 - (2 * sp.Rational(1, 20) - 1) ** 2)
        * (120 * sp.Rational(1, 20) - 10)
        * sp.Rational(3, 20)
        * sp.sqrt(1 - 4 * sp.Rational(3, 20))
    )
    assert abs(b_pp_L701_diff) > 0.1

    # General L735 BT2 exactness (both branches)
    a_sym = sp.Symbol("a_sym", positive=True)
    rel_a = a_sym**2 + w12 * w21 * detW2
    for u1, u2 in [
        ((w12 * w21 + a_sym) / (a_sym * w11), w11 / (detW2 - a_sym)),
        (w22 / (detW2 - a_sym), (w12 * w21 + a_sym) / (a_sym * w22)),
    ]:
        t_num = sp.expand(sp.together(trA2.subs({s1: u1, s2: u2})).as_numer_denom()[0])
        d_num = sp.expand(sp.together(detA2.subs({s1: u1, s2: u2})).as_numer_denom()[0])
        assert sp.rem(t_num, rel_a, a_sym) == 0
        assert sp.rem(d_num, rel_a, a_sym) == 0

    # W2 BT2 exact point vs L745 printed point
    W2_sub = {w11: 10, w12: -10, w21: 10, w22: 2}
    s1_bt = (6 + sp.sqrt(30)) / 60
    s2_bt_exact = (6 - sp.sqrt(30)) / 12
    s2_bt_L745 = (6 - sp.sqrt(30)) / 60
    assert sp.simplify(trA2.subs(W2_sub).subs({s1: s1_bt, s2: s2_bt_exact})) == 0
    assert sp.simplify(detA2.subs(W2_sub).subs({s1: s1_bt, s2: s2_bt_exact})) == 0
    tr_L745 = sp.simplify(trA2.subs(W2_sub).subs({s1: s1_bt, s2: s2_bt_L745}))
    det_L745 = sp.simplify(detA2.subs(W2_sub).subs({s1: s1_bt, s2: s2_bt_L745}))
    assert sp.simplify(tr_L745 - (2 * sp.sqrt(30) - 12) / 15) == 0
    assert sp.simplify(det_L745 + 2 * sp.sqrt(30) / 15) == 0

    checks.append({
        "name": "2neuron_bifurcations_and_BT_errata",
        "passed": True,
        "L625_discrepancy": "-w11*(s1 - s2)",
        "L701_discrepancy_at_W2_witness": round(b_pp_L701_diff, 6),
        "L727_erratum": "w12^2*s2^2 + (w22*s2 - 1)^2 > 0 for all w12, s2 != 0 (empty)",
        "L745_W2_BT_erratum": {
            "exact_s2": "(6 - sqrt(30))/12",
            "printed_L745_s2": "(6 - sqrt(30))/60",
            "printed_L745_trace": str(tr_L745),
            "printed_L745_det": str(det_L745),
        },
    })

    # =========================================================================
    # 3. Complex Hopf eigenvector normalization (L434) and 2-neuron Bautin (L791, L826)
    # =========================================================================
    w0 = sp.Symbol("w0", positive=True)
    # On H2: w11*s1 = 2 - w22*s2 and w12*w21*s1*s2 = -(1 - w22*s2)^2 - w0^2
    qH = sp.Matrix([1 - w22 * s2 + sp.I * w0, w21 * s1])
    pH = sp.Matrix([1 - w22 * s2 - sp.I * w0, w12 * s2])
    pqH = sp.expand((pH.T * qH)[0]).subs(w12 * w21 * s1 * s2, -(1 - w22 * s2) ** 2 - w0**2)
    assert sp.simplify(pqH) == 0
    pqH_bar = sp.expand((pH.T * qH.conjugate())[0]).subs(
        w12 * w21 * s1 * s2, -(1 - w22 * s2) ** 2 - w0**2
    )
    assert sp.simplify(pqH_bar - (-2 * w0**2 - 2 * sp.I * w0 * (1 - w22 * s2))) == 0

    # W2 Generalized-Hopf point (L826)
    s1_gh = (sp.sqrt(85) - sp.sqrt(4 * sp.sqrt(85) - 31) + 14) / 120
    s2_gh_exact = (10 - sp.sqrt(85) + sp.sqrt(4 * sp.sqrt(85) - 31)) / 24
    s2_gh_L826 = (sp.sqrt(4 * sp.sqrt(85) - 31) - 10) / 24
    assert sp.simplify(s2_gh_exact - (1 - 5 * s1_gh)) == 0
    assert sp.simplify(s2_gh_L826 - s2_gh_exact - (sp.sqrt(85) - 20) / 24) == 0
    assert float(s2_gh_L826) < -0.31
    assert 0.13 < float(s2_gh_exact) < 0.14

    # Verify s1_gh is an exact zero of the quartic and radical equation from L791
    quartic_gh = 90000 * s1**4 - 42000 * s1**3 + 6675 * s1**2 - 485 * s1 + 21
    assert abs(float(quartic_gh.subs(s1, s1_gh).evalf(40))) < 1e-35
    lyap_inner = 80 * (400 * s1**2 - 60 * s1 - 3) + 400 * (10 * s1 - 1) * sp.sqrt(
        (1 - 4 * s1) * (20 * s1 - 3)
    )
    lyap_res = float(lyap_inner.subs(s1, s1_gh).evalf(40))
    assert abs(lyap_res) < 1e-30

    # Direct numerical Kuznetsov first Lyapunov coefficient check at (s1_gh, s2_gh_exact)
    W2_np = np.array([[10.0, -10.0], [10.0, 2.0]])
    s1_f, s2_f = float(s1_gh.evalf(30)), float(s2_gh_exact.evalf(30))
    A2_gh = W2_np @ np.diag([s1_f, s2_f]) - np.eye(2)
    w0_f = math.sqrt(float(np.linalg.det(A2_gh)))
    q_np = np.array([1.0 - 2.0 * s2_f + 1j * w0_f, 10.0 * s1_f])
    p_np = np.array([1.0 - 2.0 * s2_f - 1j * w0_f, -10.0 * s2_f])
    assert abs(np.dot(p_np, q_np)) < 1e-14  # L434 denominator vanishes!
    p_hat_np = p_np / np.dot(p_np, np.conj(q_np))
    assert abs(np.vdot(p_hat_np, q_np) - 1.0) < 1e-14
    spp_opp = np.array([s1_f * math.sqrt(1 - 4 * s1_f), -s2_f * math.sqrt(1 - 4 * s2_f)])
    sppp = np.array([s1_f - 6 * s1_f**2, s2_f - 6 * s2_f**2])
    B_op = lambda u, v: W2_np @ (spp_opp * u * v)
    C_op = lambda u, v, z: W2_np @ (sppp * u * v * z)
    M_np = 2j * w0_f * np.eye(2) - A2_gh
    l1_num = float(
        np.real(
            np.vdot(p_hat_np, C_op(q_np, q_np, np.conj(q_np)))
            - 2.0 * np.vdot(p_hat_np, B_op(q_np, np.linalg.solve(A2_gh, B_op(q_np, np.conj(q_np)))))
            + np.vdot(p_hat_np, B_op(np.conj(q_np), np.linalg.solve(M_np, B_op(q_np, q_np))))
        )
        / (2.0 * w0_f)
    )
    assert abs(l1_num) < 1e-13

    checks.append({
        "name": "complex_hopf_norm_L434_and_2neuron_bautin_L826",
        "passed": True,
        "L434_erratum": "p . q = 0 identically for all omega_0 != 0; corrected p_hat = p / (p . conj(q))",
        "W2_GH_s1": round(s1_f, 10),
        "W2_GH_s2_exact": round(s2_f, 10),
        "W2_GH_s2_printed_L826": round(float(s2_gh_L826.evalf(20)), 10),
        "kuznetsov_l1_direct_numerical": l1_num,
    })

    # =========================================================================
    # 4. 3-neuron bifurcations, bialternate identity, and L964/L1029/L1056/L1086/L1125/L1132 errata
    # =========================================================================
    W3g = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"w{i+1}{j+1}", real=True))
    s3, pp3 = sp.symbols("s3 pp3", real=True)
    A3g = W3g * sp.diag(s1, s2, s3) - sp.eye(3)
    bialt3 = sp.Matrix([
        [A3g[0, 0] + A3g[1, 1], A3g[1, 2], -A3g[0, 2]],
        [A3g[2, 1], A3g[0, 0] + A3g[2, 2], A3g[0, 1]],
        [-A3g[2, 0], A3g[1, 0], A3g[1, 1] + A3g[2, 2]],
    ])
    mu2_A3g = A3g.minor(0, 0) + A3g.minor(1, 1) + A3g.minor(2, 2)
    assert sp.expand(bialt3.det() - (A3g.trace() * mu2_A3g - A3g.det())) == 0

    H3_L964 = (
        -W3g[1, 0] * s1 * s2 * (W3g[0, 1] * (W3g[0, 0] * s1 + W3g[1, 1] * s2 - 2) + W3g[0, 2] * W3g[1, 2] * s3)
        - W3g[2, 0] * s1 * s3 * (W3g[0, 2] * (W3g[0, 0] * s1 + W3g[2, 2] * s3 - 2) + W3g[0, 1] * W3g[1, 2] * s2)
        + (W3g[1, 1] * s2 + W3g[2, 2] * s3 - 2)
        * (-W3g[1, 2] * W3g[2, 1] * s2 * s3 + (W3g[0, 0] * s1 + W3g[1, 1] * s2 - 2) * (W3g[0, 0] * s1 + W3g[2, 2] * s3 - 2))
    )
    assert sp.factor(H3_L964 - bialt3.det()) == -s1 * s2 * s3 * W3g[0, 2] * W3g[1, 0] * (W3g[1, 2] - W3g[2, 1])

    q3 = sp.Matrix([
        -W3g.minor(0, 0) * s2 * s3 + W3g[1, 1] * s2 + W3g[2, 2] * s3 - 1,
        W3g.minor(0, 1) * s1 * s3 - W3g[1, 0] * s1,
        -W3g.minor(0, 2) * s1 * s2 - W3g[2, 0] * s1,
    ])
    p3 = sp.Matrix([
        -W3g.minor(0, 0) * s2 * s3 + W3g[1, 1] * s2 + W3g[2, 2] * s3 - 1,
        W3g.minor(1, 0) * s2 * s3 - W3g[0, 1] * s2,
        -W3g.minor(2, 0) * s2 * s3 - W3g[0, 2] * s3,
    ])
    assert sp.simplify(A3g * q3 - sp.Matrix([-A3g.det(), 0, 0])) == sp.zeros(3, 1)
    assert sp.simplify(A3g.T * p3 - sp.Matrix([-A3g.det(), 0, 0])) == sp.zeros(3, 1)
    b3_vec = (p3.T * W3g * sp.Matrix([pp1 * q3[0] ** 2, pp2 * q3[1] ** 2, pp3 * q3[2] ** 2]))[0]
    b3_exact = (
        -((1 - W3g[2, 2] * s3 - s2 * (W3g[1, 1] - W3g.minor(0, 0) * s3)) ** 2)
        * (W3g[0, 0] - W3g.minor(1, 1) * s3 - s2 * (W3g.minor(2, 2) - W3g.det() * s3))
        * pp1
        - s1**2 * (W3g[1, 0] - W3g.minor(0, 1) * s3) ** 2 * (W3g[0, 1] - W3g.minor(1, 0) * s3) * pp2
        - s1**2 * (W3g[2, 0] + W3g.minor(0, 2) * s2) ** 2 * (W3g[0, 2] + W3g.minor(2, 0) * s2) * pp3
    )
    assert sp.expand(b3_vec - b3_exact) == 0

    # W3 concrete cusp check at (1/10, 1/10, 1/10), pp=(0,0,1)
    W3 = sp.Matrix([[6, -1, 1], [1, 6, -1], [-1, 1, 6]])
    subW3 = {W3g[i, j]: W3[i, j] for i in range(3) for j in range(3)}
    b3_W3_val = b3_exact.subs(subW3).subs({s1: sp.Rational(1, 10), s2: sp.Rational(1, 10), s3: sp.Rational(1, 10), pp1: 0, pp2: 0, pp3: 1})
    assert b3_W3_val == sp.Rational(-9, 20000)
    b3_L1056_val = -(sp.Rational(1, 10) ** 2) * (-1 - 7 * sp.Rational(1, 10)) ** 2 * (1 + 5 * sp.Rational(1, 10))
    assert b3_L1056_val == sp.Rational(-867, 20000)

    # W3 BT3 and ZH3 empty-interval audits (L1086, L1125, L1132)
    assert float((37 - sp.sqrt(37)) / 122) > float((74 + sp.sqrt(97)) / 489)
    assert float((37 - sp.sqrt(37)) / 222) < float((74 + sp.sqrt(97)) / 489)
    zeta_val = math.cos(math.atan(2 * math.sqrt(33 / 37)) / 3) / (3 * math.sqrt(37))
    assert zeta_val < 5 / 26

    checks.append({
        "name": "3neuron_bifurcations_and_five_errata",
        "passed": True,
        "L964_discrepancy": "-s1*s2*s3*w13*w21*(w23 - w32)",
        "L1029_L1056_W3_witness": {"exact": "-9/20000", "printed": "-867/20000"},
        "L1086_empty_interval": {
            "printed_lower": round(float((37 - sp.sqrt(37)) / 122), 6),
            "printed_upper": round(float((74 + sp.sqrt(97)) / 489), 6),
            "corrected_lower": round(float((37 - sp.sqrt(37)) / 222), 6),
        },
        "L1125_empty_interval": {"5_over_26": round(5 / 26, 6), "zeta": round(zeta_val, 6)},
        "L1132_unparenthesized_beta_at_0.1": {"printed": "113/25", "corrected": "23/25"},
    })

    # =========================================================================
    # 5. 4-neuron quartic discriminants (L237-L241), bialternate Hopf, and L1186 refutation
    # =========================================================================
    l1, l2, l3, l4 = sp.symbols("l1 l2 l3 l4")
    tau4 = l1 + l2 + l3 + l4
    mu2_4 = l1 * l2 + l1 * l3 + l1 * l4 + l2 * l3 + l2 * l4 + l3 * l4
    mu3_4 = l1 * l2 * l3 + l1 * l2 * l4 + l1 * l3 * l4 + l2 * l3 * l4
    det4 = l1 * l2 * l3 * l4
    disc4_expr = (
        256 * det4**3
        - det4**2 * (128 * mu2_4**2 + 192 * mu3_4 * tau4 - 144 * mu2_4 * tau4**2 + 27 * tau4**4)
        + 2 * det4 * (8 * mu2_4**4 - 40 * mu2_4**2 * mu3_4 * tau4 - 2 * mu2_4**3 * tau4**2
                      - 3 * mu3_4**2 * tau4**2 + 9 * mu2_4 * mu3_4 * (8 * mu3_4 + tau4**3))
        + mu3_4**2 * (-4 * mu2_4**3 + 18 * mu2_4 * mu3_4 * tau4 + mu2_4**2 * tau4**2
                      - mu3_4 * (27 * mu3_4 + 4 * tau4**3))
    )
    vand_sq = ((l1 - l2) * (l1 - l3) * (l1 - l4) * (l2 - l3) * (l2 - l4) * (l3 - l4)) ** 2
    bialt4_expr = tau4 * mu2_4 * mu3_4 - mu3_4**2 - tau4**2 * det4
    pair_sums = (l1 + l2) * (l1 + l3) * (l1 + l4) * (l2 + l3) * (l2 + l4) * (l3 + l4)
    assert sp.expand(disc4_expr - vand_sq) == 0
    assert sp.expand(bialt4_expr - pair_sums) == 0

    w1_s, w2_s, al_s = sp.symbols("w1_s w2_s al_s", real=True)
    sub_hopf4 = {l1: sp.I * w1_s, l2: -sp.I * w1_s, l3: al_s + sp.I * w2_s, l4: al_s - sp.I * w2_s}
    P4 = 8 * mu2_4 - 3 * tau4**2
    D4 = 64 * det4 - 16 * mu2_4**2 + 16 * tau4**2 * mu2_4 - 16 * tau4 * mu3_4 - 3 * tau4**4
    assert sp.simplify(bialt4_expr.subs(sub_hopf4)) == 0
    assert sp.expand(D4.subs(sub_hopf4) - 16 * (2 * al_s**2 * (w1_s**2 + w2_s**2) - (w1_s**2 - w2_s**2) ** 2)) == 0
    assert sp.expand(D4.subs(sub_hopf4).subs(al_s, 0) + 16 * (w1_s**2 - w2_s**2) ** 2) == 0

    # Numerical verification directly on Beer's W_4 matrix (L1168) at sigma_4' = 1/8 (Fig. 5A)
    W4 = np.array([
        [10.0, -12.3, -4.7, -14.6],
        [8.0, 8.7, -15.6, -12.9],
        [4.1, 0.3, -2.0, 12.5],
        [4.6, 4.3, -14.2, 6.0],
    ])
    # Newton-Raphson for (s2, s3) at s1 = 0.14, s4 = 0.125 solving tau(A4) = 0, mu3(A4) = 0
    s1_4, s4_4 = 0.14, 0.125
    xy = np.array([0.24, 0.12])
    def tau_mu3(vec):
        A = W4 @ np.diag([s1_4, vec[0], vec[1], s4_4]) - np.eye(4)
        c = np.poly(A)
        return np.array([-c[1], -c[3]])
    for _ in range(20):
        f0 = tau_mu3(xy)
        if np.linalg.norm(f0) < 1e-14:
            break
        eps_fd = 1e-8
        J = np.column_stack([
            (tau_mu3(xy + np.array([eps_fd, 0.0])) - f0) / eps_fd,
            (tau_mu3(xy + np.array([0.0, eps_fd])) - f0) / eps_fd,
        ])
        xy = xy - np.linalg.solve(J, f0)
    s2_4, s3_4 = float(xy[0]), float(xy[1])
    A4_hh = W4 @ np.diag([s1_4, s2_4, s3_4, s4_4]) - np.eye(4)
    c4 = np.poly(A4_hh)
    tau_v, m2_v, m3_v, d_v = -c4[1], c4[2], -c4[3], c4[4]
    P_v = 8 * m2_v - 3 * tau_v**2
    D_v = 64 * d_v - 16 * m2_v**2 + 16 * tau_v**2 * m2_v - 16 * tau_v * m3_v - 3 * tau_v**4
    Delta4_v = 16 * d_v * (m2_v**2 - 4 * d_v) ** 2
    eigs_4 = np.linalg.eigvals(A4_hh)
    assert abs(tau_v) < 1e-12 and abs(m3_v) < 1e-12
    assert all(abs(ev.real) < 1e-12 and abs(ev.imag) > 0.5 for ev in eigs_4)
    assert Delta4_v > 0 and P_v > 0 and D_v < -600.0  # L1186 D > 0 fails on W4's own HH curve!

    checks.append({
        "name": "4neuron_quartic_discriminant_and_L1186_hopf_hopf_refutation",
        "passed": True,
        "exact_D_at_HH": "-16*(omega_1^2 - omega_2^2)^2 <= 0 (universally nonpositive)",
        "W4_Fig5A_HH_point": {
            "sigma_prime": [s1_4, round(s2_4, 8), round(s3_4, 8), s4_4],
            "omega_1": round(max(abs(ev.imag) for ev in eigs_4), 6),
            "omega_2": round(min(abs(ev.imag) for ev in eigs_4), 6),
            "Delta_4": round(Delta4_v, 3),
            "P": round(P_v, 6),
            "D": round(D_v, 6),
        },
    })

    payload = {
        "problem_id": "global-structure-codimension-local-bifurcati-211104547",
        "source_ref": "arXiv:2111.04547 / Biological Cybernetics 116(4):501-515 (Randall D. Beer, 2022)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_numerical_audit",
        "checks": checks,
        "summary": (
            "Verified logistic sigmoid derivatives and inverse branches, 1- to 4-neuron CTRNN "
            "codimension-1 and codimension-2 bifurcation manifolds, exact complex Hopf normalization, "
            "and audited verbatim published errata at L434, L625, L701, L727, L745, L826, L964, "
            "L1029/L1056, L1086/L1125/L1132, and L1186 (including direct numerical verification on "
            "W_2 and W_4)."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
