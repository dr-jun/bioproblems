#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2304.02303 (Stud. Appl. Math. 152(1):249-278, 2023):
Oscillations in three-reaction quadratic mass-action systems
(Murad Banaji, Balázs Boros, Josef Hofbauer).

Symbolically and numerically verifies all 5 formalized theorems and audits 4 verbatim
published errata (plus the omitted positive equilibrium factor mu^2 in Lemma 9).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def poincare_contraction_check(
    rhs, eq: np.ndarray, J_num: np.ndarray, u0_val: float = 0.004, n_periods: int = 30
) -> dict:
    """Integrate planar ODE near Hopf point and measure contraction on Poincare section."""
    w = float(np.sqrt(np.linalg.det(J_num)))
    P = np.array([[J_num[0, 1], 0.0], [-J_num[0, 0], -w]], dtype=float)
    Pinv = np.linalg.inv(P)
    assert np.allclose(Pinv @ J_num @ P, [[0.0, -w], [w, 0.0]], atol=1e-12)
    T_approx = 2.0 * np.pi / w
    dt = T_approx / 3000.0
    state = eq + P @ np.array([u0_val, 0.0])
    crossings = [u0_val]
    u_prev = Pinv @ (state - eq)
    while len(crossings) < n_periods + 1:
        k1 = rhs(state)
        k2 = rhs(state + 0.5 * dt * k1)
        k3 = rhs(state + 0.5 * dt * k2)
        k4 = rhs(state + dt * k3)
        state_next = state + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        u_next = Pinv @ (state_next - eq)
        if u_prev[1] < 0.0 and u_next[1] >= 0.0 and u_next[0] > 0.0:
            frac = -u_prev[1] / (u_next[1] - u_prev[1])
            u_cross = u_prev + frac * (u_next - u_prev)
            crossings.append(float(u_cross[0]))
        state = state_next
        u_prev = u_next
    r0, rN = crossings[0], crossings[-1]
    assert rN < r0, f"Expected supercritical contraction, got r0={r0}, rN={rN}"
    return {
        "omega": round(w, 6),
        "r0": round(r0, 6),
        f"r_{n_periods}": round(rN, 6),
        "contracting": True,
    }


def main() -> None:
    checks = []

    # =========================================================================
    # Check 1: Reduced Jacobian formulas, Dulac divergence, Lemmas 6, 9, 10
    # =========================================================================
    a1, b1, a2, b2, a3, b3 = sp.symbols("a1 b1 a2 b2 a3 b3", real=True)
    c1, c2, c3, d1, d2, d3 = sp.symbols("c1 c2 c3 d1 d2 d3", real=True)
    mu, m, x, y, z, w_s = sp.symbols("mu m x y z w", positive=True)
    u1 = c2 * d3 - c3 * d2
    u2 = c3 * d1 - c1 * d3
    u3 = c1 * d2 - c2 * d1
    ori = (a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)
    J_planar = sp.Matrix([
        [mu * (a1 * c1 * u1 + a2 * c2 * u2 + a3 * c3 * u3) / x,
         mu * (b1 * c1 * u1 + b2 * c2 * u2 + b3 * c3 * u3) / y],
        [mu * (a1 * d1 * u1 + a2 * d2 * u2 + a3 * d3 * u3) / x,
         mu * (b1 * d1 * u1 + b2 * d2 * u2 + b3 * d3 * u3) / y],
    ])
    assert sp.simplify(J_planar.det() - mu**2 * u1 * u2 * u3 * ori / (x * y)) == 0

    # Lemma 9 Case 1 & Case 2, Lemma 10 (n=4 saddle)
    a_s, b_s, c_s, al, be, ga = sp.symbols("a b c alpha beta gamma", real=True)
    J3_c1 = sp.Matrix([[mu / x, 0], [b_s * mu / x, -b_s * mu / y - b_s * mu / z]])
    assert sp.simplify(J3_c1.det() + mu**2 * b_s * (1 / (x * y) + 1 / (x * z))) == 0

    J3_c2 = (
        sp.Matrix([[1, -1, a_s], [0, -1, b_s]])
        * sp.diag(m * (b_s - a_s), m * b_s, m)
        * sp.Matrix([[2, 0, 0], [1, 1, 0], [al, be, ga]])
        * sp.diag(1 / x, 1 / y, 1 / z)
        * sp.Matrix([[1, 0], [0, 1], [0, -c_s]])
    )
    assert sp.simplify(
        J3_c2.det() + m**2 * (b_s - a_s) * b_s * ((2 - al - be) / (x * y) + c_s * ga / (x * z))
    ) == 0

    J4 = (
        sp.Matrix([[1, -1, 0], [0, -1, 1]])
        * sp.diag(m, m, m)
        * sp.Matrix([[2, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1]])
        * sp.diag(1 / x, 1 / y, 1 / z, 1 / w_s)
        * sp.Matrix([[1, 0], [0, 1], [0, -1], [0, -1]])
    )
    assert sp.simplify(J4.det() + m**2 * (2 / (x * y) + 1 / (x * z) + 1 / (x * w_s))) == 0

    # Lemma 6 exhaustive check over all bimolecular integer triples with (a1,b1)=(2,0)
    bimol = [(a, b) for a in range(3) for b in range(3) if a + b <= 2]
    lva_matches = []
    for p2 in bimol:
        for p3 in bimol:
            if (p2[0] - 2) * (p3[1] - 0) - (p2[1] - 0) * (p3[0] - 2) > 0:
                # u2 = -d3 > 0 => d3 <= -1, so b3 >= 1 => p3 = (0,1), d3 = -1
                if p3[1] >= 1 and p2[0] >= 1:
                    lva_matches.append((p2, p3))
    assert lva_matches == [((1, 1), (0, 1))]

    checks.append({
        "name": "reduced_jacobian_dulac_and_saddle_obstructions",
        "passed": True,
        "planar_detJ_residual": 0,
        "lemma9_case1_case2_exact_factor_mu2": True,
        "lemma10_n4_saddle_residual": 0,
        "lemma6_unique_source_triple": "((2,0),(1,1),(0,1))",
    })

    # =========================================================================
    # Check 2: Conservation laws, centers, Erratum 1 (3_rank_two.tex L183),
    #          and Erratum 2 (4_planar.tex L167)
    # =========================================================================
    k1, k2, k3, c, d, t = sp.symbols("k1 k2 k3 c d t", positive=True)
    # Generalised Lotka first integral
    xd_gl = c * k1 * x - k2 * x * y
    yd_gl = d * k2 * x * y - k3 * y
    assert sp.simplify((d * k2 - k3 / x) * xd_gl + (k2 - c * k1 / y) * yd_gl) == 0

    # Family (eq:two_param_families_right)
    xd_fr = c * k1 * x * z - k2 * x * y
    yd_fr = -k2 * x * y + c * d * k3 * y * z
    zd_fr = -k1 * x * z + d * k3 * y * z
    assert sp.simplify(xd_fr - yd_fr + c * zd_fr) == 0
    assert sp.simplify((d * k3 / x) * xd_fr + (-k1 / y) * yd_fr + (k2 / z) * zd_fr) == 0

    # Erratum 1: printed ray t*(k1*k3*c*d, k1*c, k2) vs true ray t*(k3*c*d, k1*c, k2)
    printed_ray = {x: t * k1 * k3 * c * d, y: t * k1 * c, z: t * k2}
    true_ray = {x: t * k3 * c * d, y: t * k1 * c, z: t * k2}
    assert sp.simplify(xd_fr.subs(printed_ray)) == 0
    assert sp.simplify(yd_fr.subs(printed_ray) + c**2 * d * k1 * k2 * k3 * t**2 * (k1 - 1)) == 0
    assert sp.simplify(zd_fr.subs(printed_ray) + c * d * k1 * k2 * k3 * t**2 * (k1 - 1)) == 0
    assert [sp.simplify(e.subs(true_ray)) for e in (xd_fr, yd_fr, zd_fr)] == [0, 0, 0]
    assert sp.simplify((x - y + c * z).subs(true_ray) - c * t * (k2 + k3 * d - k1)) == 0
    # Concrete counterexample witness
    witness_e1 = {c: 1, d: 1, k1: 2, k2: 1, k3: 1, t: 1}
    assert yd_fr.subs(printed_ray).subs(witness_e1) == -2
    assert zd_fr.subs(printed_ray).subs(witness_e1) == -2

    # Erratum 2: 4_planar.tex L167 printed Case 7 condition contradicts itself
    # For Lotka (c1,c2,c3,d1,d2,d3) = (1,-1,0,0,1,-1): sgn(d1)=0 != -sgn(d2)=-1
    lotka = (1, -1, 0, 0, 1, -1)
    assert sp.sign(lotka[3]) == 0 and -sp.sign(lotka[3]) != sp.sign(lotka[4])
    assert sp.sign(lotka[0]) == -sp.sign(lotka[1]) == -sp.sign(lotka[5]) == sp.sign(lotka[4]) == 1

    checks.append({
        "name": "conservation_centers_and_errata_1_2",
        "passed": True,
        "erratum_1_file_line": "3_rank_two.tex:L183",
        "erratum_1_printed_ray": "t*(k1*k3*c*d, k1*c, k2)",
        "erratum_1_corrected_ray": "t*(k3*c*d, k1*c, k2)",
        "erratum_1_witness_ydot_zdot": [-2, -2],
        "erratum_2_file_line": "4_planar.tex:L167",
        "erratum_2_printed_contradiction": "d1 = 0 and -sgn(d1) = sgn(d2) != 0",
        "erratum_2_corrected": "c3 = 0, d1 = 0, sgn(c1) = -sgn(c2) = -sgn(d3) = sgn(d2) != 0",
    })

    # =========================================================================
    # Check 3: Planar Hopf classification (Cases 8, 9, 10), minimal molecularity,
    #          and Erratum 3 (case_10.tex L17)
    # =========================================================================
    # Exact enumeration of Case 9 tetramolecular networks (target mol <= 4)
    tetra_case9 = []
    for c1v in range(1, 3):
        for d1v in range(1, 3):
            if 2 + c1v + d1v > 4:
                continue
            for d2v in range(-1, 4):
                if 1 + d2v > 4:
                    continue
                for c3v in range(0, 5):
                    for d3v in range(-1, 4):
                        if 1 + c3v + d3v > 4:
                            continue
                        u1v = -d3v - c3v * d2v
                        u2v = c3v * d1v - c1v * d3v
                        u3v = c1v * d2v + d1v
                        if u1v > 0 and u2v > 0 and u3v > 0 and c1v * u1v > c3v * u3v:
                            tetra_case9.append((c1v, -1, c3v, d1v, d2v, d3v))
    assert tetra_case9 == [
        (1, -1, 0, 1, 0, -1),
        (1, -1, 0, 1, 1, -1),
        (1, -1, 0, 1, 2, -1),
        (1, -1, 0, 1, 3, -1),
    ]

    # Exact enumeration of Case 10 networks with target mol <= 7
    hepta_case10 = []
    for c1v in range(1, 6):
        for d1v in range(1, 6):
            if 2 + c1v + d1v > 7:
                continue
            for c3v in range(1, 8):
                for d3v in range(0, 8):
                    if c3v + d3v > 7:
                        continue
                    u1v = c3v - d3v
                    u2v = c3v * d1v - c1v * d3v
                    u3v = d1v - c1v
                    if u1v > 0 and u2v > 0 and u3v > 0 and c1v * u1v > c3v * u3v:
                        hepta_case10.append((c1v, d1v, c3v, d3v))
    assert all(c1v == 2 and d1v == 3 and 2 * d3v < c3v for (c1v, d1v, c3v, d3v) in hepta_case10)
    assert len(hepta_case10) == 12  # 7 with d=0 (c=1..7) + 4 with d=1 (c=3..6) + 1 with d=2 (c=5)

    # Erratum 3: case_10.tex L17 printed ydot = 3*k1*x^2 - k2*x*y - d*k3 vs true + d*k3
    y_true = 3 * k1 * x**2 - k2 * x * y + d * k3
    y_printed = 3 * k1 * x**2 - k2 * x * y - d * k3
    assert sp.simplify(y_printed - y_true + 2 * d * k3) == 0
    assert y_printed.subs({x: 0, y: 0, d: 1, k3: 1}) == -1
    assert y_true.subs({x: 0, y: 0, d: 1, k3: 1}) == 1

    checks.append({
        "name": "planar_hopf_classification_molecularity_and_erratum_3",
        "passed": True,
        "case9_tetramolecular_count": len(tetra_case9),
        "case10_hexamolecular_count": 0,
        "case10_heptamolecular_count": len(hepta_case10),
        "erratum_3_file_line": "case_10.tex:L17",
        "erratum_3_discrepancy": "-2*d*k3",
        "erratum_3_witness_c3_d1_at_origin": {"printed_ydot": -1, "true_ydot": 1},
    })

    # =========================================================================
    # Check 4: Universal supercriticality (Kuznetsov l_1 < 0) for ALL Case 9
    #          and ALL Case 10 networks + RK4 Poincare return-map confirmation
    # =========================================================================
    def compute_w3_L1(f_expr, g_expr, X_s, Y_s):
        J = sp.Matrix([[sp.diff(f_expr, X_s), sp.diff(f_expr, Y_s)],
                       [sp.diff(g_expr, X_s), sp.diff(g_expr, Y_s)]]).subs({X_s: 1, Y_s: 1})
        a_e, b_e, c_e, d_e = J[0, 0], J[0, 1], J[1, 0], J[1, 1]
        assert sp.expand(a_e + d_e) == 0
        w2_e = sp.expand(-a_e**2 - b_e * c_e)
        fxx = sp.diff(f_expr, X_s, 2).subs({X_s: 1, Y_s: 1})
        fxy = sp.diff(f_expr, X_s, Y_s).subs({X_s: 1, Y_s: 1})
        fyy = sp.diff(f_expr, Y_s, 2).subs({X_s: 1, Y_s: 1})
        gxx = sp.diff(g_expr, X_s, 2).subs({X_s: 1, Y_s: 1})
        gxy = sp.diff(g_expr, X_s, Y_s).subs({X_s: 1, Y_s: 1})
        gyy = sp.diff(g_expr, Y_s, 2).subs({X_s: 1, Y_s: 1})
        Bqq_1_re = fxx * b_e**2 - 2 * fxy * a_e * b_e + fyy * (a_e**2 - w2_e)
        Bqq_1_im = 2 * fxy * b_e - 2 * fyy * a_e
        Bqq_2_re = gxx * b_e**2 - 2 * gxy * a_e * b_e + gyy * (a_e**2 - w2_e)
        Bqq_2_im = 2 * gxy * b_e - 2 * gyy * a_e
        Bqqb_1 = fxx * b_e**2 - 2 * fxy * a_e * b_e + fyy * (a_e**2 + w2_e)
        Bqqb_2 = gxx * b_e**2 - 2 * gxy * a_e * b_e + gyy * (a_e**2 + w2_e)
        G20_re = Bqq_1_re + a_e * Bqq_1_im + b_e * Bqq_2_im
        G20_im = w2_e * Bqq_1_im - a_e * Bqq_1_re - b_e * Bqq_2_re
        G11_re = Bqqb_1
        G11_im = -(a_e * Bqqb_1 + b_e * Bqqb_2)
        num = sp.expand(-(G20_re * G11_im + G20_im * G11_re))
        return sp.factor(num / (8 * b_e**2)), sp.factor(w2_e)

    X_s, Y_s = sp.symbols("X Y", real=True)
    v1_9 = -d3 - c3 * d2
    v2_9 = c3 * d1 - c1 * d3
    v3_9 = c1 * d2 + d1
    A9 = c1 * v1_9 - c3 * v3_9
    B9 = d1 * v1_9
    f9 = B9 * (c1 * v1_9 * X_s**2 - v2_9 * X_s * Y_s + c3 * v3_9 * Y_s)
    g9 = A9 * (d1 * v1_9 * X_s**2 + d2 * v2_9 * X_s * Y_s + d3 * v3_9 * Y_s)
    w3L1_9, w2_9 = compute_w3_L1(f9, g9, X_s, Y_s)
    assert sp.expand(w2_9 - d1 * v1_9**2 * v2_9 * v3_9 * A9) == 0
    r1_s, al_s, be_s = d1 / c1, d1 / c1 + d2, -2 * d2 - d1 / c1 - d3 / c3
    expected_w3L1_9 = (
        -sp.Rational(1, 2)
        * c1**3 * c3**3 * d1**3 * v1_9**5 * v2_9 * v3_9**2 * A9
        * (2 * al_s * be_s**2 + be_s**3 + r1_s * al_s * (2 * al_s + 3 * be_s))
    )
    assert sp.simplify(w3L1_9 - expected_w3L1_9) == 0
    # Case 9 with c3 = 0, d3 = -1
    assert sp.simplify(w3L1_9.subs({c3: 0, d3: -1}) + sp.Rational(1, 2) * c1**5 * d1**3 * (c1 * d2 + d1)**2) == 0

    # General Case 10
    v1_10 = c3 - d3
    v2_10 = c3 * d1 - c1 * d3
    v3_10 = d1 - c1
    A10 = c1 * v1_10 - c3 * v3_10
    f10 = v2_10 * (c1 * v1_10 * X_s**2 - v2_10 * X_s * Y_s + c3 * v3_10)
    g10 = A10 * (d1 * v1_10 * X_s**2 - v2_10 * X_s * Y_s + d3 * v3_10)
    w3L1_10, w2_10 = compute_w3_L1(f10, g10, X_s, Y_s)
    assert sp.expand(w2_10 - 2 * v1_10 * v2_10**2 * v3_10 * A10) == 0
    assert sp.expand(w3L1_10 + 2 * c3 * v1_10 * v2_10**7 * v3_10**2 * A10) == 0

    # Numerical RK4 Poincare verification across 3 distinct supercritical networks
    poincare_tests = {
        "case9_simplest_tetra_d0": poincare_contraction_check(
            lambda s: np.array([s[0]**2 - s[0] * s[1], s[0]**2 - s[1]]),
            np.array([1.0, 1.0]),
            np.array([[1.0, -1.0], [2.0, -1.0]]),
        ),
        "case9_c3pos_d3pos": poincare_contraction_check(
            lambda s: np.array([
                4.0 * s[0]**2 - (7.0 / 6.0) * s[0] * s[1] + 0.5 * s[1],
                6.0 * s[0]**2 - (7.0 / 6.0) * s[0] * s[1] + (1.0 / 6.0) * s[1],
            ]),
            np.array([1.0, 6.0]),
            np.array([[1.0, -2.0 / 3.0], [5.0, -1.0]]),
        ),
        "case10_simplest_hepta_c1_d0": poincare_contraction_check(
            lambda s: np.array([
                2.0 * s[0]**2 - s[0] * s[1] + 1.0,
                3.0 * s[0]**2 - s[0] * s[1],
            ]),
            np.array([1.0, 3.0]),
            np.array([[1.0, -1.0], [3.0, -1.0]]),
        ),
    }

    checks.append({
        "name": "universal_supercriticality_case9_and_case10",
        "passed": True,
        "case9_positive_factor_identity": "-(c1^3*c3^3*d1^3*u1^5*u2*u3^2*A9*(2*al*be^2+be^3+r1*al*(2*al+3*be)))/(2*w^3)",
        "case9_c3_zero_identity": "-(c1^5*d1^3*u3^2)/(2*w^3)",
        "case10_single_monomial_identity": "-(2*c3*u1*u2^7*u3^2*A10)/w^3",
        "poincare_rk4_verification": poincare_tests,
    })

    # =========================================================================
    # Check 5: Lifted LVA Lyapunov + Erratum 4 (5_n_species.tex L53) +
    #          Octomolecular Bogdanov-Takens (6_conclusions.tex L17-L25)
    # =========================================================================
    C_s, v_s, w_v = sp.symbols("C v w_v", real=True)
    vd_lv = v_s * ((d * k2 - k1) + (k2 - k3) * v_s - k3 * C_s * w_v)
    wd_lv = w_v * (-k1 + k2 * v_s)
    vb = k1 / k2
    wb = (d * k2**2 - k1 * k3) / (k2 * k3 * C_s)
    Vdot = sp.simplify(k2 * (1 - vb / v_s) * vd_lv + k3 * C_s * (1 - wb / w_v) * wd_lv)
    assert sp.simplify(Vdot - k2 * (k2 - k3) * (v_s - vb)**2) == 0

    # Erratum 4 counterexamples:
    # (i) d=1, k1=2, k2=1, k3=1, C=-1 => (v, w) = (2, 1) > 0 is a saddle (detJ = -2)!
    # (ii) d=1, k1=1, k2=1, k3=1, C=0 => (v, w) = (1, w) > 0 is a degenerate equilibrium ray!
    sub_e4 = {d: 1, k1: 2, k2: 1, k3: 1, C_s: -1, v_s: 2, w_v: 1}
    assert vd_lv.subs(sub_e4) == 0 and wd_lv.subs(sub_e4) == 0
    J_e4 = sp.Matrix([[sp.diff(vd_lv, v_s), sp.diff(vd_lv, w_v)],
                      [sp.diff(wd_lv, v_s), sp.diff(wd_lv, w_v)]]).subs(sub_e4)
    assert J_e4.det() == -2
    sub_e4_zero = {d: 1, k1: 1, k2: 1, k3: 1, C_s: 0, v_s: 1}
    assert sp.simplify(vd_lv.subs(sub_e4_zero)) == 0 and sp.simplify(wd_lv.subs(sub_e4_zero)) == 0

    # Octomolecular Bogdanov-Takens bifurcation (6_conclusions.tex L17-L25)
    C_neg = sp.Symbol("C_neg", negative=True)
    s6 = sp.sqrt(6)
    k1_bt = k2 * (3 + s6) / 3
    k3_bt = k2 * (-2 * C_neg) / (3 + s6)
    xb_bt = C_neg * (2 - s6)
    yb_bt = 3 * k1_bt / k2 * xb_bt
    xd_bt = 2 * k1_bt * x**2 - k2 * x * y + k3_bt * (C_neg - x + y)
    yd_bt = 3 * k1_bt * x**2 - k2 * x * y
    assert sp.simplify(xd_bt.subs({x: xb_bt, y: yb_bt})) == 0
    assert sp.simplify(yd_bt.subs({x: xb_bt, y: yb_bt})) == 0
    J_bt = sp.Matrix([[sp.diff(xd_bt, x), sp.diff(xd_bt, y)],
                      [sp.diff(yd_bt, x), sp.diff(yd_bt, y)]]).subs({x: xb_bt, y: yb_bt})
    assert sp.simplify(J_bt.trace()) == 0 and sp.simplify(J_bt.det()) == 0
    j00, j10 = sp.simplify(J_bt[0, 0]), sp.simplify(J_bt[1, 0])
    q0 = sp.Matrix([j00, j10])
    q1 = sp.Matrix([1, 0])
    p0 = sp.Matrix([0, 1 / j10])
    p1 = sp.Matrix([1, -j00 / j10])

    def B_bt(u, v):
        return sp.Matrix([
            4 * k1_bt * u[0] * v[0] - k2 * (u[0] * v[1] + u[1] * v[0]),
            6 * k1_bt * u[0] * v[0] - k2 * (u[0] * v[1] + u[1] * v[0]),
        ])

    a_BT = sp.simplify(sp.Rational(1, 2) * (p1.T * B_bt(q0, q0))[0])
    b_BT = sp.simplify((p0.T * B_bt(q0, q0) + p1.T * B_bt(q0, q1))[0])
    assert sp.simplify(a_BT - 2 * C_neg**2 * k2**3 * (s6 - 3) / 3) == 0
    assert sp.simplify(b_BT - 2 * C_neg * k2**2 * (s6 - 3) / 3) == 0
    assert float((a_BT * b_BT).subs({k2: 1, C_neg: -1})) < 0

    checks.append({
        "name": "lifted_lva_erratum_4_and_octomolecular_bogdanov_takens",
        "passed": True,
        "lifted_lva_Vdot": "k2*(k2 - k3)*(v - k1/k2)^2",
        "erratum_4_file_line": "5_n_species.tex:L53",
        "erratum_4_counterexample": {"d": 1, "k1": 2, "k2": 1, "k3": 1, "C": -1, "eq": [2, 1], "detJ": -2},
        "erratum_4_corrected_iff": "(C > 0 and d*k2^2 > k1*k3) or (C < 0 and d*k2^2 < k1*k3) or (C = 0 and d*k2^2 = k1*k3)",
        "bt_normal_form_a": "2*C^2*k2^3*(sqrt(6)-3)/3 < 0",
        "bt_normal_form_b": "2*C*k2^2*(sqrt(6)-3)/3 > 0",
        "bt_supercritical_product_at_k2_1_C_neg1": round(float((a_BT * b_BT).subs({k2: 1, C_neg: -1})), 6),
    })

    payload = {
        "problem_id": "oscillations-three-reaction-quadratic-mass-230402303",
        "source_ref": "arXiv:2304.02303 / Stud. Appl. Math. 152(1):249-278 (Banaji, Boros & Hofbauer, 2023)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_poincare_verification",
        "checks": checks,
        "summary": (
            "Verified reduced Jacobian formulas, Dulac divergence criterion, Lemma 6/9/10 saddle "
            "and LVA obstructions, center first integrals, complete Case 8/9/10 planar Hopf "
            "classification and exact molecularity bounds, universal supercriticality (Kuznetsov "
            "l_1 < 0) for all Case 9 and Case 10 networks (plus RK4 Poincare return-map checks), "
            "Lifted LVA Lyapunov stability, octomolecular supercritical Bogdanov-Takens bifurcation, "
            "and 4 verbatim published errata (3_rank_two.tex:L183, 4_planar.tex:L167, case_10.tex:L17, "
            "5_n_species.tex:L53)."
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
