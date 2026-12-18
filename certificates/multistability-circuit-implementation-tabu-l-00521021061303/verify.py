#!/usr/bin/env python3
"""Independent SymPy + numerical verification for Doubla IS et al. (2021),
'Multistability and circuit implementation of tabu learning two-neuron model:
application to secure biomedical images in IoMT', Neural Comput. Appl. 33(21):14945-14973
(PMC8199851, DOI 10.1007/s00521-021-06130-3).

Verifies all analytical results and audits all four genuine published errata:
1. Eq. (3) activation derivative, symmetries, sharp bounds, and Eq. (14) derivative sign erratum.
2. Eqs. (7)-(10) exact 4D-to-1D equilibrium reduction and spatio-temporal inversion symmetry.
3. Eqs. (11)-(13) 4x4 Jacobian characteristic polynomial, Schur-complement factorization,
   Eq. (13) alpha_1 sign erratum (+b22*d1*g1*g2 vs -b22*d1*g1*g2), and dS/dx1 = -det(J)/(a2*c1*c2).
4. 4th-degree complex Routh-Hurwitz sum-of-squares algebraic elimination identity.
5. Exact 45-term strictly positive integer Bernstein polynomial establishing Hurwitz stability
   for Eqs. (5)-(6) on d1 in [9/500, 1], g1 >= -1/1000, g2 <= 0.
6. Origin pitchfork threshold d1_pf = 1711/99000, fold threshold d1* ~= 0.02833665, and
   refutation of Section 2.2's equilibrium-count claim (5 equilibria at d1 = 0.01 < 0.0283).
7. Complete Table 2 audit across all four d1 in {0.196, 0.2089, 0.25, 0.28}: 4 of 7 equilibria
   (P_{1,2} stable nodes, P_{5,6} stable focus-nodes) are Hurwitz stable, P_{3,4} are real
   saddles (not saddle-foci), and autonomous ODE integration confirms attraction to P1 and P5.
8. Non-autonomous global dissipativity absorbing box radii.
9. Eqs. (15)-(16) analog circuit scaling equivalence and two factor-of-10 published arithmetic
   errata (R9 = 100/3 kOhm != 3.33 kOhm, f1 = 2 kHz != 20 kHz).
"""
import hashlib
import json
import math
import os
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar


def main():
    # ------------------------------------------------------------------
    # 1. Eq. (3) activation function & Eq. (14) derivative sign erratum
    # ------------------------------------------------------------------
    x, eta, sig = sp.symbols("x eta sig", positive=True)
    f_expr = eta * x * sp.exp(-((eta * x / sig) ** 2))
    df_exact = sp.simplify(sp.diff(f_expr, x))
    df_corr = (eta - 2 * eta * (eta * x / sig) ** 2) * sp.exp(-((eta * x / sig) ** 2))
    df_paper = (eta + 2 * eta * (eta * x / sig) ** 2) * sp.exp(-((eta * x / sig) ** 2))
    assert sp.simplify(df_corr - df_exact) == 0
    eq14_discrepancy = sp.simplify(df_paper - df_exact)
    assert sp.simplify(eq14_discrepancy - 4 * eta * (eta * x / sig) ** 2 * sp.exp(-((eta * x / sig) ** 2))) == 0
    assert sp.simplify(df_exact.subs(x, sig / eta) + eta * sp.exp(-1)) == 0
    assert sp.simplify(df_paper.subs(x, sig / eta) - 3 * eta * sp.exp(-1)) == 0
    assert sp.simplify(f_expr.subs(x, sig / (sp.sqrt(2) * eta)) - sig / sp.sqrt(2 * sp.E)) == 0
    assert sp.simplify(df_exact.subs(x, sp.sqrt(sp.Rational(3, 2)) * sig / eta) + 2 * eta * sp.exp(-sp.Rational(3, 2))) == 0

    # ------------------------------------------------------------------
    # 2. Eqs. (7)-(10) exact 4D-to-1D equilibrium reduction
    # ------------------------------------------------------------------
    a1, a2, c1, c2, d1, d2 = sp.symbols("a1 a2 c1 c2 d1 d2", real=True)
    b11, b12, b21, b22 = sp.symbols("b11 b12 b21 b22", real=True)
    x1, x2, y1, y2, fx1, fx2 = sp.symbols("x1 x2 y1 y2 fx1 fx2", real=True)
    eq1 = -a1 * x1 + b11 * fx1 + b12 * fx2 + y1
    eq2 = -a2 * x2 + b21 * fx1 + b22 * fx2 + y2
    eq3 = -c1 * y1 - d1 * fx1
    eq4 = -c2 * y2 - d2 * fx2
    y1_e = -d1 / c1 * fx1
    y2_e = -d2 / c2 * fx2
    x2_e = (a1 / (a2 * b12)) * (b22 - d2 / c2) * x1 - (fx1 / (a2 * b12)) * (
        (b11 - d1 / c1) * (b22 - d2 / c2) - b12 * b21
    )
    S_expr = -a1 * x1 + b11 * fx1 + b12 * fx2 - (d1 / c1) * fx1
    assert sp.simplify(eq1.subs(y1, y1_e) - S_expr) == 0
    assert sp.simplify(eq2.subs({x2: x2_e, y2: y2_e}) - ((b22 - d2 / c2) / b12) * S_expr) == 0
    assert sp.simplify(eq3.subs(y1, y1_e)) == 0
    assert sp.simplify(eq4.subs(y2, y2_e)) == 0

    # ------------------------------------------------------------------
    # 3. Eqs. (11)-(13) Jacobian, Schur factorization & Eq. (13) erratum
    # ------------------------------------------------------------------
    g1, g2, lam = sp.symbols("g1 g2 lam", real=True)
    J = sp.Matrix([
        [-a1 + b11 * g1, b12 * g2, 1, 0],
        [b21 * g1, -a2 + b22 * g2, 0, 1],
        [-d1 * g1, 0, -c1, 0],
        [0, -d2 * g2, 0, -c2],
    ])
    char_det = sp.expand((J - lam * sp.eye(4)).det())
    schur_form = (
        ((lam + a1 - b11 * g1) * (lam + c1) + d1 * g1)
        * ((lam + a2 - b22 * g2) * (lam + c2) + d2 * g2)
        - b12 * b21 * g1 * g2 * (lam + c1) * (lam + c2)
    )
    assert sp.expand(char_det - schur_form) == 0
    poly_lam = sp.Poly(char_det, lam)
    al4_t, al3_t, al2_t, al1_t, al0_t = [sp.expand(poly_lam.nth(k)) for k in (4, 3, 2, 1, 0)]

    al3_p = a1 + a2 + c1 + c2 - b11 * g1 - b22 * g2
    al2_p = (
        a1 * a2 + a1 * c1 + a1 * c2 + a2 * c1 + a2 * c2 + c1 * c2 + d1 * g1 + d2 * g2
        - a2 * b11 * g1 - a1 * b22 * g2 - b11 * c1 * g1 - b11 * c2 * g1
        - b22 * c1 * g2 - b22 * c2 * g2 + b11 * b22 * g1 * g2 - b12 * b21 * g1 * g2
    )
    al1_p = (
        a1 * a2 * c1 + a1 * a2 * c2 + a1 * c1 * c2 + a2 * c1 * c2
        + a2 * d1 * g1 + a1 * d2 * g2 + c2 * d1 * g1 + c1 * d2 * g2
        - a2 * b11 * c1 * g1 - a2 * b11 * c2 * g1 - a1 * b22 * c1 * g2 - a1 * b22 * c2 * g2
        - b11 * c1 * c2 * g1 - b22 * c1 * c2 * g2 - b11 * d2 * g1 * g2 + b22 * d1 * g1 * g2
        + b11 * b22 * c1 * g1 * g2 - b12 * b21 * c1 * g1 * g2
        + b11 * b22 * c2 * g1 * g2 - b12 * b21 * c2 * g1 * g2
    )
    al0_p = (
        a1 * a2 * c1 * c2 + a1 * c1 * d2 * g2 + a2 * c2 * d1 * g1 + d1 * d2 * g1 * g2
        - a2 * b11 * c1 * c2 * g1 - a1 * b22 * c1 * c2 * g2 - b11 * c1 * d2 * g1 * g2
        - b22 * c2 * d1 * g1 * g2 + b11 * b22 * c1 * c2 * g1 * g2 - b12 * b21 * c1 * c2 * g1 * g2
    )
    assert al4_t == 1
    assert sp.expand(al3_p - al3_t) == 0
    assert sp.expand(al2_p - al2_t) == 0
    assert sp.expand(al0_p - al0_t) == 0
    eq13_al1_diff = sp.expand(al1_p - al1_t)
    assert sp.expand(eq13_al1_diff - 2 * b22 * d1 * g1 * g2) == 0

    # Benchmark counterexample at P0, d1 = 0.196:
    subs_bench = {
        a1: sp.Rational(1, 10), a2: sp.Rational(1, 10),
        c1: sp.Rational(1, 10), c2: sp.Rational(1, 10),
        b11: sp.Rational(-1, 10), b12: sp.Rational(14, 5),
        b21: sp.Rational(-1, 10), b22: sp.Integer(4),
        d2: sp.Rational(3, 10),
    }
    al1_err_P0_196 = sp.simplify(eq13_al1_diff.subs({**subs_bench, d1: sp.Rational(196, 1000), g1: 10, g2: 10}))
    assert al1_err_P0_196 == sp.Rational(784, 5)

    # Exact slope-determinant identity: dS/dx1 = -det(J) / (a2*c1*c2)
    dx2_dx1 = (a1 / (a2 * b12)) * (b22 - d2 / c2) - (g1 / (a2 * b12)) * (
        (b11 - d1 / c1) * (b22 - d2 / c2) - b12 * b21
    )
    dS_dx1 = -a1 + (b11 - d1 / c1) * g1 + b12 * g2 * dx2_dx1
    assert sp.simplify(dS_dx1 + al0_t / (a2 * c1 * c2)) == 0

    # Decoupling at g1 = 0
    assert sp.expand(char_det.subs(g1, 0) - (lam + a1) * (lam + c1) * ((lam + a2 - b22 * g2) * (lam + c2) + d2 * g2)) == 0

    # ------------------------------------------------------------------
    # 4. 4th-degree complex Routh-Hurwitz sum-of-squares elimination
    # ------------------------------------------------------------------
    u, v, A3s, A2s, A1s, A0s = sp.symbols("u v A3s A2s A1s A0s", real=True)
    z_c = u + sp.I * v
    Pz = sp.expand(z_c ** 4 + A3s * z_c ** 3 + A2s * z_c ** 2 + A1s * z_c + A0s)
    ReP = sp.re(Pz)
    ImP_div_v = sp.simplify(sp.im(Pz) / v)
    v2_expr = sp.solve(ImP_div_v, v ** 2)[0]
    D2s = A3s * A2s - A1s
    D3s = A3s * A2s * A1s - A1s ** 2 - A3s ** 2 * A0s
    elim_lhs = sp.expand(-sp.cancel(A3s ** 2 * (4 * u + A3s) ** 2 * ReP.subs(v ** 2, v2_expr)))
    elim_sos = (
        64 * A3s ** 2 * u ** 6
        + 96 * A3s ** 3 * u ** 5
        + (32 * D2s * A3s + 32 * A1s * A3s + 48 * A3s ** 4) * u ** 4
        + (32 * D2s * A3s ** 2 + 32 * A1s * A3s ** 2 + 8 * A3s ** 5) * u ** 3
        + (4 * (D2s - A1s) ** 2 + 8 * D2s * A3s ** 3 + 16 * D3s + 12 * A1s * A3s ** 3) * u ** 2
        + (2 * A3s * (D2s - A1s) ** 2 + 8 * D3s * A3s + 2 * A1s * A3s ** 4) * u
        + D3s * A3s ** 2
    )
    assert sp.expand(elim_lhs - elim_sos) == 0

    # ------------------------------------------------------------------
    # 5. Global benchmark Hurwitz box (d1 in [9/500, 1], g1 >= -1/1000, g2 <= 0)
    # ------------------------------------------------------------------
    s_b, h_b, w_b, z_b = sp.symbols("s_b h_b w_b z_b", nonnegative=True)
    d1_bern = sp.Rational(9, 500) * w_b + z_b
    subs_box = {**subs_bench, d1: d1_bern, g1: s_b - sp.Rational(1, 1000), g2: -h_b}
    A3_int = 3999 + 40000 * h_b + 1000 * s_b
    A2_int = (
        29485 * z_b + 29976 * w_b + 449940 * h_b * z_b + 449940 * h_b * w_b
        + 515000 * s_b * z_b + 24000 * s_b * w_b + 60000 * s_b * h_b * z_b + 60000 * s_b * h_b * w_b
    )
    A1_int = (
        18985 * z_b + 19967 * w_b + 280030 * h_b * z_b + 299670 * h_b * w_b
        + 1015000 * s_b * z_b + 33000 * s_b * w_b + 19970000 * s_b * h_b * z_b + 330000 * s_b * h_b * w_b
    )
    A0_int = (
        4495 * z_b + 4986 * w_b + 45090 * h_b * z_b + 50000 * h_b * w_b
        + 505000 * s_b * z_b + 14000 * s_b * w_b + 4910000 * s_b * h_b * z_b
    )
    assert sp.expand((10000 * al3_t.subs(subs_box) - A3_int).subs(z_b, 1 - w_b)) == 0
    assert sp.expand((500000 * al2_t.subs(subs_box) - A2_int).subs(z_b, 1 - w_b)) == 0
    assert sp.expand((5000000 * al1_t.subs(subs_box) - A1_int).subs(z_b, 1 - w_b)) == 0
    assert sp.expand((50000000 * al0_t.subs(subs_box) - A0_int).subs(z_b, 1 - w_b)) == 0
    D3_bern = sp.Poly(sp.expand(A3_int * A2_int * A1_int - 1000 * A1_int ** 2 - 5 * A3_int ** 2 * A0_int * (w_b + z_b)), s_b, h_b, w_b, z_b)
    assert len(D3_bern.terms()) == 45
    assert all(c > 0 for _, c in D3_bern.terms())

    # ------------------------------------------------------------------
    # 6. Origin pitchfork threshold & Section 2.2 equilibrium-count audit
    # ------------------------------------------------------------------
    al0_P0 = sp.simplify(al0_t.subs({**subs_bench, g1: 10, g2: 10}))
    assert sp.simplify(al0_P0 - (1711 - 99000 * d1) / 10000) == 0
    d1_pf = sp.Rational(1711, 99000)
    assert al0_P0.subs(d1, d1_pf) == 0

    def f_num(xv):
        return 10.0 * xv * math.exp(-500.0 * xv * xv)

    def df_true_num(xv):
        return 10.0 * (1.0 - 1000.0 * xv * xv) * math.exp(-500.0 * xv * xv)

    def df_paper_num(xv):
        return 10.0 * (1.0 + 1000.0 * xv * xv) * math.exp(-500.0 * xv * xv)

    def x2_num(x1v, d1v):
        return (5.0 / 14.0) * x1v + (25.0 / 7.0) * (10.0 * d1v - 0.18) * f_num(x1v)

    def S_num(x1v, d1v):
        return -0.1 * x1v - (0.1 + 10.0 * d1v) * f_num(x1v) + 2.8 * f_num(x2_num(x1v, d1v))

    def find_roots(d1v):
        xs = np.linspace(-0.5, 0.5, 200001)
        vals = np.array([S_num(xv, d1v) for xv in xs])
        roots = []
        for i in range(len(xs) - 1):
            if vals[i] == 0.0:
                roots.append(float(xs[i]))
            elif vals[i] * vals[i + 1] < 0.0:
                roots.append(float(brentq(S_num, xs[i], xs[i + 1], args=(d1v,), xtol=1e-14)))
        return roots

    roots_001 = find_roots(0.01)
    roots_002 = find_roots(0.02)
    assert len(roots_001) == 5, f"Expected 5 roots at d1=0.01, got {len(roots_001)}"
    assert len(roots_002) == 3, f"Expected 3 roots at d1=0.02, got {len(roots_002)}"

    def min_S_mid(d1v):
        res = minimize_scalar(lambda xv: S_num(xv, d1v), bounds=(0.001, 0.15), method="bounded", options={"xatol": 1e-14})
        return float(res.fun)

    d1_fold = float(brentq(min_S_mid, 0.028, 0.029, xtol=1e-14))
    assert 0.02833 < d1_fold < 0.02835

    # ------------------------------------------------------------------
    # 7. Complete Table 2 audit across all four d1 in {0.196, 0.2089, 0.25, 0.28}
    # ------------------------------------------------------------------
    def J_num(g1v, g2v, d1v):
        return np.array([
            [-0.1 - 0.1 * g1v, 2.8 * g2v, 1.0, 0.0],
            [-0.1 * g1v, -0.1 + 4.0 * g2v, 0.0, 1.0],
            [-d1v * g1v, 0.0, -0.1, 0.0],
            [0.0, -0.3 * g2v, 0.0, -0.1],
        ])

    table2_audit = {}
    for d1v in (0.196, 0.2089, 0.25, 0.28):
        roots = find_roots(d1v)
        assert len(roots) == 7
        pos_roots = sorted(r for r in roots if r > 1e-12)
        assert len(pos_roots) == 3
        r5, r3, r1 = pos_roots
        # Check stability of P0, P5 (stable focus-node), P3 (real saddle), P1 (stable node)
        eigs_P0 = np.linalg.eigvals(J_num(df_true_num(0.0), df_true_num(0.0), d1v))
        eigs_P5_true = np.linalg.eigvals(J_num(df_true_num(r5), df_true_num(x2_num(r5, d1v)), d1v))
        eigs_P3_true = np.linalg.eigvals(J_num(df_true_num(r3), df_true_num(x2_num(r3, d1v)), d1v))
        eigs_P1_true = np.linalg.eigvals(J_num(df_true_num(r1), df_true_num(x2_num(r1, d1v)), d1v))
        eigs_P5_paper = np.linalg.eigvals(J_num(df_paper_num(r5), df_paper_num(x2_num(r5, d1v)), d1v))
        eigs_P1_paper = np.linalg.eigvals(J_num(df_paper_num(r1), df_paper_num(x2_num(r1, d1v)), d1v))
        # True stability assertions:
        assert max(eigs_P0.real) > 39.0
        assert max(eigs_P5_true.real) < -0.02  # P5, P6 strictly Hurwitz stable!
        assert max(eigs_P1_true.real) < -0.02  # P1, P2 strictly Hurwitz stable!
        assert max(abs(eigs_P1_true.imag)) < 1e-10  # P1, P2 real stable nodes!
        assert max(abs(eigs_P3_true.imag)) < 1e-10  # P3, P4 real index-1 saddles (NOT saddle-foci)!
        assert sum(eigs_P3_true.real > 0) == 1 and sum(eigs_P3_true.real < 0) == 3
        # Erroneous Eq. (14) spurious instability assertions:
        assert max(eigs_P5_paper.real) > 3.5
        assert max(eigs_P1_paper.real) > 3.8
        table2_audit[str(d1v)] = {
            "num_equilibria": 7,
            "num_hurwitz_stable": 4,
            "num_unstable": 3,
            "P1_max_real_eig_true": round(float(max(eigs_P1_true.real)), 6),
            "P1_max_real_eig_paper_eq14": round(float(max(eigs_P1_paper.real)), 6),
            "P5_max_real_eig_true": round(float(max(eigs_P5_true.real)), 6),
            "P5_max_real_eig_paper_eq14": round(float(max(eigs_P5_paper.real)), 6),
            "P3_all_real_eigs_true": True,
        }

    # Direct autonomous ODE verification of local asymptotic stability of P1 and P5 at d1 = 0.196
    roots_196 = sorted(r for r in find_roots(0.196) if r > 1e-12)
    r5_196, _, r1_196 = roots_196

    def rhs_auto(_, state):
        x1v, x2v, y1v, y2v = state
        return [
            -0.1 * x1v - 0.1 * f_num(x1v) + 2.8 * f_num(x2v) + y1v,
            -0.1 * x2v - 0.1 * f_num(x1v) + 4.0 * f_num(x2v) + y2v,
            -0.1 * y1v - 0.196 * f_num(x1v),
            -0.1 * y2v - 0.3 * f_num(x2v),
        ]

    ode_contraction = {}
    for label, x1e in (("P1", r1_196), ("P5", r5_196)):
        x2e = x2_num(x1e, 0.196)
        pt = np.array([x1e, x2e, -1.96 * f_num(x1e), -3.0 * f_num(x2e)])
        init = pt + np.array([1e-3, -1e-3, 1e-3, -1e-3])
        sol = solve_ivp(rhs_auto, [0.0, 500.0], init, rtol=1e-11, atol=1e-13)
        d0 = float(np.linalg.norm(init - pt))
        dT = float(np.linalg.norm(sol.y[:, -1] - pt))
        assert dT < 1e-5 * d0
        ode_contraction[label] = {"dist_0": round(d0, 6), "dist_500": float(f"{dT:.3e}")}

    # ------------------------------------------------------------------
    # 8. Global dissipativity absorbing box radii at d1 = 0.196, Im = 0.2
    # ------------------------------------------------------------------
    Mf = math.sqrt(0.2) / math.sqrt(2.0 * math.e)
    Ry1 = (0.196 / 0.1) * Mf
    Ry2 = (0.3 / 0.1) * Mf
    Rx1 = ((0.1 + 2.8) * Mf + Ry1 + 0.2) / 0.1
    Rx2 = ((0.1 + 4.0) * Mf + Ry2) / 0.1
    assert 0.19 < Mf < 0.192

    # ------------------------------------------------------------------
    # 9. Eqs. (15)-(16) analog circuit scaling & two factor-of-10 errata
    # ------------------------------------------------------------------
    R_sym, C_sym = sp.symbols("R C", positive=True)
    R_val = sp.Integer(10_000)       # 10 kOhm
    C_val = sp.Rational(1, 10 ** 8)  # 10 nF
    RC_val = R_val * C_val
    assert RC_val == sp.Rational(1, 10_000)
    assert R_val / sp.Rational(1, 10) == 100_000          # R1, R2, R4, R5, R7, R8 = 100 kOhm
    assert R_val / sp.Rational(14, 5) == sp.Rational(25_000, 7)  # R3 ~= 3.571 kOhm
    assert R_val / sp.Integer(4) == 2_500                 # R6 = 2.5 kOhm
    R9_exact = R_val / sp.Rational(3, 10)
    f1_exact = sp.Rational(2, 10) / RC_val
    assert R9_exact == sp.Rational(100_000, 3)            # 33.333 kOhm != published 3.33 kOhm!
    assert R9_exact != 3_330
    assert f1_exact == 2_000                              # 2 kHz != published 20 kHz!
    assert f1_exact != 20_000

    # Assemble canonical certificate payload
    payload = {
        "problem_id": "multistability-circuit-implementation-tabu-l-00521021061303",
        "tool": "SymPy + Python",
        "verified": True,
        "checks": {
            "activation_deriv_and_eq14_sign_erratum": True,
            "eq14_discrepancy_symbolic": str(eq14_discrepancy),
            "equilibrium_reduction_eq7_to_eq10_exact": True,
            "jacobian_schur_factorization_and_decoupling": True,
            "eq13_alpha1_sign_erratum_symbolic": str(eq13_al1_diff),
            "eq13_alpha1_erratum_at_P0_d1_0196": str(al1_err_P0_196),
            "equilibrium_slope_minus_detJ_identity": True,
            "routh_hurwitz_quartic_sos_elimination": True,
            "benchmark_45term_bernstein_hurwitz_box": True,
            "origin_pitchfork_threshold_d1_exact": str(d1_pf),
            "fold_bifurcation_threshold_d1_numeric": round(d1_fold, 10),
            "equilibrium_count_d1_001_refutes_paper": len(roots_001),
            "equilibrium_count_d1_002": len(roots_002),
            "table2_four_d1_stability_audit": table2_audit,
            "autonomous_ode_attraction_d1_0196": ode_contraction,
            "absorbing_box_radii_d1_0196": {
                "Mf": round(Mf, 6),
                "Ry1": round(Ry1, 6),
                "Ry2": round(Ry2, 6),
                "Rx1": round(Rx1, 6),
                "Rx2": round(Rx2, 6),
            },
            "circuit_eq16_exact_R9_ohm": str(R9_exact),
            "circuit_eq16_published_R9_ohm": 3330,
            "circuit_eq16_exact_f1_hz": str(f1_exact),
            "circuit_eq16_published_f1_hz": 20000,
        },
    }
    canonical = json.dumps(payload, sort_keys=True, indent=2)
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, sort_keys=True, indent=2)
        f.write("\n")
    print(f"OK TabuLearningTwoNeuronMultistability verified ({len(payload['checks'])} checks); sha256 = {payload['sha256']}")


if __name__ == "__main__":
    main()
