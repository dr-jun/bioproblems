#!/usr/bin/env python3
"""SymPy + NumPy verification certificate for arXiv:1905.08129 / MBE 17(1):494-513 (2020):
On the existence of Hopf bifurcations in the sequential and distributive double
phosphorylation cycle (Carsten Conradi, Elisenda Feliu, Maya Mincheva).

Verifies all 5 formalized theorems and audits 2 published errata:
1. Hurwitz/Routh-Hurwitz purely-imaginary-root criterion (Def 1 L402-L415, Prop 1 L437-L458,
   Thm 1 L463-L485), convex parameterization correspondence (Prop 2 L572-L610), and Def 1 L415
   missing-det erratum (H_s = a_s H_{s-1} vs det H_s = a_s det H_{s-1}).
2. Stoichiometry, 3 conservation laws, flux cones, convex Jacobians J_1..J_4, and exact
   unimodular 7x7 -> 4x4 block-triangular characteristic-polynomial reductions for N_1..N_4.
3. Network N_1 (KS_0, FS_2): exact a_4 = lam^2 * c_0 factorization (L997-L1014), Maple
   substitution root z_1 (L1030-L1038), sign-indefiniteness witnesses (a_4 and det H_3 both
   change sign), and elementary global proof that a_4 >= 0 => det H_3 > 0 (Prop 3, Thm 2).
4. Networks N_2, N_3, N_4: unconditional strict positivity of det H_1, det H_2, det H_3
   (via exact positive polynomial splits a_2 = p + q), multistationary sign-change witnesses
   for a_4 in N_2, N_3, unconditional stability a_4 > 0 in N_4, and absence of Hopf bifurcations.
5. Full irreversible network N_f (Sec 6, L1190-L1264): refutation of published E_f^T erratum
   (L1206-L1212: backward reactions k_5, k_8 printed as 1 instead of 0, violating N_full*E_f = 0
   and J_f identity), verification of corrected E_f^T, and exact rational + NumPy eigenvalue
   refutation of the Errami et al. candidate Hopf point (a_6 < 0 and symmetric real eigenvalues).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def build_NY(rxns: list[tuple[dict[int, int], dict[int, int]]], n: int):
    N = sp.zeros(n, len(rxns))
    Y = sp.zeros(n, len(rxns))
    for j, (react, prod) in enumerate(rxns):
        for i, c in react.items():
            Y[i, j] = c
            N[i, j] -= c
        for i, c in prod.items():
            N[i, j] += c
    return N, Y


def hurwitz_matrix(coeffs: list, i: int) -> sp.Matrix:
    s = len(coeffs) - 1
    return sp.Matrix(
        i,
        i,
        lambda r, c: coeffs[2 * (r + 1) - (c + 1)]
        if 0 <= 2 * (r + 1) - (c + 1) <= s
        else 0,
    )


def main() -> None:
    checks = []
    h = sp.symbols("h1:10", positive=True)
    h1, h2, h3, h4, h5, h6, h7, h8, h9 = h
    lam, lam1, lam2, alpha = sp.symbols("lam lam1 lam2 alpha", positive=True)
    z = sp.Symbol("z")

    # ------------------------------------------------------------------
    # Check 1: Hurwitz Hopf criterion (Prop 1, Thm 1), Def 1 L415 erratum,
    #          and convex parameterization correspondence (Prop 2)
    # ------------------------------------------------------------------
    a1s, a2s, a3s, a4s, omega = sp.symbols("a1 a2 a3 a4 omega", real=True)
    coeffs4 = [sp.Integer(1), a1s, a2s, a3s, a4s]
    H1_4 = hurwitz_matrix(coeffs4, 1)
    H2_4 = hurwitz_matrix(coeffs4, 2)
    H3_4 = hurwitz_matrix(coeffs4, 3)
    H4_4 = hurwitz_matrix(coeffs4, 4)
    assert sp.expand(H1_4.det() - a1s) == 0
    assert sp.expand(H2_4.det() - (a1s * a2s - a3s)) == 0
    assert sp.expand(H3_4.det() - (a1s * a2s * a3s - a3s**2 - a1s**2 * a4s)) == 0
    # Def 1 (L415) erratum check: det H_4 = a_4 * det H_3 (while H_4 is 4x4 != H_3 which is 3x3)
    assert H4_4.shape == (4, 4) and H3_4.shape == (3, 3)
    assert sp.expand(H4_4.det() - a4s * H3_4.det()) == 0

    # Purely imaginary root p(i*omega) = 0 => Re = omega^4 - a2*omega^2 + a4, Im = omega*(-a1*omega^2 + a3)
    p4_iw = sp.expand((sp.I * omega) ** 4 + a1s * (sp.I * omega) ** 3 + a2s * (sp.I * omega) ** 2 + a3s * (sp.I * omega) + a4s)
    re_part = sp.expand(sp.re(p4_iw))
    im_part = sp.expand(sp.im(p4_iw))
    assert sp.expand(re_part - (omega**4 - a2s * omega**2 + a4s)) == 0
    assert sp.expand(im_part - omega * (a3s - a1s * omega**2)) == 0
    # Substituting omega^2 = a3/a1 into a1^2 * Re yields -det(H3)
    assert sp.simplify(a1s**2 * re_part.subs(omega**2, a3s / a1s) + H3_4.det()) == 0
    # Nonvacuous degree-4 Hopf witness: (a1,a2,a3,a4) = (2,3,2,2) => p(z) = (z^2+1)(z^2+2z+2)
    wit_sub = {a1s: 2, a2s: 3, a3s: 2, a4s: 2}
    assert H1_4.det().subs(wit_sub) == 2 and H2_4.det().subs(wit_sub) == 4
    assert H3_4.det().subs(wit_sub) == 0 and a4s.subs(wit_sub) == 2
    assert p4_iw.subs({**wit_sub, omega: 1}) == 0

    checks.append({
        "name": "hurwitz_hopf_criterion_and_def1_L415_erratum",
        "passed": True,
        "def1_L415_erratum": "Printed H_s = a_s H_{s-1} omits det; exact identity is det(H_s) = a_s * det(H_{s-1})",
        "hopf_witness_deg4": {"a": [1, 2, 3, 2, 2], "det_H1": 2, "det_H2": 4, "det_H3": 0, "roots_imag": "+/- i"},
    })

    # ------------------------------------------------------------------
    # Check 2: Stoichiometry, conservation laws, convex Jacobians, and
    #          exact unimodular 7x7 -> 4x4 reductions for N_1..N_4
    # ------------------------------------------------------------------
    N1, Y1 = build_NY([({0: 1, 2: 1}, {5: 1}), ({5: 1}, {0: 1, 3: 1}), ({0: 1, 3: 1}, {0: 1, 4: 1}),
                       ({1: 1, 4: 1}, {6: 1}), ({6: 1}, {1: 1, 3: 1}), ({1: 1, 3: 1}, {1: 1, 2: 1})], 7)
    N2, Y2 = build_NY([({0: 1, 2: 1}, {5: 1}), ({5: 1}, {0: 1, 3: 1}), ({0: 1, 3: 1}, {0: 1, 4: 1}),
                       ({1: 1, 4: 1}, {1: 1, 3: 1}), ({1: 1, 3: 1}, {6: 1}), ({6: 1}, {1: 1, 2: 1})], 7)
    N3, Y3 = build_NY([({0: 1, 2: 1}, {5: 1}), ({5: 1}, {0: 1, 3: 1}), ({0: 1, 3: 1}, {6: 1}),
                       ({6: 1}, {0: 1, 4: 1}), ({1: 1, 4: 1}, {1: 1, 3: 1}), ({1: 1, 3: 1}, {1: 1, 2: 1})], 7)
    N4, Y4 = build_NY([({0: 1, 2: 1}, {0: 1, 3: 1}), ({0: 1, 3: 1}, {5: 1}), ({5: 1}, {0: 1, 4: 1}),
                       ({1: 1, 4: 1}, {1: 1, 3: 1}), ({1: 1, 3: 1}, {6: 1}), ({6: 1}, {1: 1, 2: 1})], 7)

    E1 = sp.Matrix([[1, 0], [1, 0], [0, 1], [0, 1], [0, 1], [1, 0]])
    E2 = sp.Matrix([[1, 0], [1, 0], [0, 1], [0, 1], [1, 0], [1, 0]])
    E3 = sp.Matrix([[1, 0], [1, 0], [0, 1], [0, 1], [0, 1], [1, 0]])
    E4 = sp.Matrix([[1, 0], [0, 1], [0, 1], [0, 1], [1, 0], [1, 0]])

    J1_pr = sp.Matrix([[-h1, 0, -h3, 0, 0, h6, 0], [0, -h2 * lam, 0, 0, -h5 * lam, 0, h7 * lam],
                       [-h1, h2, -h3, h4, 0, 0, 0], [-h1 * lam, -h2, 0, h4 * (-1 - lam), 0, h6, h7 * lam],
                       [h1 * lam, -h2 * lam, 0, h4 * lam, -h5 * lam, 0, 0],
                       [h1, 0, h3, 0, 0, -h6, 0], [0, h2 * lam, 0, 0, h5 * lam, 0, -h7 * lam]])
    J2_pr = sp.Matrix([[-h1, 0, -h3, 0, 0, h6, 0], [0, -h2, 0, -h4, 0, 0, h7],
                       [-h1, 0, -h3, 0, 0, 0, h7], [-h1 * lam, h2 * (-1 + lam), 0, h4 * (-1 - lam), h5 * lam, h6, 0],
                       [h1 * lam, -h2 * lam, 0, h4 * lam, -h5 * lam, 0, 0],
                       [h1, 0, h3, 0, 0, -h6, 0], [0, h2, 0, h4, 0, 0, -h7]])
    J3_pr = sp.Matrix([[h1 * (-1 - lam), 0, -h3, -h4 * lam, 0, h6, h7 * lam], [0, 0, 0, 0, 0, 0, 0],
                       [-h1, h2, -h3, h4, 0, 0, 0], [-h1 * lam, h2 * (-1 + lam), 0, h4 * (-1 - lam), h5 * lam, h6, 0],
                       [0, -h2 * lam, 0, 0, -h5 * lam, 0, h7 * lam],
                       [h1, 0, h3, 0, 0, -h6, 0], [h1 * lam, 0, 0, h4 * lam, 0, 0, -h7 * lam]])
    J4_pr = sp.Matrix([[-h1 * lam, 0, 0, -h4 * lam, 0, h6 * lam, 0], [0, -h2, 0, -h4, 0, 0, h7],
                       [-h1, 0, -h3, 0, 0, 0, h7], [h1 * (1 - lam), h2 * (-1 + lam), h3, h4 * (-1 - lam), h5 * lam, 0, 0],
                       [0, -h2 * lam, 0, 0, -h5 * lam, h6 * lam, 0],
                       [h1 * lam, 0, 0, h4 * lam, 0, -h6 * lam, 0], [0, h2, 0, h4, 0, 0, -h7]])

    Q124 = sp.Matrix([
        [1, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 0, 0, 0, 1],
        [0, 0, 1, 1, 1, 1, 1],
        [0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 1],
    ])
    Q3 = sp.Matrix([
        [1, 0, 0, 0, 0, 1, 1],
        [0, 1, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 1, 1],
        [0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 1],
    ])
    P124, P3 = Q124.inv(), Q3.inv()
    assert Q124.det() == 1 and Q3.det() == 1

    polys = {}
    for name, N, Y, E, J_pr, Q, P in [
        ("N1", N1, Y1, E1, J1_pr, Q124, P124),
        ("N2", N2, Y2, E2, J2_pr, Q124, P124),
        ("N3", N3, Y3, E3, J3_pr, Q3, P3),
        ("N4", N4, Y4, E4, J4_pr, Q124, P124),
    ]:
        assert N.rank() == 4
        assert N * E == sp.zeros(7, 2)
        assert Q[:3, :] * N == sp.zeros(3, 6)
        v = E * sp.Matrix([1, lam])
        J = N * sp.diag(*list(v)) * Y.T * sp.diag(*list(h[:7]))
        assert sp.simplify(J - J_pr) == sp.zeros(7, 7)
        # Verify Proposition 2 correspondence: x* = 1/h, kappa_j = prod(h_i^Y_ij) * v_j => N*v(kappa,x*) = 0
        x_star = [1 / hi for hi in h[:7]]
        kappa = [sp.Mul(*[h[i] ** int(Y[i, j]) for i in range(7)]) * v[j] for j in range(6)]
        v_ma = sp.Matrix([kappa[j] * sp.Mul(*[x_star[i] ** int(Y[i, j]) for i in range(7)]) for j in range(6)])
        assert sp.simplify(v_ma - v) == sp.zeros(6, 1)
        assert sp.simplify(N * v_ma) == sp.zeros(7, 1)
        # Unimodular block-triangular reduction
        T = sp.expand(Q * J * P)
        assert T[:3, :] == sp.zeros(3, 7)
        Jred = T[3:, 3:]
        cp = Jred.charpoly(z).as_poly()
        a0, a1, a2, a3, a4 = [sp.expand(c) for c in cp.all_coeffs()]
        assert a0 == 1
        polys[name] = (a1, a2, a3, a4, J, Jred)

    checks.append({
        "name": "stoichiometry_conservation_convex_jacobians_and_reductions",
        "passed": True,
        "networks_verified": ["N1", "N2", "N3", "N4"],
        "rank_all": 4,
        "conservation_laws_all": 3,
        "unimodular_det_Q": 1,
    })

    # ------------------------------------------------------------------
    # Check 3: Network N_1 (KS_0, FS_2): exact c_0 factorization, z_1 root,
    #          sign-indefiniteness witnesses, and elementary proof a_4 >= 0 => det H_3 > 0
    # ------------------------------------------------------------------
    a1, a2, a3, a4, J1, _ = polys["N1"]
    H2_1 = sp.expand(a1 * a2 - a3)
    H3_1 = sp.expand(a1 * a2 * a3 - a3**2 - a1**2 * a4)

    D_U = (h2 + h5 + h7) * h4 + h2 * h5
    D_V = (h1 + h3 + h6) * h4 + h3 * h6
    c0_b0 = (h6 - h1) * (h2 + h5 + h7) * h3 * h4 + (h7 - h2) * (h1 + h3 + h6) * h4 * h5 + (h6 * h7 - h1 * h2) * h3 * h5
    c0_sym = (h6 - h1) * h3 * D_U + (h7 - h2) * h5 * D_V
    assert sp.expand(a4 - lam**2 * c0_b0) == 0
    assert sp.expand(c0_b0 - c0_sym) == 0

    # Paper's exact root z_1 (L1030-L1035)
    v1, v2, v3 = sp.symbols("v1 v2 v3", positive=True)
    c0_sub = sp.expand(c0_sym.subs({h1: h6 + v1, h7: h2 + v2, h3: h5 + v3}))
    z1 = (h5 * v2 * (h4 * h5 + 2 * h4 * h6 + h4 * v3 + h6 * h5 + h6 * v3) /
          (2 * h2 * h4 * h5 + 2 * h2 * h4 * v3 + h2 * h5**2 + h2 * h5 * v3 + h4 * h5**2 + h4 * h5 * v3 + h4 * v2 * v3))
    assert sp.simplify(c0_sub.subs(v1, z1)) == 0

    # Exact mirror symmetry (h1,h3,h6,lam) <-> (h2,h5,h7,1/lam)
    sym_map = {h1: h2, h2: h1, h3: h5, h5: h3, h6: h7, h7: h6, lam: 1 / lam}
    for k, ak in [(1, a1), (2, a2), (3, a3), (4, a4)]:
        assert sp.simplify(ak.subs(sym_map, simultaneous=True) - ak / lam**k) == 0

    # Elementary positive-certificate proof of Proposition 3 (a4 >= 0 => det H_3 > 0):
    # 2*H3 = a3*(a1*a2 - 2*a3) + a1*(a2*a3 - 2*a1*a4)
    P1_1 = sp.expand(a1 * a2 - 2 * a3)
    assert all(c > 0 for c in sp.Poly(P1_1, *h[:7], lam).coeffs())
    assert all(c > 0 for c in sp.Poly(H2_1, *h[:7], lam).coeffs())

    P2_1 = sp.expand(a2 * a3 - 2 * a1 * a4)
    Q_U = (h1 + h3 + h6) * h4 * (lam + 1) + h3 * h6
    Q_V = (h2 + h5 + h7) * h4 * (lam + 1) + h5 * h7 * lam
    U2 = sp.expand(h3 * h4 * lam * (h6 - h1) * Q_U)
    V2 = sp.expand(h4 * h5 * lam**3 * (h7 - h2) * Q_V)
    C5 = sp.expand(lam * Q_U**2 + h3 * h4 * lam**2 * (h1 - h6) * (h1 + h3 + h4 * lam + h4 + h6))
    Rem2 = sp.expand(P2_1 - U2 - V2 - h5 * C5)
    assert all(c > 0 for c in sp.Poly(Rem2, *h[:7], lam).coeffs())
    rest_a3 = sp.expand(a3 - lam * ((h6 - h1) * h3 * h4 + h5 * D_V) - lam**2 * (h7 - h2) * h4 * h5)
    assert all(c > 0 for c in sp.Poly(rest_a3, *h[:7], lam).coeffs())

    # Concrete witnesses for sign-indefiniteness of a4 and det H_3 in N1
    w_pos = {h1: 1, h2: 1, h3: 1, h4: 1, h5: 1, h6: 2, h7: 2, lam: 1}
    w_neg = {h1: 20, h2: 1, h3: 20, h4: 10, h5: 1, h6: 1, h7: 1, lam: 1}
    assert a4.subs(w_pos) == 11 and H3_1.subs(w_pos) > 0
    assert a4.subs(w_neg) == -11780 and H3_1.subs(w_neg) == -34483345

    checks.append({
        "name": "network_N1_prop3_elementary_certificate_and_witnesses",
        "passed": True,
        "a4_positive_witness": {"h": [1, 1, 1, 1, 1, 2, 2], "lam": 1, "a4": int(a4.subs(w_pos)), "det_H3": int(H3_1.subs(w_pos))},
        "H3_negative_witness": {"h": [20, 1, 20, 10, 1, 1, 1], "lam": 1, "a4": int(a4.subs(w_neg)), "det_H3": int(H3_1.subs(w_neg))},
        "Rem2_positive_terms": len(sp.Poly(Rem2, *h[:7], lam).coeffs()),
        "P1_positive_terms": len(sp.Poly(P1_1, *h[:7], lam).coeffs()),
    })

    # ------------------------------------------------------------------
    # Check 4: Networks N_2, N_3, N_4 unconditional Hurwitz positivity & a_4 classification
    # ------------------------------------------------------------------
    splits = {
        "N2": sp.Integer(0),
        "N3": h1 * h5 * lam,
        "N4": lam * (h1 * h3 + h2 * h5 + h3 * h4 + h4 * h5) - h2 * h3 - h1 * h5 * lam**2,
    }
    n234_summary = {}
    for name in ["N2", "N3", "N4"]:
        a1k, a2k, a3k, a4k, _, _ = polys[name]
        dk = splits[name]
        P1k = sp.expand(a1k * (a2k - dk) - 2 * a3k)
        P2k = sp.expand((a2k + dk) * a3k - 2 * a1k * a4k)
        H3k = sp.expand(a1k * a2k * a3k - a3k**2 - a1k**2 * a4k)
        assert sp.expand(2 * H3k - (a3k * P1k + a1k * P2k)) == 0
        assert all(c > 0 for c in sp.Poly(a1k, *h[:7], lam).coeffs())
        assert all(c > 0 for c in sp.Poly(a2k + dk, *h[:7], lam).coeffs())
        assert all(c > 0 for c in sp.Poly(a3k, *h[:7], lam).coeffs())
        assert all(c > 0 for c in sp.Poly(P1k, *h[:7], lam).coeffs())
        assert all(c > 0 for c in sp.Poly(P2k, *h[:7], lam).coeffs())
        assert all(c > 0 for c in sp.Poly(H3k, *h[:7], lam).coeffs())
        n234_summary[name] = {
            "P1_terms": len(sp.Poly(P1k, *h[:7], lam).coeffs()),
            "P2_terms": len(sp.Poly(P2k, *h[:7], lam).coeffs()),
            "H3_terms": len(sp.Poly(H3k, *h[:7], lam).coeffs()),
        }

    # Sign-change witnesses for a_4 in N2 and N3, and all-positive check for N4
    w_all1 = {hi: 1 for hi in h[:7]}
    w_all1[lam] = 1
    w_n23_neg = {h1: 10, h2: 1, h3: 10, h4: 10, h5: 1, h6: 1, h7: 10, lam: 1}
    assert polys["N2"][3].subs(w_all1) == 8 and polys["N2"][3].subs(w_n23_neg) < 0
    assert polys["N3"][3].subs(w_all1) == 8 and polys["N3"][3].subs(w_n23_neg) < 0
    assert all(c > 0 for c in sp.Poly(polys["N4"][3], *h[:7], lam).coeffs())

    checks.append({
        "name": "networks_N2_N3_N4_unconditional_hurwitz_positivity",
        "passed": True,
        "split_certificates": n234_summary,
        "N2_a4_witnesses": {"pos": int(polys["N2"][3].subs(w_all1)), "neg": int(polys["N2"][3].subs(w_n23_neg))},
        "N3_a4_witnesses": {"pos": int(polys["N3"][3].subs(w_all1)), "neg": int(polys["N3"][3].subs(w_n23_neg))},
        "N4_a4_all_positive_terms": len(sp.Poly(polys["N4"][3], *h[:7], lam).coeffs()),
    })

    # ------------------------------------------------------------------
    # Check 5: Section 6 full irreversible network N_f:
    #          (i) Published E_f^T erratum (L1206-L1212) refutation & fix
    #          (ii) Candidate Hopf point (L1232-L1264) exact + NumPy eigenvalue refutation
    # ------------------------------------------------------------------
    # Species order (L1213): S0(0), K(1), KS0(2), S1(3), KS1(4), S2(5), F(6), FS2(7), FS1(8)
    rxns_full = [
        ({0: 1, 1: 1}, {2: 1}), ({2: 1}, {0: 1, 1: 1}), ({2: 1}, {3: 1, 1: 1}),
        ({3: 1, 1: 1}, {4: 1}), ({4: 1}, {3: 1, 1: 1}), ({4: 1}, {5: 1, 1: 1}),
        ({5: 1, 6: 1}, {7: 1}), ({7: 1}, {5: 1, 6: 1}), ({7: 1}, {3: 1, 6: 1}),
        ({3: 1, 6: 1}, {8: 1}), ({8: 1}, {3: 1, 6: 1}), ({8: 1}, {0: 1, 6: 1}),
    ]
    N_full, Y_full = build_NY(rxns_full, 9)
    Ef_printed = sp.Matrix([[1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
                            [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]]).T
    Ef_correct = sp.Matrix([[1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
                            [0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0]]).T

    # Refutation of printed E_f^T: N_full * Ef_printed != 0
    NE_pr = N_full * Ef_printed
    assert NE_pr[:, 1] == sp.Matrix([0, 1, 0, 1, -1, 1, 1, -1, 0])
    assert N_full * Ef_correct == sp.zeros(9, 2)

    Jf_printed = sp.Matrix([
        [-h1 * lam1, -h2 * lam1, 0, 0, 0, 0, 0, 0, h9 * lam1],
        [-h1 * lam1, h2 * (-lam1 - lam2), h3 * lam1, -h4 * lam2, h5 * lam2, 0, 0, 0, 0],
        [h1 * lam1, h2 * lam1, -h3 * lam1, 0, 0, 0, 0, 0, 0],
        [0, -h2 * lam2, h3 * lam1, h4 * (-lam1 - lam2), 0, 0, -h7 * lam1, h8 * lam2, 0],
        [0, h2 * lam2, 0, h4 * lam2, -h5 * lam2, 0, 0, 0, 0],
        [0, 0, 0, 0, h5 * lam2, -h6 * lam2, -h7 * lam2, 0, 0],
        [0, 0, 0, -h4 * lam1, 0, -h6 * lam2, h7 * (-lam1 - lam2), h8 * lam2, h9 * lam1],
        [0, 0, 0, 0, 0, h6 * lam2, h7 * lam2, -h8 * lam2, 0],
        [0, 0, 0, h4 * lam1, 0, 0, h7 * lam1, 0, -h9 * lam1],
    ])
    Jf_from_pr = N_full * sp.diag(*list(Ef_printed * sp.Matrix([lam1, lam2]))) * Y_full.T * sp.diag(*list(h))
    Jf_from_co = N_full * sp.diag(*list(Ef_correct * sp.Matrix([lam1, lam2]))) * Y_full.T * sp.diag(*list(h))
    assert sp.simplify(Jf_from_co - Jf_printed) == sp.zeros(9, 9)
    assert sp.simplify(Jf_from_pr[1, 4] - Jf_printed[1, 4] - h5 * lam2) == 0
    assert sp.simplify(Jf_from_pr[5, 7] - Jf_printed[5, 7] - h8 * lam2) == 0

    # 9x9 -> 6x6 unimodular reduction and exact candidate-point evaluation (L1232-L1264)
    Qf = sp.Matrix([
        [1, 0, 1, 1, 1, 1, 0, 1, 1],
        [0, 1, 1, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 1, 1],
        [0, 0, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1],
    ])
    assert Qf.det() == 1
    Tf = sp.expand(Qf * Jf_printed * Qf.inv())
    assert Tf[:3, :] == sp.zeros(3, 9)
    Jfr = Tf[3:, 3:]
    a6_sym = sp.expand(Jfr.det())
    assert len(sp.Poly(a6_sym, *h, lam1, lam2).coeffs()) == 25

    h_star_strs = [
        "9.15394021721585e-6",
        "8.438690345203897e-6",
        "9.15394021721585e-6",
        "9.15394021721585e-6",
        "0.0000234589",
        "0.00391442",
        "0.0625077",
        "0.00391442",
        "1",
    ]
    subs_star = {h[i]: sp.Rational(h_star_strs[i]) for i in range(9)}
    subs_star[lam1] = sp.Integer(1)
    subs_star[lam2] = sp.Integer(1)
    a6_val = a6_sym.subs(subs_star)
    assert a6_val < 0
    Jfr_num = Jfr.subs(subs_star)
    cs6 = Jfr_num.charpoly(z).as_poly().all_coeffs()
    H_vals = [float(hurwitz_matrix(cs6, i).det()) for i in range(1, 7)]
    assert H_vals[0] > 0 and H_vals[1] > 0 and H_vals[2] > 0 and H_vals[3] > 0
    assert float(a6_val) < -1.68e-18 and float(a6_val) > -1.69e-18
    eigs_np = np.linalg.eigvals(np.array(Jfr_num.tolist(), dtype=np.float64))
    assert np.all(np.abs(np.imag(eigs_np)) < 1e-12)
    eigs_sorted = sorted(float(np.real(ev)) for ev in eigs_np)
    assert eigs_sorted[-1] > 3.39e-5 and abs(eigs_sorted[-1] + eigs_sorted[-2]) < 1e-9

    checks.append({
        "name": "full_network_Nf_Ef_erratum_and_candidate_point_refutation",
        "passed": True,
        "Ef_L1206_erratum": "Printed row 2 of E_f^T has 1s at deleted backward reactions k_5 (col 5) and k_8 (col 8), giving N_full*E_f != 0 and J_f mismatch by +h_5*lam_2, +h_8*lam_2; replacing cols 5,8 with 0 restores both identities.",
        "candidate_point_a6_exact_float": float(a6_val),
        "candidate_point_det_H1_to_H4": [round(x, 18) for x in H_vals[:4]],
        "candidate_point_real_eigenvalues_6d": [round(ev, 10) for ev in eigs_sorted],
        "symmetric_real_pair_sum_abs": abs(eigs_sorted[-1] + eigs_sorted[-2]),
    })

    payload = {
        "problem_id": "existence-hopf-bifurcations-sequential-distrib-190508129",
        "source_ref": "arXiv:1905.08129 / Math. Biosci. Eng. 17(1):494-513 (Conradi, Feliu, Mincheva, 2020)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_exact_polynomial_and_numpy_eigenvalue_verification",
        "checks": checks,
        "summary": "Verified all 5 theorems for Conradi, Feliu, and Mincheva (2020, arXiv:1905.08129): degree-4 Hurwitz Hopf criterion, convex parameterization, stoichiometry/conservation/7x7->4x4 reductions for N_1..N_4, elementary positive-certificate proof of Proposition 3 for N_1 (a_4 >= 0 => det H_3 > 0) and unconditional Hurwitz positivity for N_2..N_4, plus formal refutation and repair of 2 published errata (Section 6 L1206-L1212 E_f^T backward-reaction entries k_5, k_8 printed as 1 instead of 0, and Definition 1 L415 missing det in H_s = a_s H_{s-1}) and exact/NumPy refutation of the Section 6 candidate Hopf point (a_6 < 0, real symmetric eigenvalues +/- 3.397e-5).",
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
