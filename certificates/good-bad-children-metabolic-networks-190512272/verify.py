#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:1905.12272 (Math. Biosci. Eng. 17(6):7621-7644, 2020):
Good and bad children in metabolic networks (Nicola Vassena, 2020).
Verifies Cauchy-Binet Child Selection expansion, Michaelis-Menten rate-derivative decoupling,
Theorem 3.1 completion-cycle determinant identity (-1)^M det(S^J) = 1 + G - B,
Corollary 4.2(1)-(5) including the verbatim L899 published erratum (swapped G/B and printed
1 - G + B >= 0 vs true 1 + G - B >= 0), Theorem 5.1 Change of Stability & Lemma 8.1
(including L951 quantitative remainder refinement), and the exact 8-metabolite, 9-reaction
E. coli TCA-Glyoxylate metabolic switch at Isocitrate (ICT) with eigenvalue transition.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import numpy as np
import sympy as sp


def perm_cycles_and_sign(perm: tuple[int, ...]) -> tuple[int, int, list[list[int]]]:
    """Return (num_nontrivial_cycles, sign_int, cycles) for a permutation of 0..M-1."""
    m = len(perm)
    visited = [False] * m
    cycles: list[list[int]] = []
    for i in range(m):
        if not visited[i] and perm[i] != i:
            cyc = []
            cur = i
            while not visited[cur]:
                visited[cur] = True
                cyc.append(cur)
                cur = perm[cur]
            cycles.append(cyc)
    # Sign of permutation = prod (-1)^(len(c) - 1)
    sgn = 1
    for c in cycles:
        if (len(c) - 1) % 2 == 1:
            sgn = -sgn
    return len(cycles), sgn, cycles


def completion_counts(A: np.ndarray) -> tuple[int, int, list[tuple[int, ...]], list[tuple[int, ...]]]:
    """Compute exact good/bad completion counts (G, B) for an M x M {-1,0,1} matrix with -1 diagonal."""
    m = A.shape[0]
    good_perms: list[tuple[int, ...]] = []
    bad_perms: list[tuple[int, ...]] = []
    id_perm = tuple(range(m))
    for p in itertools.permutations(range(m)):
        if p == id_perm:
            continue
        prod = 1
        for col in range(m):
            if p[col] != col:
                prod *= int(A[p[col], col])
                if prod == 0:
                    break
        if prod == 0:
            continue
        theta, _, _ = perm_cycles_and_sign(p)
        if prod == ((-1) ** theta):
            good_perms.append(p)
        elif prod == ((-1) ** (theta - 1)):
            bad_perms.append(p)
        else:
            raise AssertionError(f"Unexpected off-diagonal product {prod}")
    return len(good_perms), len(bad_perms), good_perms, bad_perms


def main() -> None:
    checks = []

    # -------------------------------------------------------------------------
    # Check 1: Proposition 2.1 (Cauchy-Binet Child Selection expansion, L395)
    #          and Michaelis-Menten rate-derivative independence (L266-L295)
    # -------------------------------------------------------------------------
    k1, a1, x, xbar, v, d = sp.symbols("k1 a1 x xbar v d", positive=True)
    r_ma = k1 * x
    dr_ma = sp.diff(r_ma, x)
    assert sp.simplify(dr_ma - r_ma / x) == 0

    r_mm = k1 * x / (1 + a1 * x)
    dr_mm = sp.simplify(sp.diff(r_mm, x))
    assert sp.simplify(dr_mm - k1 / (1 + a1 * x) ** 2) == 0
    assert sp.simplify(dr_mm / r_mm - 1 / ((1 + a1 * x) * x)) == 0
    # Realize arbitrary (v, d) with 0 < d < v/xbar at fixed equilibrium xbar > 0
    a_sol = (v / (d * xbar) - 1) / xbar
    k_sol = v**2 / (d * xbar**2)
    assert sp.simplify(r_mm.subs({x: xbar, k1: k_sol, a1: a_sol}) - v) == 0
    assert sp.simplify(dr_mm.subs({x: xbar, k1: k_sol, a1: a_sol}) - d) == 0

    # Generic 3x5 metabolic network Cauchy-Binet verification
    S_3x5 = sp.Matrix([
        [-1,  0,  1, -1,  0],
        [ 1, -1,  0,  0, -1],
        [ 1,  1, -1,  0,  0],
    ])
    # Nonzero input positions: (m, j) where S[m, j] < 0 -> (0,0), (0,3), (1,1), (1,4), (2,2)
    r00, r30, r11, r41, r22 = sp.symbols("r00 r30 r11 r41 r22", positive=True)
    R_5x3 = sp.Matrix([
        [r00, 0,   0],
        [0,   r11, 0],
        [0,   0,   r22],
        [r30, 0,   0],
        [0,   r41, 0],
    ])
    det_direct = sp.expand((S_3x5 * R_5x3).det())
    # Enumerate Child Selections J: {0,1,2} -> {0,1,2,3,4} injective with S[m, J(m)] < 0
    inputs = [[j for j in range(5) if S_3x5[m, j] < 0] for m in range(3)]
    det_cb = sp.Integer(0)
    cs_count_3x5 = 0
    for J in itertools.product(*inputs):
        if len(set(J)) == 3:
            cs_count_3x5 += 1
            SJ = sp.Matrix([[S_3x5[i, J[m]] for m in range(3)] for i in range(3)])
            mon = sp.Integer(1)
            for m in range(3):
                mon *= R_5x3[J[m], m]
            det_cb += SJ.det() * mon
    assert sp.expand(det_direct - det_cb) == 0
    assert cs_count_3x5 == 4

    # No-Child-Selection degeneracy (Remark L405): N < M and shared sole input reaction
    S_deg = sp.Matrix([[-1, 0], [-1, 0], [1, -1]])
    R_deg = sp.Matrix([[r00, r11, 0], [0, 0, r22]])
    assert sp.simplify((S_deg * R_deg).det()) == 0

    checks.append({
        "name": "cauchy_binet_and_michaelis_menten_independence",
        "passed": True,
        "mm_ratio": "1/((1 + a1*x)*x)",
        "generic_3x5_child_selections": cs_count_3x5,
        "cauchy_binet_residual": 0,
        "degeneracy_det_zero": True,
    })

    # -------------------------------------------------------------------------
    # Check 2: Theorem 3.1 (-1)^M det(S^J) = 1 + G - B, parity (L673, L676-678),
    #          and relabeling invariance (Remark 4.4, L680-L682)
    # -------------------------------------------------------------------------
    # Example 1 (L437-L448): bad Child Selection
    ex1 = np.array([[-1, 0, 1], [1, -1, 0], [1, 1, -1]], dtype=int)
    G1, B1, _, _ = completion_counts(ex1)
    det1 = int(round(np.linalg.det(ex1)))
    assert det1 == 1 and G1 == 0 and B1 == 2
    assert ((-1) ** 3) * det1 == 1 + G1 - B1 == -1

    # Example 2 (L468-L479): good Child Selection
    ex2 = np.array([[-1, 1, 0], [-1, -1, 0], [1, 0, -1]], dtype=int)
    G2, B2, _, _ = completion_counts(ex2)
    det2 = int(round(np.linalg.det(ex2)))
    assert det2 == -2 and G2 == 1 and B2 == 0
    assert ((-1) ** 3) * det2 == 1 + G2 - B2 == 2

    # 4x4 two disjoint bad 2-cycles (verifying L673: 2 bad cycles -> 1 good completion!)
    disj2bad = np.array([
        [-1,  1,  0,  0],
        [ 1, -1,  0,  0],
        [ 0,  0, -1,  1],
        [ 0,  0,  1, -1],
    ], dtype=int)
    Gd, Bd, gperms_d, bperms_d = completion_counts(disj2bad)
    detd = int(round(np.linalg.det(disj2bad)))
    assert detd == 0 and Gd == 1 and Bd == 2
    assert ((-1) ** 4) * detd == 1 + Gd - Bd == 0
    # Confirm the single good completion has theta=2 cycles (both bad, same parity 0 == 2 mod 2)
    theta_d, _, _ = perm_cycles_and_sign(gperms_d[0])
    assert theta_d == 2

    # 200 random {-1, 0, 1} matrices with -1 diagonal across M in {2,3,4,5}
    rng = np.random.default_rng(20201905)
    random_tested = 0
    for M in [2, 3, 4, 5]:
        for _ in range(50):
            A = rng.choice([-1, 0, 1], size=(M, M))
            np.fill_diagonal(A, -1)
            G, B, _, _ = completion_counts(A)
            detA = int(round(np.linalg.det(A)))
            assert ((-1) ** M) * detA == 1 + G - B
            # Also check relabeling invariance by a random permutation
            perm = rng.permutation(M)
            A_rel = A[np.ix_(perm, perm)]
            assert int(round(np.linalg.det(A_rel))) == detA
            random_tested += 1

    checks.append({
        "name": "main_theorem_completions_and_parity",
        "passed": True,
        "example1": {"det": det1, "G": G1, "B": B1, "signed_det": -1},
        "example2": {"det": det2, "G": G2, "B": B2, "signed_det": 2},
        "two_disjoint_bad_cycles_4x4": {"det": detd, "G": Gd, "B": Bd, "good_completion_cycles": theta_d},
        "random_matrices_verified": random_tested,
    })

    # -------------------------------------------------------------------------
    # Check 3: Corollary 4.2(1)-(5) exhaustive verification + L899 published erratum
    # -------------------------------------------------------------------------
    # Exhaustively test ALL M=3 and M=4 Child Selection matrices having one synthesis
    # column A + B -> C (col 0 = [-1, -1, 1, 0, ...]^T) and monomolecular/outflow columns 1..M-1
    cor42_5_total = 0
    cor42_5_nonzero = 0
    for M in [3, 4]:
        # Each column j >= 1 has -1 on diagonal and either no +1 (outflow) or a single +1 at row r != j
        col_options = []
        for j in range(1, M):
            opts = [None] + [r for r in range(M) if r != j]
            col_options.append(opts)
        for choice in itertools.product(*col_options):
            A = np.zeros((M, M), dtype=int)
            A[0, 0] = -1
            A[1, 0] = -1
            A[2, 0] = 1
            for idx, r in enumerate(choice):
                j = idx + 1
                A[j, j] = -1
                if r is not None:
                    A[r, j] = 1
            G, B, _, _ = completion_counts(A)
            detA = int(round(np.linalg.det(A)))
            signed = ((-1) ** M) * detA
            assert signed == 1 + G - B
            cor42_5_total += 1
            if detA != 0:
                cor42_5_nonzero += 1
                assert G <= 1 and B <= 1
                assert signed in (1, 2) and signed > 0

    # Verbatim L899 erratum audit: printed `1 - G + B >= 0` vs true `1 + G - B >= 0`
    # Counterexample 1: Example 1 (bad, G=0, B=2) -> true -1 < 0, printed +3 > 0
    # Counterexample 2: Example 2 (good, G=1, B=0) -> true +2 > 0, printed 0
    # Counterexample 3: 3x3 two-good-cycle matrix M_2good (good, G=2, B=0) -> true +3 > 0, printed -1 < 0
    M_2good = np.array([[-1, 1, 1], [-1, -1, 0], [-1, 0, -1]], dtype=int)
    G_2g, B_2g, _, _ = completion_counts(M_2good)
    det_2g = int(round(np.linalg.det(M_2good)))
    assert det_2g == -3 and G_2g == 2 and B_2g == 0
    assert ((-1) ** 3) * det_2g == 1 + G_2g - B_2g == 3
    assert 1 - G_2g + B_2g == -1  # Printed L899 expression is FALSELY negative on a good Child Selection!
    assert 1 - G1 + B1 == 3       # Printed L899 expression is FALSELY positive on Example 1 (bad)!
    assert 1 - G2 + B2 == 0       # Printed L899 expression is FALSELY zero on Example 2 (good)!

    checks.append({
        "name": "corollary_42_and_published_erratum_L899",
        "passed": True,
        "cor42_5_networks_checked": cor42_5_total,
        "cor42_5_nonzero_all_well_behave": cor42_5_nonzero,
        "L899_erratum": {
            "printed_formula": "1 - G + B >= 0 (with swapped G<=1 bad, B<=1 good)",
            "corrected_formula": "1 + G - B >= 0 (with B<=1 bad, G<=1 good)",
            "discrepancy": "2*(B - G)",
            "example1_bad_G0_B2": {"true_1_plus_G_minus_B": -1, "printed_1_minus_G_plus_B": 3},
            "example2_good_G1_B0": {"true_1_plus_G_minus_B": 2, "printed_1_minus_G_plus_B": 0},
            "M_2good_G2_B0": {"det": det_2g, "true_1_plus_G_minus_B": 3, "printed_1_minus_G_plus_B": -1},
        },
    })

    # -------------------------------------------------------------------------
    # Check 4: Lemma 8.1 (propSNB), Theorem 5.1 Change of Stability, and
    #          L951 quantitative remainder refinement
    # -------------------------------------------------------------------------
    # Use S_3x5 above: J1 = (3, 1, 2) [acyclic, det=-1, well-behaves],
    #                  J2 = (0, 1, 2) [Example 1, det=+1, ill-behaves],
    #                  dist(J1, J2) = 1 at mb = 0!
    # Other Child Selections: J3 = (3, 4, 2) [acyclic, det=-1], J4 = (0, 4, 2) [1 bad cycle, det=0]
    u, w, eps = sp.symbols("u w eps", positive=True)
    # Canonical reactivity family R(u, w, eps):
    # (J1(0),0)=(3,0)->u, (J2(0),0)=(0,0)->w, (1,1)->1, (2,2)->1, other input (4,1)->eps
    R_fam = R_5x3.subs({r30: u, r00: w, r11: 1, r22: 1, r41: eps})
    det_fam = sp.expand((S_3x5 * R_fam).det())
    # Exact check: det(S*R) = (-u + w) - eps * u
    expected_fam = (-u + w) - eps * u
    assert sp.expand(det_fam - expected_fam) == 0
    # Note that at u=2, w=2, eps=0.1, remainder is -0.2 < 0 (NOT +eps = +0.1 as loosely written in L951!),
    # while |rem| = eps*u can be made < delta for any delta > 0 by choosing eps < delta/u.
    rem_at_2_2 = float((-eps * u).subs({u: 2, w: 2, eps: sp.Rational(1, 10)}))
    assert rem_at_2_2 == -0.2 and abs(rem_at_2_2) > 0.1
    # Exact sign reversal and zero crossing
    det_pos = float(det_fam.subs({u: 1, w: 2, eps: sp.Rational(1, 10)}))
    det_neg = float(det_fam.subs({u: 2, w: 1, eps: sp.Rational(1, 10)}))
    # Zero crossing at u* = w / (1 + eps) > 0 for all eps > 0
    u_zero = w / (1 + eps)
    assert sp.simplify(det_fam.subs(u, u_zero)) == 0
    assert det_pos > 0 and det_neg < 0

    checks.append({
        "name": "change_of_stability_bifurcation_and_L951_refinement",
        "passed": True,
        "det_family": str(det_fam),
        "sign_reversal": {"det_pos": det_pos, "det_neg": det_neg, "zero_locus_u": str(u_zero)},
        "L951_remainder_note": {
            "u_2_w_2_eps_0p1_remainder": rem_at_2_2,
            "shows_remainder_is_O_eps_not_literal_plus_eps": True,
        },
    })

    # -------------------------------------------------------------------------
    # Check 5: E. coli TCA vs Glyoxylate switch at Isocitrate (ICT), Figure 3
    #          (L734-L785), exact symbolic det(G), eigenvalue transition, and
    #          block-diagonal decoupling
    # -------------------------------------------------------------------------
    # Metabolites (8): 0:OAA, 1:CIT, 2:ICT, 3:Glyox, 4:SUC, 5:FUM, 6:MAL, 7:AcCoA
    # Reactions (9):
    #   0: r17 (OAA + AcCoA -> CIT)
    #   1: r18 (CIT -> ICT)
    #   2: r19 (ICT -> out [AKG/TCA])
    #   3: r26 (ICT -> Glyox + SUC [Glyoxylate cleavage])
    #   4: r27 (Glyox + AcCoA -> MAL)
    #   5: r21 (SUC -> FUM)
    #   6: r22 (FUM -> MAL)
    #   7: r23 (MAL -> OAA)
    #   8: dd8 (AcCoA -> out)
    S_ecoli_np = np.array([
        [-1,  0,  0,  0,  0,  0,  0,  1,  0],  # 0: OAA
        [ 1, -1,  0,  0,  0,  0,  0,  0,  0],  # 1: CIT
        [ 0,  1, -1, -1,  0,  0,  0,  0,  0],  # 2: ICT
        [ 0,  0,  0,  1, -1,  0,  0,  0,  0],  # 3: Glyoxylate
        [ 0,  0,  0,  1,  0, -1,  0,  0,  0],  # 4: SUC
        [ 0,  0,  0,  0,  0,  1, -1,  0,  0],  # 5: FUM
        [ 0,  0,  0,  0,  1,  0,  1, -1,  0],  # 6: MAL
        [-1,  0,  0,  0, -1,  0,  0,  0, -1],  # 7: AcCoA
    ], dtype=int)

    # Enumerate ALL Child Selections of S_ecoli
    ecoli_inputs = [[j for j in range(9) if S_ecoli_np[m, j] < 0] for m in range(8)]
    ecoli_cs = [J for J in itertools.product(*ecoli_inputs) if len(set(J)) == 8]
    J1_tca = (0, 1, 2, 4, 5, 6, 7, 8)   # ICT -> r19 (index 2)
    J2_gly = (0, 1, 3, 4, 5, 6, 7, 8)   # ICT -> r26 (index 3)
    assert set(ecoli_cs) == {J1_tca, J2_gly}

    S_J1 = S_ecoli_np[:, list(J1_tca)]
    S_J2 = S_ecoli_np[:, list(J2_gly)]
    det_J1 = int(round(np.linalg.det(S_J1)))
    det_J2 = int(round(np.linalg.det(S_J2)))
    G_J1, B_J1, _, _ = completion_counts(S_J1)
    G_J2, B_J2, _, bperms_J2 = completion_counts(S_J2)
    assert det_J1 == 1 and G_J1 == 0 and B_J1 == 0
    assert det_J2 == -1 and G_J2 == 0 and B_J2 == 2
    assert ((-1) ** 8) * det_J1 == 1 + G_J1 - B_J1 == 1
    assert ((-1) ** 8) * det_J2 == 1 + G_J2 - B_J2 == -1
    # Verify the two bad completion cycles of J2 have exact metabolite lengths 5 (c1) and 6 (c2)
    cyc_lengths = sorted(len(perm_cycles_and_sign(p)[2][0]) for p in bperms_J2)
    assert cyc_lengths == [5, 6]

    # Exact symbolic 8x8 Jacobian determinant det(S_ecoli * R_ecoli)
    (r17_OAA, r17_Ac, r18_CIT, r19_ICT, r26_ICT,
     r27_Gly, r27_Ac, r21_SUC, r22_FUM, r23_MAL, rdd8_Ac) = sp.symbols(
        "r17_OAA r17_Ac r18_CIT r19_ICT r26_ICT r27_Gly r27_Ac r21_SUC r22_FUM r23_MAL rdd8_Ac",
        positive=True,
    )
    S_ecoli_sp = sp.Matrix(S_ecoli_np.tolist())
    R_ecoli_sp = sp.zeros(9, 8)
    R_ecoli_sp[0, 0] = r17_OAA
    R_ecoli_sp[0, 7] = r17_Ac
    R_ecoli_sp[1, 1] = r18_CIT
    R_ecoli_sp[2, 2] = r19_ICT
    R_ecoli_sp[3, 2] = r26_ICT
    R_ecoli_sp[4, 3] = r27_Gly
    R_ecoli_sp[4, 7] = r27_Ac
    R_ecoli_sp[5, 4] = r21_SUC
    R_ecoli_sp[6, 5] = r22_FUM
    R_ecoli_sp[7, 6] = r23_MAL
    R_ecoli_sp[8, 7] = rdd8_Ac

    det_ecoli_sym = sp.factor((S_ecoli_sp * R_ecoli_sp).det())
    expected_ecoli = (r19_ICT - r26_ICT) * r17_OAA * r18_CIT * r27_Gly * r21_SUC * r22_FUM * r23_MAL * rdd8_Ac
    assert sp.expand(det_ecoli_sym - expected_ecoli) == 0
    # Confirm r17_Ac and r27_Ac do not appear in det(G)
    assert r17_Ac not in det_ecoli_sym.free_symbols
    assert r27_Ac not in det_ecoli_sym.free_symbols

    # Numerical eigenvalue check across xi = r19_ICT - r26_ICT (unit background slopes, r17_Ac=0.7, r27_Ac=0.3)
    eig_regimes = {}
    for label, r19_val, r26_val in [("TCA_stable_xi_pos", 2.0, 1.0), ("Bifurcation_xi_zero", 1.0, 1.0), ("Glyoxylate_unstable_xi_neg", 0.5, 2.0)]:
        subs_map = {
            r17_OAA: 1.0, r17_Ac: 0.7, r18_CIT: 1.0, r19_ICT: r19_val, r26_ICT: r26_val,
            r27_Gly: 1.0, r27_Ac: 0.3, r21_SUC: 1.0, r22_FUM: 1.0, r23_MAL: 1.0, rdd8_Ac: 1.0,
        }
        G_num = np.array((S_ecoli_sp * R_ecoli_sp).subs(subs_map).tolist(), dtype=float)
        eigs = np.linalg.eigvals(G_num)
        max_re = float(np.max(np.real(eigs)))
        det_val = float(np.linalg.det(G_num))
        if label == "TCA_stable_xi_pos":
            assert det_val > 0 and max_re < 0
        elif label == "Bifurcation_xi_zero":
            assert abs(det_val) < 1e-12 and abs(max_re) < 1e-12
        else:
            assert det_val < 0 and max_re > 0
        eig_regimes[label] = {
            "xi": round(r19_val - r26_val, 4),
            "det_G": round(det_val, 6),
            "max_real_eigenvalue": round(max_re, 6),
        }

    # Block-diagonal decoupling check (L734-L741): upper acyclic 2x2 block + lower E. coli 8x8 block
    upper_block = np.array([[-1, 0], [1, -1]], dtype=int)  # det = +1 = (-1)^2 (well-behaves)
    full_J1 = np.block([[upper_block, np.zeros((2, 8), dtype=int)], [np.zeros((8, 2), dtype=int), S_J1]])
    full_J2 = np.block([[upper_block, np.zeros((2, 8), dtype=int)], [np.zeros((8, 2), dtype=int), S_J2]])
    assert int(round(np.linalg.det(full_J1))) == 1   # (-1)^10 = +1 (well-behaves)
    assert int(round(np.linalg.det(full_J2))) == -1  # (-1)^9  = -1 (ill-behaves)

    checks.append({
        "name": "ecoli_tca_glyoxylate_switch_and_block_decoupling",
        "passed": True,
        "exact_child_selection_count": len(ecoli_cs),
        "J1_tca": {"det": det_J1, "G": G_J1, "B": B_J1, "behavior": "good"},
        "J2_glyoxylate": {"det": det_J2, "G": G_J2, "B": B_J2, "bad_cycle_lengths": cyc_lengths, "behavior": "bad"},
        "exact_jacobian_det": str(det_ecoli_sym),
        "AcCoA_off_child_slopes_cancel": True,
        "eigenvalue_transition": eig_regimes,
        "block_diagonal_10x10_dets": {"J1_full": 1, "J2_full": -1},
    })

    payload = {
        "problem_id": "good-bad-children-metabolic-networks-190512272",
        "source_ref": "arXiv:1905.12272 / Math. Biosci. Eng. 17(6):7621-7644 (Nicola Vassena, 2020)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_combinatorial_and_numpy_spectral_verification",
        "checks": checks,
        "summary": (
            "Verified Proposition 2.1 Cauchy-Binet Child Selection expansion and Michaelis-Menten "
            "rate-derivative decoupling, Theorem 3.1 (-1)^M det(S^J) = 1 + G - B across examples and "
            f"200 random networks, Corollary 4.2(1)-(5) exhaustively across {cor42_5_total} synthesis+monomolecular "
            "networks together with the verbatim L899 published erratum (swapped G/B and printed "
            "1 - G + B >= 0 vs true 1 + G - B >= 0), Theorem 5.1 & Lemma 8.1 Change of Stability "
            "(with L951 O(eps) remainder refinement), and the exact 8-metabolite, 9-reaction E. coli "
            "TCA-Glyoxylate switch proving det(G) = (r19_ICT - r26_ICT) * prod_{m != ICT} r_{J1(m),m} "
            "with Hurwitz-to-unstable eigenvalue crossing at xi = 0."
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
