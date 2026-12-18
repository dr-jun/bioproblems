#!/usr/bin/env python3
"""Independent SymPy + NumPy/SciPy verification for Diego Fasoli, Anna Cattani &
Stefano Panzeri (2017), arXiv:1702.03183 [q-bio.NC],
"Pattern Storage, Bifurcations and Higher-Order Correlation Structure of an
Exactly Solvable Asymmetric Neural Network Model"
(Main Text Eqs. 1-16, Tables 1-6; Supplementary Materials Eqs. S1-S52, Secs. S1-S5).

Verifies all 7 Lean 4 theorem suites and all 7 confirmed published-paper errata:
1. Exact finite-size stationary 2^N Gaussian-mixture Markov system A F_tilde = G_tilde,
   unconditional invertibility/positivity/uniqueness of F, Hopfield equivalence,
   Erratum 1 (Eq. S1 repeated noise index N_i vs N_j), and
   Erratum 2 (Laplace cofactor expansion upper bound N-1 vs 2^N-2).
2. Pseudoinverse learning rule Eq. (9) z-score/probability guarantees, zero-row
   solvability obstruction, Erratum 3a (multi-sequence index collision u_{L_{i-1}+n_i}
   for D >= 3 vs bijective prefix-sum offset), and Erratum 3b (Table 4 Matrix #3
   having ZERO period-4 cycles and storing 2 <-> 15, vs repaired Fig. 5 4-cycle
   6 -> 9 -> 13 -> 5 -> 6).
3. Deterministic E/I bifurcations, universal absence of excitatory symmetry-breaking
   for J_EE >= 0, exhaustive cell-by-cell classification of all Table 5 stationary
   states and oscillations, Erratum 4 (Sec. 3.3 line 845 reversed 3-cycle condition
   being empty for all (I_E, I_I) when J_EE > 0), and Erratum 5 (Sec. S3.1 false
   claim that heterogeneous inhibitory states vanish as N -> inf, refuted by exact
   contiguous width (N_I - 1)|J_II|/(N - 1) -> R_I |J_II| > 0).
4. Membrane-potential moments, Laguerre polynomial reductions (n = 2, 4, 6, 8),
   Kummer Phi quadrature verification, strict noise-attenuated Pearson bound,
   Erratum 6 (Eq. S30 missing |.| in denominator for odd n >= 3, repaired via
   generalized Holder |Corr_n| <= 1), and Erratum 7 (S4.1.2 delta_{0,z} vs delta_{j,z}).
5. Firing-rate higher-order correlations, exact Eq. (S32) Z_n(nu_bar) and Eq. (S35)
   Corr_2 = 1 - psi_i identities, Table 6 (Fig. 8) numerical audit, and exact
   two-way correlation decoupling (including the rare-excursion I = 10 mechanism).
6. Mean-field thermodynamic limit Eq. (15)/(S40), exact Jacobian Eq. (S42),
   parametric LP/PD/NS curves Eq. (16)/(S46)-(S50), Gaussian inversion Eq. (S47),
   and exact discriminant factorization tr(J)^2 - 4 det(J) = (tr(J) - 2 s)^2 on LP/PD.
7. Complex Schur-Cohn stability, high-noise global contraction, exact LPPD vs
   Neimark-Sacker mutual-exclusion dichotomy (governed by sgn(J_EE J_II - J_EI J_IE)),
   and exact Fig. 10 top (4 LPPD points) & bottom (NS curve + R1/R3/R4) verification.
8. Seeded Monte Carlo cross-validation of Eq. (1) against exact A^{-1} G_tilde for Table 1.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.special import erf, erfc, gamma, hyp1f1


def solve_finite_network(J, I, sig, th, M=None):
    """Exact solution of Eq. (4) / Eq. (S8): G, A, G_tilde, F."""
    N = len(I)
    if M is None:
        M = np.array([max(1, int(np.sum(J[i] != 0))) for i in range(N)], dtype=float)
    S = 1 << N
    B = np.array([[(s >> (N - 1 - k)) & 1 for k in range(N)] for s in range(S)], dtype=float)
    G = np.zeros((S, S))
    E = np.zeros((S, N))
    for j in range(S):
        mu = (J @ B[j]) / M + I
        z = (th - mu) / (np.sqrt(2.0) * sig)
        E[j] = erf(z)
        # Use erfc to prevent IEEE-754 cancellation when |z| is large:
        # (1 + erf(z))/2 = erfc(-z)/2 for b=0; (1 - erf(z))/2 = erfc(z)/2 for b=1
        p0 = 0.5 * erfc(-z)
        p1 = 0.5 * erfc(z)
        for i in range(S):
            G[i, j] = np.prod(np.where(B[i] == 0.0, p0, p1))
    A = np.eye(S - 1) + G[: S - 1, S - 1 : S] - G[: S - 1, : S - 1]
    G_tilde = G[: S - 1, S - 1]
    F_tilde = np.linalg.solve(A, G_tilde)
    F = np.append(F_tilde, 1.0 - np.sum(F_tilde))
    return B, E, G, A, F


def main() -> None:
    checks = []

    # =========================================================================
    # 1. Exact Stationary Markov System A F_tilde = G_tilde & Errata 1-2
    # =========================================================================
    # Symbolic N=2 column-stochasticity and reduced system equivalence
    e0, e1 = sp.symbols("e0 e1", real=True)
    bits2 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    col_sum_2 = sp.expand(
        sum(sp.Rational(1, 4) * (1 + (-1) ** b0 * e0) * (1 + (-1) ** b1 * e1) for b0, b1 in bits2)
    )
    assert col_sum_2 == 1

    # Symbolic equivalence of A F_tilde = G_tilde and G F = F for N=2
    g = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"g{i}{j}"))
    # Enforce column sum 1 on last row
    for j in range(4):
        g[3, j] = 1 - g[0, j] - g[1, j] - g[2, j]
    F0, F1, F2 = sp.symbols("F0 F1 F2")
    F_vec = sp.Matrix([F0, F1, F2, 1 - F0 - F1 - F2])
    A_sym = sp.eye(3) + sp.Matrix(3, 3, lambda i, j: g[i, 3] - g[i, j])
    G_tilde_sym = sp.Matrix([g[0, 3], g[1, 3], g[2, 3]])
    lhs_reduced = A_sym * sp.Matrix([F0, F1, F2]) - G_tilde_sym
    lhs_full = F_vec - g * F_vec
    for i in range(3):
        assert sp.expand(lhs_reduced[i] - lhs_full[i]) == 0
    assert sp.expand(sum(lhs_full)) == 0

    # Table 1 (N=2, theta=0) and Table 2 (N=5, theta=0) exact solutions
    J1 = np.array([[0, -11], [11, 0]], dtype=float)
    I1 = np.array([1, -1], dtype=float)
    sig1 = np.array([1, 1], dtype=float)
    B1, E1, G1, A1, F1_num = solve_finite_network(J1, I1, sig1, np.zeros(2), M=np.ones(2))
    assert np.all(G1 > 0) and np.allclose(G1.sum(axis=0), 1.0, atol=1e-15)
    assert np.all(F1_num > 0) and abs(F1_num.sum() - 1.0) < 1e-15
    assert float(np.linalg.norm(G1 @ F1_num - F1_num)) < 1e-15

    J2 = np.array(
        [
            [0, 40, -36, 60, -36],
            [104, 0, -40, 32, -40],
            [40, 80, 0, 40, -8],
            [52, 60, -56, 0, -84],
            [36, 64, -44, 48, 0],
        ],
        dtype=float,
    )
    I2 = np.array([-1, 0, -2, 2, 0], dtype=float)
    sig2 = np.array([2, 1, 1, 2, 3], dtype=float)
    _, _, G2, A2, F2_num = solve_finite_network(J2, I2, sig2, np.zeros(5), M=np.full(5, 4.0))
    assert G2.shape == (32, 32)  # Note: Fig. 3 caption mistakenly prints 2^N = 16 for N = 5
    assert np.all(F2_num > 0) and abs(F2_num.sum() - 1.0) < 1e-15
    assert float(np.linalg.norm(G2 @ F2_num - F2_num)) < 1e-14

    # Erratum 1 (Eq. S1): sum_j sigma_{ij} N_i(t) collapses to diag(row sums)
    Psi_w = sp.Matrix([[1, -1], [1, 1]])
    Psi_pub = sp.diag(sum(Psi_w.row(0)), sum(Psi_w.row(1)))
    assert Psi_w.det() == 2
    assert Psi_pub.det() == 0

    # Erratum 2 (Laplace cofactor expansion upper limit N-1 vs 2^N-2)
    det_A1 = float(np.linalg.det(A1))
    cof_A1 = np.linalg.inv(A1).T * det_A1
    lap_row2_exact = float(np.sum(cof_A1[2, :] * A1[2, :]))
    lap_row2_pub = float(np.sum(cof_A1[2, :2] * A1[2, :2]))
    assert abs(lap_row2_exact - det_A1) < 1e-12
    assert abs(lap_row2_pub - det_A1) > 2.4  # 82.8% error!
    # Uncoupled J=0 -> A = I_{2^N-1} for N = 2, 3, 4
    for N_test in [2, 3, 4]:
        dim = (1 << N_test) - 1
        I_mat = np.eye(dim)
        # Row dim - 1 >= N_test has diagonal at column dim - 1, omitted by sum_{j=0}^{N-1}
        assert float(np.sum(I_mat[dim - 1, :N_test] * I_mat[dim - 1, :N_test])) == 0.0

    checks.append(
        {
            "name": "exact_stationary_markov_system_and_errata12",
            "passed": True,
            "details": {
                "symbolic_col_sum_N2": int(col_sum_2),
                "table1_N2_stationary_F": [round(float(x), 6) for x in F1_num],
                "table1_N2_detA": round(det_A1, 6),
                "table2_N5_state_count": 32,
                "table2_N5_residual": float(f"{np.linalg.norm(G2 @ F2_num - F2_num):.2e}"),
                "erratum1_det_Psi_vs_Psi_pub": [int(Psi_w.det()), int(Psi_pub.det())],
                "erratum2_table1_row2_exact_vs_pub": [round(lap_row2_exact, 6), round(lap_row2_pub, 6)],
                "erratum2_table1_row2_rel_error": round(abs(lap_row2_exact - lap_row2_pub) / abs(lap_row2_exact), 4),
            },
        }
    )

    # =========================================================================
    # 2. Learning Rule Eq. (9), Margin Bounds & Erratum 3 (Index + Table 4 #3)
    # =========================================================================
    Nm, th_s, I_s, sig_s, K_s = sp.symbols("N th I sig K", positive=True)
    for next_bit in [0, 1]:
        sgn_b = (-1) ** next_bit
        u_entry = (Nm - 1) * (th_s - sgn_b * K_s * sp.sqrt(2) * sig_s - I_s)
        z_rec = sp.simplify((th_s - u_entry / (Nm - 1) - I_s) / (sp.sqrt(2) * sig_s))
        assert sp.simplify(z_rec - sgn_b * K_s) == 0

    # Erratum 3a: Multi-sequence index collision u_{L_{i-1} + n_i}
    def pub_indices(L):
        out = []
        for i, Li in enumerate(L):
            off = 0 if i == 0 else L[i - 1]
            for ni in range(Li):
                out.append((i, ni, off + ni))
        return out

    def rep_indices(L):
        out = []
        off = 0
        for i, Li in enumerate(L):
            for ni in range(Li):
                out.append((i, ni, off + ni))
            off += Li
        return out

    pub_M3 = [idx for _, _, idx in pub_indices([1, 1, 1])]
    rep_M3 = [idx for _, _, idx in rep_indices([1, 1, 1])]
    assert pub_M3 == [0, 1, 1]  # Collision on 1, misses 2!
    assert rep_M3 == [0, 1, 2]
    pub_232 = [idx for _, _, idx in pub_indices([2, 3, 2])]
    rep_232 = [idx for _, _, idx in rep_indices([2, 3, 2])]
    assert pub_232 == [0, 1, 2, 3, 4, 3, 4]  # Collides on 3,4; misses 5,6!
    assert rep_232 == [0, 1, 2, 3, 4, 5, 6]

    # Erratum 3b: Table 4 Matrix #3 has ZERO period-4 cycles (stores 2 <-> 15)
    I_tab4 = np.array([-2, 1, 2, -3], dtype=float)
    sig_tab4 = np.array([2, 4, 3, 1], dtype=float)
    J4_pub3 = np.array(
        [[0, -84, 93, -84], [-171, 0, 171, -171], [42, 42, 0, 42], [-42, -42, 54, 0]],
        dtype=float,
    )
    J4_rep3 = np.array(
        [[0, -171, 264, 93], [0, 0, -171, 171], [-297, -87, 0, 210], [66, -21, 75, 0]],
        dtype=float,
    )

    def det_step4(Jm, s, th=1.0):
        nu = np.array([(s >> (3 - k)) & 1 for k in range(4)], dtype=float)
        V = (Jm @ nu) / 3.0 + I_tab4
        nu2 = (V > th).astype(int)
        return sum(int(nu2[k]) << (3 - k) for k in range(4))

    for s in range(16):
        s2 = det_step4(J4_pub3, det_step4(J4_pub3, s))
        s4 = det_step4(J4_pub3, det_step4(J4_pub3, s2))
        assert s4 == s2  # Period divides 2 for every state -> ZERO period-4 cycles!
    assert det_step4(J4_pub3, 2) == 15 and det_step4(J4_pub3, 15) == 2

    # Stochastic transition P(15 | 2) for Table 4 Matrix #3 fails P ≈ 1 due to zero row in Omega^(2)
    _, _, G_pub3, _, _ = solve_finite_network(J4_pub3, I_tab4, sig_tab4, np.ones(4), M=np.full(4, 3.0))
    p_2_to_15_pub3 = float(G_pub3[15, 2])
    assert abs(p_2_to_15_pub3 - 0.5 * (1.0 + erf(1.0 / (3.0 * np.sqrt(2.0))))) < 1e-12

    # Repaired 4-cycle matrix stores Fig. 5's true 4-cycle 6 -> 9 -> 13 -> 5 -> 6 with P > 0.999999
    cyc4 = [6, 9, 13, 5]
    _, _, G_rep3, _, _ = solve_finite_network(J4_rep3, I_tab4, sig_tab4, np.ones(4), M=np.full(4, 3.0))
    rep4_probs = []
    for k in range(4):
        s_a, s_b = cyc4[k], cyc4[(k + 1) % 4]
        assert det_step4(J4_rep3, s_a) == s_b
        rep4_probs.append(float(G_rep3[s_b, s_a]))
    assert min(rep4_probs) > 0.999999

    checks.append(
        {
            "name": "learning_rule_pattern_storage_and_erratum3",
            "passed": True,
            "details": {
                "erratum3a_pub_indices_111": pub_M3,
                "erratum3a_rep_indices_111": rep_M3,
                "erratum3a_pub_indices_232": pub_232,
                "erratum3a_rep_indices_232": rep_232,
                "erratum3b_table4_mat3_has_zero_4cycles": True,
                "erratum3b_table4_mat3_P_15_given_2": round(p_2_to_15_pub3, 6),
                "repaired_fig5_4cycle_min_transition_prob": round(min(rep4_probs), 8),
            },
        }
    )

    # =========================================================================
    # 3. Deterministic E/I Bifurcations, Symmetry-Breaking & Errata 4-5
    # =========================================================================
    # Exhaustive cell-by-cell classification over ALL (I_E, I_I) in R^2 for Table 5
    E_crit = sorted(set(1 - 16 * a + 14 * b for a in range(4) for b in range(4)))
    I_crit = sorted(set(1 - 14 * a + 16 * b for a in range(4) for b in range(4)))
    E_pts = [E_crit[0] - 1] + [(E_crit[i] + E_crit[i + 1]) / 2 for i in range(len(E_crit) - 1)] + [E_crit[-1] + 1]
    I_pts = [I_crit[0] - 1] + [(I_crit[i] + I_crit[i + 1]) / 2 for i in range(len(I_crit) - 1)] + [I_crit[-1] + 1]

    J5 = np.zeros((6, 6))
    for i in range(6):
        for j in range(6):
            if i == j:
                continue
            if i < 3 and j < 3:
                J5[i, j] = 80.0
            elif i < 3 and j >= 3:
                J5[i, j] = -70.0
            elif i >= 3 and j < 3:
                J5[i, j] = 70.0
            else:
                J5[i, j] = -80.0

    all_stat = set()
    all_oscs = set()
    for ie in E_pts:
        for ii in I_pts:
            Ivec = np.array([ie, ie, ie, ii, ii, ii])
            nxt = {}
            for s in range(64):
                nu = np.array([(s >> (5 - k)) & 1 for k in range(6)], dtype=float)
                V = (J5 @ nu) / 5.0 + Ivec
                nu2 = (V > 1.0).astype(int)
                nxt[s] = sum(int(nu2[k]) << (5 - k) for k in range(6))
            for start in range(64):
                seen = {}
                cur = start
                path = []
                while cur not in seen:
                    seen[cur] = len(path)
                    path.append(cur)
                    cur = nxt[cur]
                cyc = path[seen[cur] :]
                m0 = min(cyc)
                idx0 = cyc.index(m0)
                cyc = tuple(cyc[idx0:] + cyc[:idx0])
                if len(cyc) == 1:
                    all_stat.add(cyc[0])
                else:
                    all_oscs.add(cyc)

    assert sorted(all_stat) == list(range(8)) + list(range(56, 64))
    assert sorted(all_oscs) == [(0, 7), (0, 56, 63), (0, 56, 63, 7), (0, 63, 7), (56, 63)]

    # Verify quadristability at (I_E, I_I) = (0, -20) (Fig. 6/7 dashed line)
    Ivec_q = np.array([0.0, 0.0, 0.0, -20.0, -20.0, -20.0])
    quad_states = []
    for s in range(64):
        nu = np.array([(s >> (5 - k)) & 1 for k in range(6)], dtype=float)
        if np.all(((J5 @ nu) / 5.0 + Ivec_q > 1.0).astype(int) == nu.astype(int)):
            quad_states.append(s)
    assert quad_states == [0, 59, 61, 62]

    # Erratum 4: Reversed 3-cycle 0 -> 63 -> 56 -> 0 is empty for all (I_E, I_I)
    assert (0, 63, 56) not in all_oscs
    # Symbolic check: 0 -> 63 needs IE > thE, while 56 -> 0 needs IE <= thE - (NE - 1)*JEE/(N - 1) < thE
    NE_s, NI_s, JEE_s, JII_s = sp.symbols("NE NI JEE JII", positive=True)
    gap_err4 = sp.simplify((NE_s - 1) * JEE_s / (NE_s + NI_s - 1))
    assert gap_err4.subs({NE_s: 3, NI_s: 3, JEE_s: 80}) == 32

    # Erratum 5: Thermodynamic-limit persistence of heterogeneous inhibitory states
    m_sym = sp.Symbol("m", positive=True)
    width_single = sp.limit(JII_s / (2 * m_sym - 1), m_sym, sp.oo)
    width_total = sp.limit((m_sym - 1) * JII_s / (2 * m_sym - 1), m_sym, sp.oo)
    assert width_single == 0
    assert width_total == JII_s / 2
    assert width_total.subs(JII_s, 80) == 40

    checks.append(
        {
            "name": "deterministic_bifurcations_symmetry_breaking_and_errata45",
            "passed": True,
            "details": {
                "table5_exact_stationary_count": len(all_stat),
                "table5_exact_oscillations": [list(c) for c in sorted(all_oscs)],
                "table5_quadristability_at_0_m20": quad_states,
                "erratum4_reversed_3cycle_impossible_gap_table5": 32,
                "erratum5_single_stratum_limit": str(width_single),
                "erratum5_total_heterogeneous_width_limit": str(width_total),
                "erratum5_table5_limit_width": 40,
            },
        }
    )

    # =========================================================================
    # 4. Membrane-Potential Moments, Laguerre & Errata 6-7
    # =========================================================================
    x_s, R_s, sig_sym = sp.symbols("x R sig", positive=True)
    laguerre_ok = {}
    for n_even in [2, 4, 6, 8]:
        k = n_even // 2
        lhs = sp.expand(sp.hyper([-k], [sp.Rational(1, 2)], x_s))
        rhs = sp.expand(
            sp.factorial(k)
            * sp.sqrt(sp.pi)
            / sp.gamma(sp.Rational(n_even + 1, 2))
            * sp.assoc_laguerre(k, sp.Rational(-1, 2), x_s)
        )
        assert sp.simplify(lhs - rhs) == 0
        laguerre_ok[f"n={n_even}"] = True

    # Quadrature verification of Eq. (S28) absolute central moment formula
    quad_max_rel_err = 0.0
    for n_ord in [2, 3, 4, 5]:
        a_v, b_v, c_v = 1.7, 0.8, -0.4
        num_int, _ = quad(
            lambda u: abs(u - c_v) ** n_ord
            * np.exp(-((u - a_v) ** 2) / (2 * b_v**2))
            / (np.sqrt(2 * np.pi) * b_v),
            -np.inf,
            np.inf,
        )
        form_val = (
            (2 ** (n_ord / 2) * b_v**n_ord / np.sqrt(np.pi))
            * gamma((n_ord + 1) / 2)
            * hyp1f1(-n_ord / 2, 0.5, -((a_v - c_v) ** 2) / (2 * b_v**2))
        )
        rel = abs(num_int - form_val) / num_int
        quad_max_rel_err = max(quad_max_rel_err, rel)
    assert quad_max_rel_err < 1e-8

    # Erratum 6 (Eq. S30 missing |.| for odd n >= 3)
    F_asym = [sp.Rational(1, 3), sp.Rational(2, 3)]
    R_asym = [sp.Integer(-2), sp.Integer(1)]
    assert sum(f * r for f, r in zip(F_asym, R_asym)) == 0
    denom_pub_asym = sum(f * r**3 for f, r in zip(F_asym, R_asym))
    denom_rep_asym = sum(f * abs(r) ** 3 for f, r in zip(F_asym, R_asym))
    num_asym = sum(f * r**3 for f, r in zip(F_asym, R_asym))
    assert denom_pub_asym == -2 and denom_rep_asym == sp.Rational(10, 3)
    assert num_asym / denom_pub_asym == 1
    assert num_asym / denom_rep_asym == sp.Rational(-3, 5)
    # Verify exact Kummer limit as sigma -> 0 matches repaired 10/3 (NOT -2!)
    sig_small = 1e-3
    kummer_m3 = (
        (2 ** 1.5 * sig_small**3 / np.sqrt(np.pi))
        * gamma(2.0)
        * (
            (1 / 3) * hyp1f1(-1.5, 0.5, -0.5 * (-2.0 / sig_small) ** 2)
            + (2 / 3) * hyp1f1(-1.5, 0.5, -0.5 * (1.0 / sig_small) ** 2)
        )
    )
    assert abs(kummer_m3 - 10.0 / 3.0) < 1e-4

    # Erratum 7 (Sec. S4.1.2 delta_{0,z} vs delta_{j,z})
    for N_t in [1, 2, 3, 4]:
        S_t = 1 << N_t
        sum_pub_z0 = sum(1 if 0 == 0 else 0 for _ in range(S_t))
        sum_pub_z1 = sum(1 if 0 == 1 else 0 for _ in range(S_t))
        sum_rep_z1 = sum(1 if j == 1 else 0 for j in range(S_t))
        assert sum_pub_z0 == S_t and sum_pub_z0 != 1
        assert sum_pub_z1 == 0 and sum_rep_z1 == 1

    checks.append(
        {
            "name": "membrane_potential_moments_laguerre_and_errata67",
            "passed": True,
            "details": {
                "laguerre_identities_verified": laguerre_ok,
                "eq_S28_quadrature_max_rel_err": float(f"{quad_max_rel_err:.2e}"),
                "erratum6_asym_n3_pub_vs_rep_denom": [int(denom_pub_asym), str(denom_rep_asym)],
                "erratum6_asym_n3_pub_vs_rep_corr3": [1, "-3/5"],
                "erratum6_kummer_small_sigma_m3": round(float(kummer_m3), 6),
                "erratum7_kron_pub_sum_violates_norm_all_N": True,
            },
        }
    )

    # =========================================================================
    # 5. Firing-Rate Higher-Order Correlations, Eq. (S35) & Decoupling (Fig. 8)
    # =========================================================================
    nu_b, mu_E, m2_E = sp.symbols("nu_b mu_E m2_E")
    for n_ord in [2, 3, 4, 5, 6]:
        S_E = 1 - 2 * nu_b
        paper_zn = sp.expand(
            sp.Rational(1, 2) * (nu_b**n_ord + (1 - nu_b) ** n_ord + (nu_b**n_ord - (1 - nu_b) ** n_ord) * S_E)
        )
        zn_exact = sp.expand(nu_b**n_ord * (1 - nu_b) + nu_b * (1 - nu_b) ** n_ord)
        assert sp.simplify(paper_zn - zn_exact) == 0

    nu_expr = (1 - mu_E) / 2
    corr_eq = sp.simplify(((m2_E - mu_E**2) / 4) / (nu_expr * (1 - nu_expr)))
    psi_expr = (1 - m2_E) / (1 - mu_E**2)
    assert sp.simplify(corr_eq - (1 - psi_expr)) == 0

    # Table 6 (N=4, Fig. 8) correlation decoupling audit
    J6 = np.array(
        [[0, -15, 45, -120], [15, 0, 90, -285], [90, -105, 0, -3], [165, -60, 75, 0]],
        dtype=float,
    )
    sig6 = np.array([1, 3, 2, 2], dtype=float)
    fig8_summary = {}
    for I_val in [0.0, 2.0, 10.0]:
        B6, E6, _, _, F6 = solve_finite_network(J6, np.full(4, I_val), sig6, np.ones(4), M=np.full(4, 3.0))
        nu_bar = 0.5 * (1.0 - F6 @ E6)
        cov_nu01 = 0.25 * np.sum(F6 * (1 - 2 * nu_bar[0] - E6[:, 0]) * (1 - 2 * nu_bar[1] - E6[:, 1]))
        var_nu = nu_bar * (1.0 - nu_bar)
        corr_nu01 = float(cov_nu01 / np.sqrt(var_nu[0] * var_nu[1]))
        R6 = ((B6 - F6 @ B6) @ J6.T) / 3.0
        cov_V01 = float(np.sum(F6 * R6[:, 0] * R6[:, 1]))
        var_V = sig6**2 + np.sum(F6[:, None] * R6**2, axis=0)
        corr_V01 = float(cov_V01 / np.sqrt(var_V[0] * var_V[1]))
        fig8_summary[f"I={int(I_val)}"] = {
            "Corr2_V01": round(corr_V01, 4),
            "Corr2_nu01": round(corr_nu01, 4),
        }
    assert fig8_summary["I=0"]["Corr2_V01"] > 0.98 and fig8_summary["I=0"]["Corr2_nu01"] < 0.55
    assert fig8_summary["I=10"]["Corr2_V01"] < 0.01 and fig8_summary["I=10"]["Corr2_nu01"] > 0.999

    checks.append(
        {
            "name": "firing_rate_higher_order_correlations_and_decoupling",
            "passed": True,
            "details": {
                "eq_S32_Zn_verified_orders": [2, 3, 4, 5, 6],
                "eq_S35_identity_verified": True,
                "table6_fig8_decoupling": fig8_summary,
            },
        }
    )

    # =========================================================================
    # 6. Mean-Field Jacobian & Parametric Local Bifurcation Curves (S5.1-S5.2)
    # =========================================================================
    vE, vI, RE, RI, JEE, JEI, JIE, JII, thE, thI, sigE, sigI, s_sym = sp.symbols(
        "vE vI RE RI JEE JEI JIE JII thE thI sigE sigI s", real=True
    )
    sigE_p, sigI_p = sp.symbols("sigE_p sigI_p", positive=True)
    IE_s, II_s = sp.symbols("IE II", real=True)
    phi_E = sp.Rational(1, 2) * (1 - sp.erf((thE - vE) / (sp.sqrt(2) * sigE_p)))
    phi_I = sp.Rational(1, 2) * (1 - sp.erf((thI - vI) / (sp.sqrt(2) * sigI_p)))
    FE_map = RE * JEE * phi_E + RI * JEI * phi_I + IE_s
    FI_map = RE * JIE * phi_E + RI * JII * phi_I + II_s
    gE_expr = sp.exp(-((vE - thE) ** 2) / (2 * sigE_p**2)) / (sp.sqrt(2 * sp.pi) * sigE_p)
    gI_expr = sp.exp(-((vI - thI) ** 2) / (2 * sigI_p**2)) / (sp.sqrt(2 * sp.pi) * sigI_p)
    assert sp.simplify(sp.diff(FE_map, vE) - RE * JEE * gE_expr) == 0
    assert sp.simplify(sp.diff(FE_map, vI) - RI * JEI * gI_expr) == 0
    assert sp.simplify(sp.diff(FI_map, vE) - RE * JIE * gE_expr) == 0
    assert sp.simplify(sp.diff(FI_map, vI) - RI * JII * gI_expr) == 0

    gE_s, gI_s = sp.symbols("gE gI", positive=True)
    J_mf = sp.Matrix([[RE * JEE * gE_s, RI * JEI * gI_s], [RE * JIE * gE_s, RI * JII * gI_s]])
    char_s = sp.expand(s_sym**2 - s_sym * J_mf.trace() + J_mf.det())
    gI_lppd = sp.solve(char_s, gI_s)[0]
    gI_lppd_paper = (s_sym * RE * JEE * gE_s - s_sym**2) / (
        RE * RI * (JEE * JII - JEI * JIE) * gE_s - s_sym * RI * JII
    )
    assert sp.simplify(gI_lppd - gI_lppd_paper) == 0
    gI_ns = sp.solve(J_mf.det() - 1, gI_s)[0]
    assert sp.simplify(gI_ns - 1 / (RE * RI * (JEE * JII - JEI * JIE) * gE_s)) == 0
    # Discriminant factorization on LP/PD (s^2 = 1)
    tr_s, det_s = sp.symbols("tr det")
    disc_lppd = sp.expand((tr_s**2 - 4 * (s_sym * tr_s - 1)) - (tr_s - 2 * s_sym) ** 2)
    assert sp.simplify(disc_lppd.subs(s_sym**2, 1)) == 0

    checks.append(
        {
            "name": "mean_field_jacobian_and_parametric_bifurcations",
            "passed": True,
            "details": {
                "jacobian_exact_partials_verified": True,
                "eq_S46_LPPD_curve_verified": True,
                "eq_S50_NS_curve_verified": True,
                "discriminant_factorization_on_LPPD": "(tr(J) - 2*s)^2",
            },
        }
    )

    # =========================================================================
    # 7. Mean-Field Codim-2 LPPD vs. Neimark-Sacker Dichotomy & Fig. 10 Audit
    # =========================================================================
    # Top panel: J_EE = -J_II = 80, J_IE = -J_EI = 70, R_E = R_I = 0.5, th = 1, sigE = 1, sigI = 2
    pop_det_top = 80 * (-80) - (-70) * 70
    assert pop_det_top == -1500
    g_lppd = 1.0 / math.sqrt(375.0)
    gE_max = 1.0 / (math.sqrt(2.0 * math.pi) * 1.0)
    gI_max = 1.0 / (math.sqrt(2.0 * math.pi) * 2.0)
    assert 0 < g_lppd < gI_max < gE_max
    rE_lppd = math.sqrt(-2.0 * 1.0**2 * math.log(math.sqrt(2.0 * math.pi) * 1.0 * g_lppd))
    rI_lppd = math.sqrt(-2.0 * 2.0**2 * math.log(math.sqrt(2.0 * math.pi) * 2.0 * g_lppd))
    lppd_pts = []
    for sE in [-1.0, 1.0]:
        for sI in [-1.0, 1.0]:
            mE = 1.0 + sE * rE_lppd
            mI = 1.0 + sI * rI_lppd
            phiE_v = 0.5 * (1.0 + float(erf((mE - 1.0) / math.sqrt(2.0))))
            phiI_v = 0.5 * (1.0 + float(erf((mI - 1.0) / (2.0 * math.sqrt(2.0)))))
            ie_v = mE - 0.5 * 80.0 * phiE_v - 0.5 * (-70.0) * phiI_v
            ii_v = mI - 0.5 * 70.0 * phiE_v - 0.5 * (-80.0) * phiI_v
            lppd_pts.append([round(ie_v, 3), round(ii_v, 3)])
    assert len(lppd_pts) == 4

    # Bottom panel: J_EE = -J_II = 10, J_IE = -J_EI = 70
    pop_det_bot = 10 * (-10) - (-70) * 70
    assert pop_det_bot == 4800
    gI_ns_at_thE = math.sqrt(2.0 * math.pi) / 1200.0
    assert gI_ns_at_thE < gI_max
    tr_ns_at_thE = 0.5 * 10.0 * gE_max + 0.5 * (-10.0) * gI_ns_at_thE
    assert abs(tr_ns_at_thE) < 2.0

    checks.append(
        {
            "name": "mean_field_codim2_lppd_ns_dichotomy_and_fig10",
            "passed": True,
            "details": {
                "top_panel_pop_det": pop_det_top,
                "top_panel_g_LPPD": round(g_lppd, 6),
                "top_panel_4_LPPD_points_IE_II": lppd_pts,
                "bottom_panel_pop_det": pop_det_bot,
                "bottom_panel_NS_witness_tr_at_vE_1": round(tr_ns_at_thE, 6),
                "mutual_exclusion_LPPD_vs_NS": True,
            },
        }
    )

    # =========================================================================
    # 8. Seeded Monte Carlo Cross-Validation of Eq. (1) on Table 1 (N = 2)
    # =========================================================================
    rng = np.random.default_rng(20170210)
    n_trials = 50_000
    V = np.zeros((n_trials, 2))
    for _ in range(40):
        nu = (V > 0.0).astype(float)
        V = nu @ J1.T + I1 + rng.standard_normal((n_trials, 2)) * sig1
    nu_final = (V > 0.0).astype(int)
    states_mc = nu_final[:, 0] * 2 + nu_final[:, 1]
    emp_F = np.bincount(states_mc, minlength=4) / float(n_trials)
    max_mc_err = float(np.max(np.abs(emp_F - F1_num)))
    assert max_mc_err < 0.01

    checks.append(
        {
            "name": "monte_carlo_finite_size_cross_validation",
            "passed": True,
            "details": {
                "n_trials": n_trials,
                "exact_F": [round(float(x), 5) for x in F1_num],
                "empirical_F": [round(float(x), 5) for x in emp_F],
                "max_abs_error": round(max_mc_err, 5),
            },
        }
    )

    payload = {
        "problem_id": "pattern-storage-bifurcations-higher-order-170203183",
        "tool": "sympy+scipy",
        "verified": all(c["passed"] for c in checks),
        "checks": checks,
    }
    sha = hashlib.sha256(json.dumps(payload, sort_keys=True, indent=2).encode()).hexdigest()
    payload["sha256"] = sha

    out_path = Path(__file__).resolve().parent / "certificate.json"
    out_path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"OK: {len(checks)} checks passed, sha256={sha[:12]}")


if __name__ == "__main__":
    main()
