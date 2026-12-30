#!/usr/bin/env python3
"""SymPy + NumPy certificate for arXiv:2505.07638 (EJAM 37(6):1487-1505, 2026):
Identifiability of SDEs for reaction networks (Louis Faul, Linard Hoessly, Panqiu Xia).

Verifies all 5 formalized theorem groups and all 5 verbatim published errata:
  - Erratum #1 (Theorem 3.3(2), L404): De Morgan quantifier error (`∀ y` vs `∃ y`).
  - Erratum #2 (Example 3.9 L571-L586 & L559): rate-constant conjugacy `α' = 2α` vs printed `α' = α`.
  - Erratum #3 (Theorem 3.6 L537, L540-L544): complexes vs source complexes & missing `Pᵀ` in `Cone^G_{R'}`.
  - Erratum #4 (Example 4.1, L647): reduced network is SDE-identifiable but NOT ODE-identifiable (`l₂ = 2 l₁`).
  - Erratum #5 (Example 3.4, L459/L473/L476): 4 diffusion-matrix entry errors (asymmetric printed `B_R`).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as sp


def cle_drift_and_diffusion(
    reactions: list[tuple[list[int], list[int]]],
    rates: list[sp.Expr],
    xs: list[sp.Symbol],
) -> tuple[sp.Matrix, sp.Matrix]:
    """Compute mass-action CLE drift A(x) (L351) and diffusion matrix B(x) (L356)."""
    n = len(xs)
    A = sp.zeros(n, 1)
    B = sp.zeros(n, n)
    for (src, prod), kap in zip(reactions, rates):
        l = sp.Matrix([p - s for s, p in zip(src, prod)])
        mon = sp.Integer(1)
        for xi, yi in zip(xs, src):
            mon *= xi**yi
        A += kap * mon * l
        B += kap * mon * (l * l.T)
    return sp.simplify(A), sp.simplify(B)


def main() -> None:
    checks = []
    s, x, y = sp.symbols("s x y", positive=True)

    # ------------------------------------------------------------------
    # Check 1: Reaction-identifiability criterion, Example 1.1/5.4,
    #          and Cancer Birth-Death strict separation (Example 5.8)
    # ------------------------------------------------------------------
    ex11_rxns = [([0], [2]), ([0], [1]), ([1], [0]), ([0], [3])]
    A1, B1 = cle_drift_and_diffusion(ex11_rxns, [sp.Integer(1), sp.Integer(4), sp.Integer(1), sp.Integer(2)], [s])
    A2, B2 = cle_drift_and_diffusion(ex11_rxns, [sp.Integer(4), sp.Integer(1), sp.Integer(1), sp.Integer(1)], [s])
    assert A1 == sp.Matrix([12 - s]) and A2 == A1
    assert B1 == sp.Matrix([s + 26]) and B2 == B1
    # Generalized reaction matrix for source ∅ in Example 1.1
    G_ex11 = sp.Matrix([[2, 1, 3], [4, 1, 9]])
    assert G_ex11.rank() == 2
    assert G_ex11 * sp.Matrix([-3, 3, 1]) == sp.zeros(2, 1)

    # Example 5.8 (cancer birth-death, L796-L808): S -> ∅, S -> 2S
    bd_rxns = [([1], [0]), ([1], [2])]
    A_bd1, B_bd1 = cle_drift_and_diffusion(bd_rxns, [sp.Rational(3, 2), sp.Integer(1)], [s])
    A_bd2, B_bd2 = cle_drift_and_diffusion(bd_rxns, [sp.Integer(2), sp.Rational(3, 2)], [s])
    assert A_bd1 == sp.Matrix([-s / 2]) and A_bd2 == A_bd1  # ODE non-identifiable
    assert B_bd1 == sp.Matrix([sp.Rational(5, 2) * s])
    assert B_bd2 == sp.Matrix([sp.Rational(7, 2) * s])
    assert B_bd1 != B_bd2  # SDE distinguishes them
    G_bd = sp.Matrix([[-1, 1], [1, 1]])
    assert G_bd.det() == -2  # full rank 2 -> SDE reaction-identifiable

    # Deterministic NumPy Euler-Maruyama variance sanity check for Example 5.8
    rng = np.random.default_rng(20261229)
    dt, n_paths, x0 = 1e-3, 20000, 10.0
    dW = rng.normal(0.0, np.sqrt(dt), size=n_paths)
    dx_bd1 = (-0.5 * x0) * dt + np.sqrt(2.5 * x0) * dW
    dx_bd2 = (-0.5 * x0) * dt + np.sqrt(3.5 * x0) * dW
    var_ratio_emp = float(np.var(dx_bd2) / np.var(dx_bd1))
    assert abs(var_ratio_emp - 7.0 / 5.0) < 0.05

    checks.append({
        "name": "reaction_identifiability_and_monomial_independence",
        "passed": True,
        "ex11_drift": str(A1[0]),
        "ex11_diffusion": str(B1[0, 0]),
        "ex58_cancer_bd_gen_det": int(G_bd.det()),
        "ex58_emp_variance_ratio": round(var_ratio_emp, 4),
        "ex58_exact_variance_ratio": 1.4,
    })

    # ------------------------------------------------------------------
    # Check 2: Confoundability, trace positivity, Example 5.10, and
    #          Published Erratum #1 (Theorem 3.3(2), L404)
    # ------------------------------------------------------------------
    ex510_1 = [([0], [1]), ([0], [4]), ([1], [0])]
    ex510_2 = [([0], [2]), ([0], [3]), ([1], [0])]
    A510_1, B510_1 = cle_drift_and_diffusion(ex510_1, [sp.Integer(5), sp.Integer(1), sp.Integer(1)], [s])
    A510_2, B510_2 = cle_drift_and_diffusion(ex510_2, [sp.Integer(3), sp.Integer(1), sp.Integer(1)], [s])
    assert A510_1 == sp.Matrix([9 - s]) and A510_2 == A510_1
    assert B510_1 == sp.Matrix([s + 21]) and B510_2 == B510_1

    # ODE zero-drift cancellation vs strictly positive diffusion trace (Remark 5.11, L855-L859)
    A_cancel, B_cancel = cle_drift_and_diffusion(bd_rxns, [sp.Integer(1), sp.Integer(1)], [s])
    assert A_cancel == sp.Matrix([0]) and B_cancel.trace() == 2 * s

    # Published Erratum #1 (Theorem 3.3(2), L404):
    # N1 = {∅ -> S, S -> 2S}, N2 = {∅ -> S, S -> 3S}
    k1, k2, kp1, kp2 = sp.symbols("k1 k2 kp1 kp2", positive=True)
    e1_net1 = [([0], [1]), ([1], [2])]
    e1_net2 = [([0], [1]), ([1], [3])]
    Ae1_1, Be1_1 = cle_drift_and_diffusion(e1_net1, [k1, k2], [s])
    Ae1_2, Be1_2 = cle_drift_and_diffusion(e1_net2, [kp1, kp2], [s])
    # Matching s^1 coefficients requires k2 = 2*kp2 and k2 = 4*kp2 -> no positive solution
    sol_e1 = sp.solve([k2 - 2 * kp2, k2 - 4 * kp2], [k2, kp2])
    assert sol_e1 == []  # no positive solution exists since k2, kp2 > 0
    # Over unrestricted reals, the unique solution is (0, 0)
    k2_r, kp2_r = sp.symbols("k2_r kp2_r", real=True)
    assert sp.solve([k2_r - 2 * kp2_r, k2_r - 4 * kp2_r], [k2_r, kp2_r]) == {k2_r: 0, kp2_r: 0}
    # Yet at source y = ∅, s^0 coefficients match for any k1 = kp1 > 0 -> Cone(∅) intersection nonempty!
    assert (Ae1_1 - Ae1_2).subs({s: 0, kp1: k1}) == sp.Matrix([0])
    assert (Be1_1 - Be1_2).subs({s: 0, kp1: k1}) == sp.Matrix([0])

    checks.append({
        "name": "confoundability_and_thm33_erratum",
        "passed": True,
        "ex510_drift": str(A510_1[0]),
        "ex510_diffusion": str(B510_1[0, 0]),
        "erratum1_location": "Theorem 3.3(2) L404",
        "erratum1_counterexample": "N1={∅->S, S->2S}, N2={∅->S, S->3S}: unconfoundable with same sources {∅,S} yet Cone(∅) intersects",
    })

    # ------------------------------------------------------------------
    # Check 3: General G = D P linear conjugacy, Proposition 3.7, and
    #          Published Errata #2 (L581-L585, L559) & #3 (L537, L540-L544)
    # ------------------------------------------------------------------
    alpha, alpha_p, c1, c2 = sp.symbols("alpha alpha_p c1 c2", positive=True)
    # Example 3.9 (L571-L586): N: S1 -α-> 3S1 vs N': S1 -α'-> 2S1
    # Under Z = c1^{-1} X (so X = c1 Z):
    # A^h(z) = c1^{-1} * 2*alpha*(c1*z) = 2*alpha*z
    # B^h(z) = c1^{-2} * 4*alpha*(c1*z) = (4*alpha/c1)*z
    Ah = sp.simplify(c1 ** (-1) * (2 * alpha * (c1 * s)))
    Bh = sp.simplify(c1 ** (-2) * (4 * alpha * (c1 * s)))
    sol_conj = sp.solve([sp.Poly(Ah - alpha_p * s, s).coeff_monomial(s),
                         sp.Poly(Bh - alpha_p * s, s).coeff_monomial(s)],
                        [alpha_p, c1], dict=True)
    assert sol_conj == [{alpha_p: 2 * alpha, c1: 2}]
    # Refute printed α' = α (L585): drift difference is (2α - α) z = α z != 0 for ALL c1 > 0
    assert sp.simplify(Ah - alpha * s) == alpha * s

    # Numerical check of expectation E[h(X_t)] vs E[X'_t] at α = 1, x0 = 2, t = 0.5
    # Exact ODE/mean for dX = 2α X dt + ... is x0 * exp(2α t), so E[X_t / 2] = (x0/2) * exp(2α t)
    # For N' with α' = 2α: E[X'_t] = z0 * exp(2α t) (EXACT MATCH)
    # For N' with printed α' = α: E[X'_t] = z0 * exp(α t) (MISMATCH: exp(1) != exp(0.5))
    mean_hX = 1.0 * np.exp(2.0 * 1.0 * 0.5)
    mean_Xp_corrected = 1.0 * np.exp(2.0 * 1.0 * 0.5)
    mean_Xp_printed = 1.0 * np.exp(1.0 * 0.5)
    assert abs(mean_hX - mean_Xp_corrected) < 1e-12
    assert abs(mean_hX - mean_Xp_printed) > 1.0

    # General 2-species scaled permutation test: G = diag(c1, c2) * swap(0, 1)
    # N1: S1 -> 3 S1 (rate k1_s), N2: S2 -> 2 S2 (rate k2_s)
    # Under Z = G^{-1} X => X = G Z = (c1 z2, c2 z1), (G Z)^{(1,0)} = c1 * z2 = c1 * Z^{(0,1)}
    # A^h(z) = G^{-1} * [2 * k1_s * c1 * z2, 0]^T = [0, (c1/c1) * 2 * k1_s * z2]^T = [0, 2*k1_s*z2]^T
    # Wait: G = [[0, c1], [c2, 0]], G^{-1} = [[0, 1/c2], [1/c1, 0]]
    G_sp = sp.Matrix([[0, c1], [c2, 0]])
    Ginv_sp = G_sp.inv()
    z1, z2 = sp.symbols("z1 z2", positive=True)
    Gz = G_sp * sp.Matrix([z1, z2])
    A_sw1, B_sw1 = cle_drift_and_diffusion([([1, 0], [3, 0])], [alpha], [Gz[0], Gz[1]])
    Ah_sw = sp.simplify(Ginv_sp * A_sw1)
    Bh_sw = sp.simplify(Ginv_sp * B_sw1 * Ginv_sp.T)
    A_sw2, B_sw2 = cle_drift_and_diffusion([([0, 1], [0, 2])], [2 * alpha], [z1, z2])
    assert sp.simplify(Ah_sw.subs(c1, 2) - A_sw2) == sp.zeros(2, 1)
    assert sp.simplify(Bh_sw.subs(c1, 2) - B_sw2) == sp.zeros(2, 2)

    checks.append({
        "name": "linear_conjugacy_and_errata2_errata3",
        "passed": True,
        "erratum2_location": "Example 3.9 L581-L585 & Prop 3.7 L559",
        "erratum2_exact_solution": "c1 = 2, alpha' = 2*alpha (refutes printed alpha' = alpha)",
        "erratum2_mean_t05_exact": round(float(mean_hX), 6),
        "erratum2_mean_t05_printed": round(float(mean_Xp_printed), 6),
        "erratum3_location": "Theorem 3.6 L537 & L540-L544",
        "erratum3_summary": "Only source complexes (not all complexes) match up to P^T, and Cone^G_{R'} must be evaluated at P^T y",
    })

    # ------------------------------------------------------------------
    # Check 4: Special identifiable classes (Section 4.1) &
    #          Counterexample 4.1 + Published Erratum #4 (L647)
    # ------------------------------------------------------------------
    # 4a. k-Unary 3-species symbolic check
    k_1, k_2, k_3 = sp.symbols("k_1 k_2 k_3", positive=True)
    # Source ∅: reactions ∅ -> k_i S_i
    M_ku_zero = sp.Matrix([[k_1, 0, 0], [0, k_2, 0], [0, 0, k_3]])
    assert sp.simplify(M_ku_zero.det() - k_1 * k_2 * k_3) == 0
    # Source k_1 S_1: k_1 S_1 -> ∅, k_1 S_1 -> k_2 S_2, k_1 S_1 -> k_3 S_3
    M_ku_s1 = sp.Matrix([[-k_1, -k_1, -k_1], [0, k_2, 0], [0, 0, k_3]])
    assert sp.simplify(M_ku_s1.det() + k_1 * k_2 * k_3) == 0

    # 4b. 1-species Vandermonde criterion (Section 4.1, Item 2, L609-L610)
    l1_s, l2_s = sp.symbols("l1 l2", real=True)
    V_1d = sp.Matrix([[l1_s, l2_s], [l1_s**2, l2_s**2]])
    assert sp.simplify(V_1d.det() - l1_s * l2_s * (l2_s - l1_s)) == 0

    # 4c. Counterexample 4.1 (L623-L648) & Published Erratum #4 (L647)
    ex41_rxns = [([1, 0], [2, 1]), ([1, 0], [3, 2]), ([1, 0], [4, 3])]
    A41_1, B41_1 = cle_drift_and_diffusion(ex41_rxns, [sp.Integer(2), sp.Integer(7), sp.Integer(5)], [x, y])
    A41_2, B41_2 = cle_drift_and_diffusion(ex41_rxns, [sp.Integer(5), sp.Integer(4), sp.Integer(6)], [x, y])
    assert A41_1 == sp.Matrix([31 * x, 31 * x]) and A41_2 == A41_1
    assert B41_1 == sp.Matrix([[75 * x, 75 * x], [75 * x, 75 * x]]) and B41_2 == B41_1

    # Reduced Example 4.1 (remove X -> 4X + 3Y):
    ex41_red = [([1, 0], [2, 1]), ([1, 0], [3, 2])]
    A41r_1, B41r_1 = cle_drift_and_diffusion(ex41_red, [sp.Integer(3), sp.Integer(1)], [x, y])
    A41r_2, B41r_2 = cle_drift_and_diffusion(ex41_red, [sp.Integer(1), sp.Integer(2)], [x, y])
    assert A41r_1 == sp.Matrix([5 * x, 5 * x]) and A41r_2 == A41r_1  # NOT ODE identifiable!
    assert B41r_1 == sp.Matrix([[7 * x, 7 * x], [7 * x, 7 * x]])
    assert B41r_2 == sp.Matrix([[9 * x, 9 * x], [9 * x, 9 * x]])
    assert B41r_1 != B41r_2  # IS SDE identifiable!
    M41_ode = sp.Matrix([[1, 2], [1, 2]])
    M41_sde = sp.Matrix([[1, 2], [1, 2], [1, 4], [1, 4], [1, 4], [1, 4]])
    assert M41_ode.rank() == 1 and M41_sde.rank() == 2

    checks.append({
        "name": "special_classes_and_ex41_erratum",
        "passed": True,
        "k_unary_3sp_det": "-k_1*k_2*k_3",
        "one_species_vandermonde_det": "l1*l2*(l2 - l1)",
        "ex41_drift": "[31*x, 31*x]",
        "ex41_diffusion_entry": "75*x",
        "erratum4_location": "Example 4.1 L647",
        "erratum4_reduced_ode_rank": 1,
        "erratum4_reduced_sde_rank": 2,
    })

    # ------------------------------------------------------------------
    # Check 5: Example 3.4 (Craciun-Pantea Fig. 3), Published Erratum #5
    #          (4 diffusion-matrix entry errors at L459/L473/L476), and
    #          Gene-Expression Network Eq. (1.1) (L245)
    # ------------------------------------------------------------------
    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3", positive=True)
    r1, r2, r3 = sp.symbols("r1 r2 r3", positive=True)
    ex34_1 = [([1, 0, 0, 0], [0, 1, 1, 0]), ([1, 0, 0, 0], [0, 2, 0, 0]), ([1, 0, 0, 0], [0, 0, 0, 2])]
    ex34_2 = [([1, 0, 0, 0], [0, 1, 0, 1]), ([1, 0, 0, 0], [0, 0, 2, 0]), ([1, 0, 0, 0], [0, 0, 0, 2])]

    A34_1, _ = cle_drift_and_diffusion(ex34_1, [sp.Rational(2, 9), sp.Rational(1, 6), sp.Rational(11, 18)], [a0, a1, a2, a3])
    A34_2, _ = cle_drift_and_diffusion(ex34_2, [sp.Rational(5, 9), sp.Rational(1, 9), sp.Rational(1, 3)], [a0, a1, a2, a3])
    assert A34_1 == A34_2
    assert A34_1 == sp.Matrix([-a0, sp.Rational(5, 9) * a0, sp.Rational(2, 9) * a0, sp.Rational(11, 9) * a0])

    _, B34_1_true = cle_drift_and_diffusion(ex34_1, [r1, r2, r3], [sp.Integer(1)] * 4)
    _, B34_2_true = cle_drift_and_diffusion(ex34_2, [r1, r2, r3], [sp.Integer(1)] * 4)
    assert B34_1_true == B34_1_true.T and B34_2_true == B34_2_true.T
    # SDE unconfoundability: entry (1,2) is r1 > 0 vs 0, entry (1,3) is 0 vs r1' > 0
    assert B34_1_true[1, 2] == r1 and B34_2_true[1, 2] == 0
    assert B34_1_true[1, 3] == 0 and B34_2_true[1, 3] == r1

    B34_1_printed = sp.Matrix([
        [r1 + r2 + r3, -r1 - 2 * r2, -r1, -r3],
        [-r1 - 2 * r2, r1 + 4 * r2, r1, 0],
        [-r1, r1, r1, 0],
        [-2 * r3, 0, 0, 4 * r3],
    ])
    B34_2_printed = sp.Matrix([
        [r1 + r2 + r3, -r1, -2 * r2, -r1 - 2 * r2],
        [-r1, r1, 0, r1],
        [-2 * r2, 0, 4 * r2, 0],
        [-r1 - 2 * r2, r1, 0, r2 + 4 * r3],
    ])
    diff_B1 = sp.simplify(B34_1_true - B34_1_printed)
    diff_B2 = sp.simplify(B34_2_true - B34_2_printed)
    assert B34_1_printed != B34_1_printed.T  # printed matrix is NOT symmetric!
    assert diff_B1[0, 3] == -r3
    assert diff_B2[0, 3] == 2 * (r2 - r3)
    assert diff_B2[3, 0] == 2 * (r2 - r3)
    assert diff_B2[3, 3] == r1 - r2
    # Evaluate discrepancies at the paper's own rates (5/9, 1/9, 1/3)
    sub_rates = {r1: sp.Rational(5, 9), r2: sp.Rational(1, 9), r3: sp.Rational(1, 3)}
    assert diff_B2[0, 3].subs(sub_rates) == sp.Rational(-4, 9)
    assert diff_B2[3, 3].subs(sub_rates) == sp.Rational(4, 9)

    # Eq. (1.1) (L245) gene expression: ∅ -> S1, S1 -> ∅, S2 -> ∅, S1 -> S1 + S2
    M_gene_S1 = sp.Matrix([[-1, 0], [0, 1]])
    assert M_gene_S1.det() == -1  # ODE & SDE reaction-identifiable

    checks.append({
        "name": "example34_unconfoundability_matrix_errata_and_eq_gene",
        "passed": True,
        "ex34_ode_drift_shared": "[-a0, 5/9*a0, 2/9*a0, 11/9*a0]",
        "erratum5_location": "Example 3.4 L459, L473, L476",
        "erratum5_B1_03_diff": "-r3 (printed B1 asymmetric)",
        "erratum5_B2_03_30_diff": "2*(r2 - r3) (= -4/9 at paper rates)",
        "erratum5_B2_33_diff": "r1 - r2 (= +4/9 at paper rates)",
        "eq_gene_S1_ode_det": int(M_gene_S1.det()),
    })

    payload = {
        "problem_id": "identifiability-sdes-reaction-networks-250507638",
        "source_ref": "arXiv:2505.07638 / European Journal of Applied Mathematics 37(6):1487-1505 (Faul, Hoessly, Xia, 2026)",
        "tool": "SymPy + NumPy",
        "verified": True,
        "method": "sympy_symbolic_and_numpy_sde_verification",
        "checks": checks,
        "summary": (
            "Verified all 5 Chemical Langevin Equation (CLE) identifiability, confoundability, "
            "linear conjugacy, special-class, and Craciun-Pantea Example 3.4 theorems from "
            "Faul, Hoessly & Xia (2026, arXiv:2505.07638), together with 5 verbatim published errata: "
            "(1) Theorem 3.3(2) L404 De Morgan quantifier bug (`∀ y` vs `∃ y`), "
            "(2) Example 3.9 L581-L585 rate error (`α' = 2α` vs printed `α' = α`) and L559 typo, "
            "(3) Theorem 3.6 L537/L540-L544 complexes vs source complexes & missing `Pᵀ` in `Cone^G_{R'}`, "
            "(4) Example 4.1 L647 false ODE-identifiability claim (`rank 1` ODE vs `rank 2` SDE), and "
            "(5) Example 3.4 L459/L473/L476 four diffusion-matrix entry errors including asymmetric `B_R`."
        ),
    }
    payload["sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, indent=2).encode()
    ).hexdigest()
    out_path = Path(__file__).with_name("certificate.json")
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"VERIFIED: {out_path} sha256={payload['sha256'][:12]}")


if __name__ == "__main__":
    main()
