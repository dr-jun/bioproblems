import BioProblems.Statements.CombinatorialTLNStableFixedPoints

/-!
# Formal Proofs for Stable Fixed Points of Combinatorial Threshold-Linear Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
the verbatim sign erratum in `Theorem thm:cliques-evals` (`L432`) printing `|sigma|(1 - eps) - eps`
instead of `|sigma|(1 - eps) + eps` for Curto, Geneson, and Morrison (2019, `arXiv:1909.02947`).
-/

namespace BioProblems.CombinatorialTLNStableFixedPoints

noncomputable section

open Finset

/-! ### Suite 1: Exact Clique Matrix Spectrum (`Theorem thm:cliques-evals`, L432 Corrected) -/

theorem solution_clique_eigenvalues_and_stability :
    -- All-ones vector is an exact eigenvector with true Perron eigenvalue `k (1 - eps) + eps`
    (∀ {k : ℕ} (eps : ℝ) (i : Fin k),
      (∑ j : Fin k, cliqueMat eps i j * (1 : ℝ)) = cliquePerronTrue (k : ℝ) eps * 1) ∧
    -- Every zero-sum vector `sum v = 0` is an exact eigenvector with eigenvalue `eps` (multiplicity `k - 1`)
    (∀ {k : ℕ} (eps : ℝ) (v : Fin k → ℝ), (∑ j : Fin k, v j = 0) →
      ∀ i : Fin k, (∑ j : Fin k, cliqueMat eps i j * v j) = eps * v i) ∧
    -- Exact trace identity: `(k - 1) * eps + cliquePerronTrue k eps = k`
    (∀ k eps : ℝ, (k - 1) * eps + cliquePerronTrue k eps = k) := by
  refine ⟨?_, ?_, fun _ _ => by unfold cliquePerronTrue; ring⟩
  · intro k eps i
    unfold cliqueMat cliquePerronTrue
    have hsplit : ∑ j : Fin k, (if i = j then (1 : ℝ) else 1 - eps) * 1 =
        (∑ j : Fin k, (1 - eps)) + eps := by
      have h1 : ∀ j : Fin k, (if i = j then (1 : ℝ) else 1 - eps) * 1 =
          (1 - eps) + if i = j then eps else 0 := fun j => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro k eps v hv i
    unfold cliqueMat
    have h1 : ∀ j : Fin k, (if i = j then (1 : ℝ) else 1 - eps) * v j =
        (1 - eps) * v j + if i = j then eps * v j else 0 := fun j => by split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, zero_add,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### Suite 2: Clique-Minus-One-Edge Perron Eigenvector & Eigenvalue (`Lemma lemma:eigenvalue`, L568) -/

theorem solution_clique_minus_one_edge_perron_eigenvalue :
    -- Exact verification of both distinct row equations for `[c, 1, ..., 1]` in `Lemma lemma:eigenvalue`
    ∀ n a b : ℝ, 0 < a → a ≤ b → 2 ≤ n →
      let c := minusEdgeC n a b
      let lam := minusEdgeLam n a b
      1 * c + (n - 2) * a + b = lam * c ∧
      a * c + 1 + (n - 2) * a = lam := by
  intro n a b ha hab hn
  dsimp only
  unfold minusEdgeC minusEdgeLam
  have hrad : 0 ≤ n ^ 2 + 4 * ((b - a) / a) := by
    have hba : 0 ≤ (b - a) / a := div_nonneg (by linarith) (le_of_lt ha)
    nlinarith
  set R := Real.sqrt (n ^ 2 + 4 * ((b - a) / a))
  have hR2 : R ^ 2 = n ^ 2 + 4 * ((b - a) / a) := Real.sq_sqrt hrad
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hquad : a * R ^ 2 = a * n ^ 2 + 4 * (b - a) := by
    rw [hR2]; field_simp [ha0]
  constructor
  · linear_combination -(1 / 4) * hquad
  · ring

/-! ### Suite 3: Degree-Bound Instability Criteria (`Theorem thm:degree-bounds`, L590-L592) -/

theorem solution_degree_bound_instability_criterion :
    -- Criterion 1 (`L592`): if `d < n - 1` and `delta > eps * d / (n - 1 - d)`, then row sum strictly exceeds `n`
    (∀ n d eps delta : ℝ, d < n - 1 →
      (eps * d / (n - 1 - d) < delta ↔ n < uniformRowSum n d eps delta)) ∧
    -- Criterion 2 (`L590`): if `0 < eps < 1`, `2 <= n`, and `delta > eps * (n^2 - n - 1) / (1 - eps)`,
    -- then the clique-minus-one-edge Perron eigenvalue `lam > n = tr(I - W)` (ruling out stability)!
    (∀ n eps delta : ℝ, 0 < eps → eps < 1 → 2 ≤ n →
      eps * (n ^ 2 - n - 1) / (1 - eps) < delta →
      n < minusEdgeLam n (1 - eps) (1 + delta)) := by
  refine ⟨?_, ?_⟩
  · intro n d eps delta hdn
    unfold uniformRowSum
    have hpos : 0 < n - 1 - d := by linarith
    rw [div_lt_iff₀ hpos]
    constructor <;> intro h <;> nlinarith
  · intro n eps delta he0 he1 hn hdel
    unfold minusEdgeLam
    have h1e : 0 < 1 - eps := by linarith
    have h1e0 : 1 - eps ≠ 0 := ne_of_gt h1e
    have hdel_mul : eps * (n ^ 2 - n - 1) < delta * (1 - eps) := (div_lt_iff₀ h1e).mp hdel
    have hba : (1 + delta - (1 - eps)) / (1 - eps) = (delta + eps) / (1 - eps) := by ring
    set L := 2 * (n - eps) / (1 - eps) - n
    have hL2 : L ^ 2 < n ^ 2 + 4 * ((1 + delta - (1 - eps)) / (1 - eps)) := by
      rw [hba]
      have hdiff : n ^ 2 + 4 * ((delta + eps) / (1 - eps)) - L ^ 2 =
          4 * (delta * (1 - eps) - eps * (n ^ 2 - n - 1) + eps ^ 2 * (n - 2)) / (1 - eps) ^ 2 := by
        dsimp only [L]
        field_simp [h1e0]
        ring
      have hpos : 0 < 4 * (delta * (1 - eps) - eps * (n ^ 2 - n - 1) + eps ^ 2 * (n - 2)) / (1 - eps) ^ 2 :=
        div_pos (by nlinarith [sq_nonneg eps]) (sq_pos_of_pos h1e)
      linarith
    have hlt_sqrt : L < Real.sqrt (n ^ 2 + 4 * ((1 + delta - (1 - eps)) / (1 - eps))) := by
      by_cases hL0 : L ≤ 0
      · exact lt_of_le_of_lt hL0 (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg L]))
      · push Not at hL0
        rw [← Real.sqrt_sq (le_of_lt hL0)]
        exact Real.sqrt_lt_sqrt (sq_nonneg L) hL2
    have hmul := mul_lt_mul_of_pos_left hlt_sqrt (div_pos h1e (by norm_num : (0 : ℝ) < 2))
    have hLHS : 1 - (1 - eps) + (1 - eps) / 2 * (n + L) = n := by
      dsimp only [L]; field_simp [h1e0]; ring
    linarith

/-! ### Suite 4: Composite-Clique Row-Sum Threshold (`Theorem thm:composite-unstable`, L741-L745) -/

theorem solution_composite_clique_row_sum_bound :
    ∀ n m eps delta : ℝ, 0 < eps → eps < delta → 2 ≤ m →
      (eps * (n - m) + delta * (n - 1)) / (eps + delta) = n - m + delta * (m - 1) / (eps + delta) ∧
      n - (m + 1) / 2 < (eps * (n - m) + delta * (n - 1)) / (eps + delta) := by
  intro n m eps delta he hed hm
  have hsum : 0 < eps + delta := by linarith
  have hsum0 : eps + delta ≠ 0 := ne_of_gt hsum
  have heq : (eps * (n - m) + delta * (n - 1)) / (eps + delta) =
      n - m + delta * (m - 1) / (eps + delta) := by
    field_simp [hsum0]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hgt : (m - 1) / 2 < delta * (m - 1) / (eps + delta) := by
    rw [div_lt_div_iff₀ (by norm_num) hsum]
    nlinarith
  linarith

/-! ### Suite 5: Verbatim Published Erratum in `Theorem thm:cliques-evals` (`L432`) -/

theorem solution_verbatim_erratum_clique_perron_eigenvalue_sign :
    -- Printed `L432` `k (1 - eps) - eps` understates true Perron eigenvalue `k (1 - eps) + eps` by `2 eps`,
    -- and violates trace identity `(k - 1) eps + lam_max = k` by `-2 eps != 0` whenever `eps > 0`!
    (∀ k eps : ℝ, cliquePerronTrue k eps - cliquePerronPrinted k eps = 2 * eps) ∧
    (∀ k eps : ℝ, 0 < eps → cliquePerronPrinted k eps < cliquePerronTrue k eps) ∧
    (∀ k eps : ℝ, 0 < eps → (k - 1) * eps + cliquePerronPrinted k eps ≠ k) := by
  refine ⟨fun _ _ => by unfold cliquePerronTrue cliquePerronPrinted; ring,
    fun _ _ he => by unfold cliquePerronTrue cliquePerronPrinted; linarith,
    fun _ _ he h => by unfold cliquePerronPrinted at h; linarith⟩

end

end BioProblems.CombinatorialTLNStableFixedPoints
