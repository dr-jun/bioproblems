import BioProblems.Statements.StemCellDiffusionBalance

open BioProblems.Statements.StemCellDiffusionBalance

namespace BioProblems.Proofs.StemCellDiffusionBalance

noncomputable section

open Finset

theorem solution_counterexample :
    literal 2 ![(1:ℝ)/2,1/2] 0 = 1/2 ∧
    mixing 2 ![(1:ℝ)/2,1/2] 0 = 0 ∧
    (∑ i, literal 2 ![(1:ℝ)/2,1/2] i) = 1 := by
  norm_num [literal,mixing,meanY,Fin.sum_univ_two]

theorem solution_balance : TargetBalance := by
  intro n hn D y
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [mixing, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, meanY]
  field_simp
  ring

theorem solution_leak (n : ℕ) (D : ℝ) (y : Fin n → ℝ) :
    ∑ i, literal D y i = D * ((n:ℝ)-1) * meanY y := by
  simp only [literal, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, meanY, div_eq_mul_inv]
  ring

theorem solution_pairwise (n : ℕ) (D : ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    mixing D y i - mixing D y j = -D * (y i - y j) ∧
    literal D y i - literal D y j = -(D/n) * (y i - y j) := by
  unfold mixing literal
  constructor <;> ring

theorem solution_dissipation (n : ℕ) (hn : 0 < n) (D : ℝ) (y : Fin n → ℝ) :
    (∑ i, y i * mixing D y i) = -D * spread y := by
  calc
    _ = (∑ i, ((-D)*(y i-meanY y)^2 + meanY y * mixing D y i)) := by
      apply sum_congr rfl
      intro i _
      unfold mixing
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, solution_balance n hn D y]
      simp [spread]

theorem solution_synchrony (n : ℕ) (hn : 0 < n) (D : ℝ) (hD : 0 < D)
    (y : Fin n → ℝ) :
    ((∑ i, y i * mixing D y i) = 0 ↔ ∀ i, y i = meanY y) := by
  rw [solution_dissipation n hn D y, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hD.ne')]
  unfold spread
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i - meanY y))]
  simp [sub_eq_zero]

/-- The exponential inside the denominator in (1) is not itself the
bounded response. At zero input they differ. -/
theorem solution_gate (z : ℝ) :
    0 < 1/(1+Real.exp (-z)) ∧ 1/(1+Real.exp (-z)) < 1 ∧
    Real.exp 0 ≠ 1/(1+Real.exp 0) := by
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr
    (lt_add_of_pos_right _ (Real.exp_pos _)), by norm_num⟩

end

end BioProblems.Proofs.StemCellDiffusionBalance
