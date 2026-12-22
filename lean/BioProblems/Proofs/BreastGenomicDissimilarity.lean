import BioProblems.Statements.BreastGenomicDissimilarity

noncomputable section
namespace BioProblems.Proofs.BreastGenomicDissimilarity
open BioProblems.Statements.BreastGenomicDissimilarity

theorem solution_bounds (x : ℝ) : 0<weight x ∧ weight x<1 := by
  unfold weight
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos ((x-10)/4)])⟩

theorem solution_diagonal (x : ℝ) : 0<dissim x 1 := by
  have h := (solution_bounds x).1
  simp only [dissim,sub_self,mul_zero,add_zero]
  unfold curve; positivity

theorem solution_curve : StrictAnti curve := by
  intro x y h
  unfold curve
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (by positivity))) _)

theorem solution_correlation (x : ℝ) : StrictAnti (dissim x) := by
  intro a b h
  obtain ⟨hp,hu⟩ := solution_bounds x
  unfold dissim
  exact add_lt_add_of_lt_of_lt (mul_lt_mul_of_pos_left (solution_curve h) (by positivity))
    (mul_lt_mul_of_pos_left (by linarith) (by linarith))

theorem solution_unidentifiable (x y : ℝ) : dissim x 0=dissim y 0 := by
  norm_num [dissim,curve]

theorem solution_distance (x y r : ℝ) (h : x<y)
    (hr : curve r ≠ 1-r) : dissim x r ≠ dissim y r := by
  have hw : weight y < weight x := by
    unfold weight
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (by linarith)) _)
  have g := mul_ne_zero (sub_ne_zero.mpr hw.ne') (sub_ne_zero.mpr hr)
  intro he
  apply g
  unfold dissim at he
  linarith

end BioProblems.Proofs.BreastGenomicDissimilarity
