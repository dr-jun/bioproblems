import BioProblems.Statements.RadiumBoneMask
open BioProblems.Statements.RadiumBoneMask

namespace BioProblems.Proofs.RadiumBoneMask

/- PMC7325060, Eqs 2–8, Fig. 4 and calibration text · https://doi.org/10.1186/s12885-020-07084-w -/
theorem solution_wrong_sign (t : ℝ) (ht : 0<t) : 1 < mask t (-0.06) := by
  rw [mask,Real.one_lt_exp_iff]
  exact div_pos_of_neg_of_neg (by linarith) (by norm_num)
theorem solution_decay (t u : ℝ) (ht : 0<t) (hu : 0<u) : 0 < mask t u ∧ mask t u < 1 := by
  rw [mask,Real.exp_lt_one_iff]
  exact ⟨Real.exp_pos _, div_neg_of_neg_of_pos (by linarith) hu⟩
theorem solution_half (h : ℝ) (hh : 0<h) :
    mask h (h/Real.log 2) = 1/2 := by
  unfold mask
  rw [div_div_eq_mul_div, show -h * Real.log 2 / h = -Real.log 2 by field_simp,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num
theorem solution_reversal :
    (3/2:ℝ)+0 < 1+1 ∧ (3/2:ℝ)^2+0^2 > 1^2+1^2 := by norm_num
theorem solution_squared_loss (u v : ℝ) :
    (Real.sqrt ((u^2+v^2)/2))^2 = (u^2+v^2)/2 :=
  Real.sq_sqrt (by positivity)

end BioProblems.Proofs.RadiumBoneMask
