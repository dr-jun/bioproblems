import BioProblems.Statements.RelaxationSignRecovery
open BioProblems.Statements.RelaxationSignRecovery

namespace BioProblems.Proofs.RelaxationSignRecovery

/- PMC12906116 · Mechanical characterization equations (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12906116/ -/
theorem solution_wrong_sign (p τ a b : ℝ) (hp : 0 < p) (ht : 0 < τ) (h : a < b) :
    p*Real.exp (a/τ) < p*Real.exp (b/τ) ∧ mode p τ b < mode p τ a := by
  exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right h ht)) hp,
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) ht)) hp⟩
theorem solution_square (x y : ℝ) : x^2+y^2=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩
  · rintro ⟨rfl,rfl⟩
    norm_num
theorem solution_hankel (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : x ≠ y) :
    0 < (p+q)*(p*x^2+q*y^2)-(p*x+q*y)^2 := by
  have h := mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))
  convert! h using 1
  ring
theorem solution_recurrence (p q x y : ℝ) :
    p*x^3+q*y^3=(x+y)*(p*x^2+q*y^2)-x*y*(p*x+q*y) := by ring
theorem solution_volume (p q V : ℝ) (h : V ≠ 0) : (p*V)*(q/V)=p*q := by field_simp

end BioProblems.Proofs.RelaxationSignRecovery
