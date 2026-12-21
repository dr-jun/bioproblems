import BioProblems.Statements.EmbryoPatternKernel
open BioProblems.Statements.EmbryoPatternKernel

namespace BioProblems.Proofs.EmbryoPatternKernel

/- PMC7529768, Eqs. 1–4, Figs. 4 and 6, T+ and T− pattern distances · https://doi.org/10.1038/s41598-020-73228-4 -/
theorem solution_zero (x y u v : ℝ) : score x y u v=0 ↔ x=u ∧ y=v := by
  unfold score
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),abs_eq_zero,abs_eq_zero,
    sub_eq_zero,sub_eq_zero]
theorem solution_kernel (a b c d s t : ℝ) :
    score (a+b) (c+d) (a+s+(b-s)) (c+t+(d-t)) = 0 := by
  rw [solution_zero]
  constructor <;> ring
theorem solution_threshold (a b lo hi z : ℝ) (ha : 0 < a) :
    (a*lo+b+(a*hi+b))/2 ≤ a*z+b ↔ (lo+hi)/2 ≤ z := by
  have hmul : a*((lo+hi)/2) ≤ a*z ↔ (lo+hi)/2 ≤ z := mul_le_mul_iff_right₀ ha
  rw [← hmul]
  constructor <;> intro h <;> linarith
theorem solution_oppose (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u ≤ 1) :
    a^2+b^2+2*a*b*u ≤ (a+b)^2 := by
  linarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hu)]

end BioProblems.Proofs.EmbryoPatternKernel
