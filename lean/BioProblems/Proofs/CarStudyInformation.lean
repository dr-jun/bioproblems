import BioProblems.Statements.CarStudyInformation
open BioProblems.Statements.CarStudyInformation

namespace BioProblems.Proofs.CarStudyInformation

/- PMC13580764 · Eqs. (1)–(2), Table 1, Design Optimization to Inform Sampling Windows and Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC13580764/ -/
theorem solution_increment (a b c x y : ℝ) :
    det (a+x^2) (b+y^2) (c+x*y)-det a b c=b*x^2-2*c*x*y+a*y^2 := by unfold det; ring
theorem solution_positive (a b c x y : ℝ) (ha : 0 < a) (h : 0 < det a b c) :
    det a b c ≤ det (a+x^2) (b+y^2) (c+x*y) := by
  rw [← sub_nonneg, solution_increment]
  apply nonneg_of_mul_nonneg_right _ ha
  unfold det at h
  nlinarith [mul_nonneg h.le (sq_nonneg x),sq_nonneg (a*y-c*x)]
theorem solution_parameter_loss : det 1 1 0 < det 4 (1/2) 0 ∧ (1:ℝ)/(1/2)>1 := by
  norm_num [det]
theorem solution_singular : det 1 4 2=0 := by norm_num [det]
theorem solution_joint (a b c t : ℝ) (ha : a ≤ 10) (hb : b ≤ 10) (hc : c ≤ 10)
    (h : t ≤ a+b+c) : 70 ≤ 100-t := by linarith
theorem solution_windows (x y z : ℝ) (a : 2 ≤ x) (b : x ≤ 4) (c : 12 ≤ y)
    (d : y ≤ 18) (e : 32 ≤ z) (f : z ≤ 47) :
    1 ≤ x ∧ x < y ∧ 7 ≤ y ∧ y < z ∧ 14 ≤ z ∧ x ≤ 14 ∧ y ≤ 28 ∧ z ≤ 60 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end BioProblems.Proofs.CarStudyInformation
