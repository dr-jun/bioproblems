import BioProblems.Statements.BreastSplineAmbiguity
open BioProblems.Statements.BreastSplineAmbiguity

namespace BioProblems.Proofs.BreastSplineAmbiguity

/- PMC10025957 · Fig. 5, nonlinear model, lrm formula and validation cohort · https://pmc.ncbi.nlm.nih.gov/articles/PMC10025957/ -/
theorem solution_tails (x : ℝ) :
    (x ≤ 0 → curve x=0) ∧ (1/2 ≤ x → curve x=3*x/8-3/32) := by
  unfold curve
  constructor
  · intro h
    rw [max_eq_left h,max_eq_left (by linarith : x-1/4 ≤ 0),
      max_eq_left (by linarith : x-1/2 ≤ 0)]
    norm_num
  · intro h
    rw [max_eq_right (by linarith : 0 ≤ x),max_eq_right (by linarith : 0 ≤ x-1/4),
      max_eq_right (by linarith : 0 ≤ x-1/2)]
    ring
theorem solution_incompatible :
    ¬ ∃ a b c d : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 →
      curve x = a*x^3+b*x^2+c*x+d := by
  rintro ⟨a,b,c,d,h⟩
  have h1 := h 0 le_rfl (by norm_num)
  have h2 := h (1/16) (by norm_num) (by norm_num)
  have h3 := h (1/8) (by norm_num) (by norm_num)
  have h4 := h (1/4) (by norm_num) (by norm_num)
  have h5 := h (1/2) (by norm_num) le_rfl
  norm_num [curve] at h1 h2 h3 h4 h5
  linarith
theorem solution_dimensions : 6+2+4*4 = (24:ℕ) ∧ 6+2*2+3*4 = (22:ℕ) := by norm_num

end BioProblems.Proofs.BreastSplineAmbiguity
