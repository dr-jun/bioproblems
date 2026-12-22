import Mathlib

namespace BioProblems.Statements.ActinOrderCorrection

/- PMC10347367 · Fig. 3a–e and preceding F-actin orientation order formula · https://pmc.ncbi.nlm.nih.gov/articles/PMC10347367/ -/
noncomputable def score (x y : ℝ) :=
  ((Real.sin (2*x)+Real.sin (2*y))/2)^2 + ((Real.cos (2*x)+Real.cos (2*y))/2)^2

theorem nonvacuous : ∃ x y : ℝ, x ≠ y ∧ score x y=0 := by
  refine ⟨0,Real.pi/2,(half_pos Real.pi_pos).ne,?_⟩
  norm_num [score,show 2*(Real.pi/2)=Real.pi by ring]

end BioProblems.Statements.ActinOrderCorrection
