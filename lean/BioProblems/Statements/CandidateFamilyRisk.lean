import Mathlib

namespace BioProblems.Statements.CandidateFamilyRisk

/- PMC8142878 · Hypotheses (1a,b), (2), Control the Error Rate, Case 1 and Case 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8142878/ -/
def law (x y z : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1
def valid (a x y z : ℝ) : Prop := law x y z ∧ x+z ≤ a ∧ y+z ≤ a

theorem nonvacuous : valid (1/40) (1/80) (1/80) 0 := by norm_num [valid,law]

end BioProblems.Statements.CandidateFamilyRisk
