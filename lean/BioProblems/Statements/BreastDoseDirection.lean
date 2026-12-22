import Mathlib

namespace BioProblems.Statements.BreastDoseDirection

/- PMC5801768 · Methods (BSA and dose reduction), Tables 2–3, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5801768/ -/
noncomputable def deviation (a e : ℝ) := |a-e|/e*100
noncomputable def decrease (a e : ℝ) := max 0 (e-a)/e*100

def fits (n r a : ℕ) : Prop :=
  (2*r-1)*((2*a+1)*(243-2*n+2*a)) ≤ 200*((2*n-2*a+1)*(101-2*a)) ∧
  200*((2*n-2*a+1)*(101-2*a)) < (2*r+1)*((2*a+1)*(243-2*n+2*a))

instance (n r a : ℕ) : Decidable (fits n r a) := by unfold fits; infer_instance

theorem nonvacuous : fits 65 241 12 ∧ fits 77 213 16 := by decide

end BioProblems.Statements.BreastDoseDirection
