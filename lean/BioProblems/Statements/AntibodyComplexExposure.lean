import Mathlib

namespace BioProblems.Statements.AntibodyComplexExposure

/- PMC7576624, PK structural model, Supplemental Methods, equations for amounts and titer · https://pmc.ncbi.nlm.nih.gov/articles/PMC7576624/ -/
def boundMass (D A K c : ℝ) : Prop := 0 ≤ c ∧ c ≤ D ∧ c ≤ A ∧ (D-c)*(A-c)=K*c
theorem nonvacuous : boundMass 2 2 1 1 := by norm_num [boundMass]

end BioProblems.Statements.AntibodyComplexExposure
