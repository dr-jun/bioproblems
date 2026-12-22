import Mathlib

namespace BioProblems.Statements.PluripotentGrowthObservables

/- PMC13792786 · Eqs. 1–20, model discrimination and parameter identifiability · https://pmc.ncbi.nlm.nih.gov/articles/PMC13792786/ -/
noncomputable def nutrient (Y Z r G m X : ℝ) := -(Y*m + Z*(r*m*G))*X

theorem nonvacuous : nutrient 1 1 1 1 1 1 = -2 := by norm_num [nutrient]

end BioProblems.Statements.PluripotentGrowthObservables
