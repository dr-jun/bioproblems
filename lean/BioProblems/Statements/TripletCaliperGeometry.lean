import Mathlib

namespace BioProblems.Statements.TripletCaliperGeometry

/- PMC3859481 · Eqs. (4)–(8), balance, simulation and empirical comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC3859481/ -/
noncomputable def meanDist (a b c : ℝ) := (a+b+c)/3
noncomputable def risk (n m v b : ℝ) := v/(n+m)+(m*b/(n+m))^2
theorem nonvacuous : meanDist 1 1 0 = 2/3 ∧ meanDist 1 1 1 = 1 := by norm_num [meanDist]

end BioProblems.Statements.TripletCaliperGeometry
