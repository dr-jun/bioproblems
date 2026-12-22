import Mathlib

namespace BioProblems.Statements.PigmentModeThreshold

/- PMC4432648 · Eqs. (14)–(20), Analytical results, Fig. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4432648/ -/
/-- q=(ak)^2/2, r=h^2-1, u=b/(L-b), c=s/(L+s). -/
noncomputable def modeDet (u c r q : ℝ) := 1+(u-r)*q+c*r*q^2
theorem nonvacuous : modeDet 1 (1/4) 4 0 = 1 ∧
    modeDet 1 (1/4) 4 1 < 0 := by norm_num [modeDet]

end BioProblems.Statements.PigmentModeThreshold
