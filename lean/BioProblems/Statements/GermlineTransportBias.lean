import Mathlib

namespace BioProblems.Statements.GermlineTransportBias

/- PMC11665215, Eqs. (1)–(8), Proposition 2, Theorems 3 and 5, PGCLC application · https://pmc.ncbi.nlm.nih.gov/articles/PMC11665215/ -/
noncomputable def errorMass (r : ℝ) := 4*r/(1+2*r)
theorem nonvacuous : errorMass (3/4)=6/5 := by norm_num [errorMass]

end BioProblems.Statements.GermlineTransportBias
