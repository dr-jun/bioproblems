import Mathlib

namespace BioProblems.Statements.HydroxyureaAbsorptionAlias

/- PMC13305921 · Eqs. (1)–(4), Table 2, noncompartmental method and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC13305921/ -/
noncomputable def curve (a b V D u v : ℝ) := D*a*(v-u)/(V*(a-b))
theorem nonvacuous : curve 2 1 1 1 (1/4) (1/2) = 1/2 := by norm_num [curve]

end BioProblems.Statements.HydroxyureaAbsorptionAlias
