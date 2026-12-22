import Mathlib

namespace BioProblems.Statements.MelanomaFluxShare

/- PMC9046868, equation (1), Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9046868/ -/
noncomputable def netGrowth (g a f j : ℝ) := g*a+f-j
theorem nonvacuous : netGrowth 1 2 3 4 = 1 := by norm_num [netGrowth]

end BioProblems.Statements.MelanomaFluxShare
