import Mathlib

namespace BioProblems.Statements.WipSilencingSwitch

/- PMC4986247, Additional file 1 (9),(10),(25)–(28), cell fate decision · https://pmc.ncbi.nlm.nih.gov/articles/PMC4986247/ -/
noncomputable def rate (a c n w : ℝ) : ℝ := a+c*n/(n+w)
theorem nonvacuous : rate 1 2 1 1 = 2 := by norm_num [rate]

end BioProblems.Statements.WipSilencingSwitch
