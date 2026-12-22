import Mathlib

namespace BioProblems.Statements.AtezolizumabValue

/- PMC10570614 · Methods (utility by age and sex), Tables 1–3, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10570614/ -/
noncomputable def utility (a m : ℝ) := 951/1000+212/10000*m-259/1000000*a-32/1000000*a^2
noncomputable def line (p : ℝ) := 47624+(p-2100)*2767/100

theorem nonvacuous : line 2100 = 47624 := by norm_num [line]

end BioProblems.Statements.AtezolizumabValue
