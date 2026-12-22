import Mathlib

namespace BioProblems.Statements.ProstateBasinMass

/- PMC5693902 · Eqs. (3)–(7), (9)–(18), Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5693902/ -/
noncomputable def well (x : ℝ) := if x ≤ 0 then (x^2-1)^2 else ((x/2)^2-1)^2
theorem nonvacuous : well (-1)=0 ∧ well 2=0 ∧ well 0=1 := by norm_num [well]

end BioProblems.Statements.ProstateBasinMass
