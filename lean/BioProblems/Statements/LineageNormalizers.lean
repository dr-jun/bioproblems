import Mathlib

namespace BioProblems.Statements.LineageNormalizers

/- PMC13720434 · Output activity and Lineage bias, Eqs. (1)–(3), Supplementary Table S2 -/
noncomputable def fractionScore (a b U V e : ℝ) := (a/U)/(b/V+e)
theorem nonvacuous : 11 < fractionScore 12 5 518 2689 (1/10000) ∧
    fractionScore 12 5 518 2689 (1/10000) < 12 := by norm_num [fractionScore]

end BioProblems.Statements.LineageNormalizers
