import Mathlib

namespace BioProblems.Statements.HypoxiaRedoxCompatibility

/- PMC13024212, (3)–(7), (11)–(12), §6.5–6.6 (18)–(19)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13024212.1/PMC13024212.1.xml -/

/-- At a fixed substrate steady state, only the hypoxia gains vary. -/
noncomputable def mismatch (J b α β H : ℝ) := (1+α*H)*J-(1+β*H)*b

theorem nonvacuous : mismatch (1/2) 1 1 1 0 ≠ 0 := by norm_num [mismatch]

end BioProblems.Statements.HypoxiaRedoxCompatibility
