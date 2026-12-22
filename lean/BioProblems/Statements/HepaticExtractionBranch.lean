import Mathlib

namespace BioProblems.Statements.HepaticExtractionBranch

/- PMC12151198 · In vitro clearance, equations (1)–(11), Table of hepatic clearance predictions · https://pmc.ncbi.nlm.nih.gov/articles/PMC12151198/ -/
noncomputable def liver (q a : ℝ) := q*a/(q+a)
theorem nonvacuous : liver 2 1=2/3 ∧ liver 1 2=2/3 := by norm_num [liver]

end BioProblems.Statements.HepaticExtractionBranch
