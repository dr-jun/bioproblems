import Mathlib

namespace BioProblems.Statements.VirtualCohortOverlap

/- PMC10250344, virtual patient selection, equations (1)–(4), Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10250344/ -/
noncomputable def accept (b p q : ℝ) := b*p/q
theorem nonvacuous : accept (1/3) (3/4) (1/4)=1 := by norm_num [accept]

end BioProblems.Statements.VirtualCohortOverlap
