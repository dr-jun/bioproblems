import Mathlib

namespace BioProblems.Statements.DelayedReporterKinetics

/- PMC10992703, Appendix, Model Equations, pharmacodynamic model · https://pmc.ncbi.nlm.nih.gov/articles/PMC10992703/ -/
noncomputable def transfer (k r d a z : ℝ) := k*a/((z+k)*(z+r)*(z+d))
theorem nonvacuous : transfer 2 3 4 5 0 = 5/12 := by norm_num [transfer]

end BioProblems.Statements.DelayedReporterKinetics
