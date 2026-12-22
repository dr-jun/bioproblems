import Mathlib

namespace BioProblems.Statements.PediatricMetaboliteExposure

/- PMC7818442 · Population pharmacokinetics, Tables 2–3, Fig. 3, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7818442/ -/
noncomputable def absorption (f z : ℝ) := (z*f/(1-f))/(1+z*f/(1-f))
theorem nonvacuous : absorption (33/50) 1 = 33/50 := by norm_num [absorption]

end BioProblems.Statements.PediatricMetaboliteExposure
