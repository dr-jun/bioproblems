import Mathlib

namespace BioProblems.Statements.CarStudyInformation

/- PMC13580764 · Eqs. (1)–(2), Table 1, Design Optimization to Inform Sampling Windows and Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC13580764/ -/
noncomputable def det (a b c : ℝ) := a*b-c^2
theorem nonvacuous : det 1 1 0=1 ∧ det 4 (1/2) 0=2 := by norm_num [det]

end BioProblems.Statements.CarStudyInformation
