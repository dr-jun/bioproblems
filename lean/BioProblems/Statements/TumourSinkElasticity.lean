import Mathlib

namespace BioProblems.Statements.TumourSinkElasticity

/- PMC9898489, sensitivity Eq. 1 and tumor sink Fig. 5, 0–1500 mL · https://doi.org/10.1186/s13550-023-00958-7 -/
noncomputable def effect (p y dp dy : ℝ) := dy/dp * (p/y)
theorem nonvacuous : effect 5 10 1 2 = 1 := by norm_num [effect]

end BioProblems.Statements.TumourSinkElasticity
