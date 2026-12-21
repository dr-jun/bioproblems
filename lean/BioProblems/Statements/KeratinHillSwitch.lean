import Mathlib

namespace BioProblems.Statements.KeratinHillSwitch

/- PMC3130555, Hill coefficient calculation Eqs. 1–3 and Fig. 4 · https://doi.org/10.1038/msb.2011.22 -/
noncomputable def response (q : ℝ) := q/(1+q)
theorem nonvacuous : response 1 = 1/2 := by norm_num [response]

end BioProblems.Statements.KeratinHillSwitch
