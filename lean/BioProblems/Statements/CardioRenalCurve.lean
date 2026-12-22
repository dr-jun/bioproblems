import Mathlib

namespace BioProblems.Statements.CardioRenalCurve

/- PMC7451992 · Eqs. (1)–(14), capillary filtration and hypertrophy parameters, dapagliflozin simulations -/
noncomputable def contractionValue (x : ℝ) := 199*Real.exp (-1.55*(x-12))+0.079
theorem nonvacuous : contractionValue 12=199.079 := by norm_num [contractionValue]

end BioProblems.Statements.CardioRenalCurve
