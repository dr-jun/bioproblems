import Mathlib

namespace BioProblems.Statements.BoneLogProbabilities

/- PMC6482048, HCA methods, three probability functions after the TGFβ, RANKL and BDF equations · https://doi.org/10.1007/s11538-018-0416-4 -/
noncomputable def clip (z : ℝ) := min 1 (max 0 z)
theorem nonvacuous : clip 10 = 1 := by norm_num [clip]

end BioProblems.Statements.BoneLogProbabilities
