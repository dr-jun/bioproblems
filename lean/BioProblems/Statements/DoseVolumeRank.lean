import Mathlib

namespace BioProblems.Statements.DoseVolumeRank

/- PMC5723521 · Target conformity, normal tissue sparing and ranking (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC5723521/ -/
noncomputable def penalty (v cap loss : ℝ) := if cap < v then Real.exp (-loss) else 1
theorem nonvacuous : penalty (3/50) (1/10) 2 = 1 ∧ penalty (6/50) (1/10) 2 < 1 := by
  norm_num [penalty,Real.exp_lt_one_iff]

end BioProblems.Statements.DoseVolumeRank
