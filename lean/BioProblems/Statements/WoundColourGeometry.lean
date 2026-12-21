import Mathlib
-- Earlier statement retained in BioProblems.Statements.EpidermalWoundStemClones

namespace BioProblems.Statements.WoundColourGeometry

/- PMC5339881, Supplementary Note 1 Eqs. 1–3, 13–24 and Supplementary Fig. 2 · https://doi.org/10.1038/ncomms14684 -/
noncomputable def merger (z : ℝ) := 1 - Real.exp (-z)
theorem nonvacuous : 0 < merger 1 ∧ merger 1 < 1 := by
  unfold merger
  constructor <;> linarith [Real.exp_pos (-1),Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0)]

end BioProblems.Statements.WoundColourGeometry
