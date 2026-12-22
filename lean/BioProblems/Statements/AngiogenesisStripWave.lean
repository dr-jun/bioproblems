import Mathlib

namespace BioProblems.Statements.AngiogenesisStripWave

/- arXiv 1609.00821, front conditions, planar wave definition, main system and KPP lemma · https://arxiv.org/abs/1609.00821 -/
noncomputable def fieldV (s r u v : ℝ) := (v-s)*(v-r)-s*r*u
theorem nonvacuous : fieldV 1 2 (1/2) 0 = 1 ∧ fieldV 1 2 (1/2) 1 = -1 := by
  norm_num [fieldV]

end BioProblems.Statements.AngiogenesisStripWave
