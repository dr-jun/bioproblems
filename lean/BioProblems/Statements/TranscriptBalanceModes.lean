import Mathlib

namespace BioProblems.Statements.TranscriptBalanceModes

/- PMC9023291 · Eq. (1), Fig. 2 and Fig. 7A, MMI1 and essentiality test · https://pmc.ncbi.nlm.nih.gov/articles/PMC9023291/ -/
noncomputable def steadyResidual (k p q c g s z : ℝ) :=
  k*(s-p*z)*(1-q*z)-c*g*z

theorem nonvacuous : steadyResidual 2 1 1 3 1 1 (1/3) < 0 := by
  norm_num [steadyResidual]

end BioProblems.Statements.TranscriptBalanceModes
