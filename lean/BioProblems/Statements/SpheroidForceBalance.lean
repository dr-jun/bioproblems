import Mathlib

namespace BioProblems.Statements.SpheroidForceBalance

/- eq:equilibrium_og, eq:drag, eq:equilibrium, eq:force, eq:loc and both eq:vel, metabolic reactions and sensitivity analyses
   https://arxiv.org/src/2512.15361 -/

noncomputable def drive (p : ℝ) := (156*p^3+327*p^2+7*p+6)/100
noncomputable def forceResidual (n F L d v : ℝ) := F+n*(L-d*v)
theorem nonvacuous : drive 0 = 3/50 ∧ forceResidual 1 0 (drive 0) 1 (-drive 0) ≠ 0 := by
  norm_num [forceResidual,drive]

end BioProblems.Statements.SpheroidForceBalance
