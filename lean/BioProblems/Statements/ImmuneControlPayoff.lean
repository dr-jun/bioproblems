import Mathlib

namespace BioProblems.Statements.ImmuneControlPayoff

/- arXiv 1806.04752, eq.ACI.KP through eq.ACI.optimality, lines 154–219
   https://arxiv.org/src/1806.04752 -/

noncomputable def gain (B L u : ℝ) := L*u - B*u^2/2

noncomputable def policy (B L : ℝ) := max 0 (min 1 (L/B))

theorem nonvacuous : policy 2 1 = 1/2 ∧ policy 2 3 = 1 ∧ policy 2 (-1) = 0 := by
  norm_num [policy]

end BioProblems.Statements.ImmuneControlPayoff
