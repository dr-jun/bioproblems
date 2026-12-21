import Mathlib

namespace BioProblems.Statements.RadialTopologyAmbiguity

/- Vietoris–Rips and radial filtrations, zigzag persistence and persistence vineyards, classification experiments
   https://arxiv.org/src/2308.05294 -/

noncomputable def norm2 (x y : ℝ) := x^2+y^2
noncomputable def sqD (x y u v : ℝ) := norm2 (x-u) (y-v)
theorem nonvacuous : norm2 3 4 = 25 ∧ norm2 4 3 = 25 := by norm_num [norm2]

end BioProblems.Statements.RadialTopologyAmbiguity
