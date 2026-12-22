import Mathlib

namespace BioProblems.Statements.NutrientElimination

/- arXiv:2612.19888 · Systems 1 and nondim_3D, stability threshold RI_z, virtual cohort · https://arxiv.org/src/2612.19888 -/
def tumor (x y a b : ℝ) := x*(a*(1-x)-b*y)
noncomputable def ri (a b m r : ℝ) := a*(1-m*r)/(b*r)
theorem nonvacuous : ri 1 (3/2) (1/2) (1/2) = 1 ∧ (1:ℝ)/3*2 < 1 := by
  norm_num [ri]

end BioProblems.Statements.NutrientElimination
