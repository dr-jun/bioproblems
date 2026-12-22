import Mathlib

namespace BioProblems.Statements.MyoferlinTrackGeometry

/- PMC3935829 · Methods (1)–(7) and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3935829/ -/
noncomputable def path {E : Type*} [MetricSpace E] (x y z : E) : ℝ := dist x y+dist y z
theorem nonvacuous : path (0:ℝ) 2 1 = 3 ∧ dist (0:ℝ) 1 = 1 := by
  norm_num [path,Real.dist_eq]

end BioProblems.Statements.MyoferlinTrackGeometry
