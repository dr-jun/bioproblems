import Mathlib
-- Earlier statement retained in BioProblems.Statements.TissuePolarityPhaseReduction

namespace BioProblems.Statements.PolarityDefectReturn

/- PMC5727141, Eqs. 26–28 and 43–53, Fig. 8, finite Voronoi phase dynamics · https://doi.org/10.1038/s41598-017-17611-8 -/
noncomputable def projected (d u v : ℝ) := (u+v)/(4*Real.pi*(1-d))
theorem nonvacuous : 0 < projected (1/2) 1 0 := by
  unfold projected
  positivity

end BioProblems.Statements.PolarityDefectReturn
