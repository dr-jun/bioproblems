import Mathlib

namespace BioProblems.Statements.SheetVelocityMemory

/- PMC9523412 · Computational model, speed update and Fig. 5A,D · https://pmc.ncbi.nlm.nih.gov/articles/PMC9523412/ -/
noncomputable def updateV (p v u : ℝ) := p*v+(1-p)*u
def aligned (x y : ℝ) : Prop := 0 < x ∧ y^2 ≤ 3*x^2
theorem nonvacuous : aligned 1 1 ∧ ¬aligned 0 0 ∧ updateV (4/5) 1 (-1) = 3/5 := by
  norm_num [aligned,updateV]

end BioProblems.Statements.SheetVelocityMemory
