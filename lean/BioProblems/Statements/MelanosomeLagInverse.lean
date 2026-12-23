import Mathlib

namespace BioProblems.Statements.MelanosomeLagInverse

/- PMC3425493 · Melanosomal Dynamics and Mean Square Displacement Analysis, e002–e004, Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3425493/ -/
def model (D v t : ℝ) := 4*D*t+(v*t)^2

def stepSq (x y X Y : ℝ) := (X-x)^2+(Y-y)^2

theorem nonvacuous : ∃ D v t u : ℝ, 0 < D ∧ 0 < v ∧ 0 < t ∧ t < u ∧
    model D v t = 5 ∧ model D v u = 12 := by
  exact ⟨1,1,1,2, by norm_num [model]⟩

end BioProblems.Statements.MelanosomeLagInverse
