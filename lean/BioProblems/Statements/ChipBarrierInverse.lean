import Mathlib

namespace BioProblems.Statements.ChipBarrierInverse

/- PMC8169959 · Fig. 1D and Methods, apparent permeability · https://pmc.ncbi.nlm.nih.gov/articles/PMC8169959/ -/
noncomputable def apparent (q i j a : ℝ) := j*q/(i*a)
noncomputable def barrierSeries (x y : ℝ) := 1/(1/x+1/y)

theorem nonvacuous : apparent 1 2 1 1 = 1/2 := by norm_num [apparent]

end BioProblems.Statements.ChipBarrierInverse
