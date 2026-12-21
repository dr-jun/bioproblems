import Mathlib

namespace BioProblems.Statements.TransplantWeightScaling

/- PMC13093869 · Covariate and final model Eqs. 4–9, Model-Based Dosing Simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC13093869/ -/
noncomputable def traceRate (c q x y : ℝ) := (c+q)/x+q/y
theorem nonvacuous : traceRate 8 8 16 16=traceRate 1 1 1 1/2 := by norm_num [traceRate]

end BioProblems.Statements.TransplantWeightScaling
