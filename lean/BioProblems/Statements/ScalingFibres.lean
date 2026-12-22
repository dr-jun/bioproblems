import Mathlib

namespace BioProblems.Statements.ScalingFibres

/- 2407.02771 · Model, Assumption 1, Solvability, theorem nothinglostthm and Revisiting the Pharmacokinetics model -/
noncomputable def response (a b c u₀ : ℝ) (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  (c+b*u₀)*Real.exp (-(a*b)*U t)
noncomputable def input (t : ℝ) : ℝ := 1-Real.exp (-t)
noncomputable def primitive (t : ℝ) : ℝ := t-1+Real.exp (-t)
theorem nonvacuous : input 0 = 0 ∧ 0 < input 1 ∧ response 2 3 1 0 primitive 0 = 1 := by
  have H : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simp [input, response, primitive, H]

end BioProblems.Statements.ScalingFibres
