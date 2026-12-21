import Mathlib

namespace BioProblems.Statements.RadialTumourDiagram

/- arXiv 2303.15828, (P), §2 stationary problem ps and theorem th1 (2)(iii)
   https://arxiv.org/src/2303.15828 -/

/-- Shell matching and centre for interface radius x in a unit ball. -/
noncomputable def dropSix (e x : ℝ) := 1 + (2*e-3)*x^2 - 2*(e-1)*x^3
noncomputable def centralValue (μ l e x : ℝ) := μ - l*e*x^2/6

theorem nonvacuous : dropSix 2 (1/2) = 1 ∧ centralValue 2 6 2 (1/2) > 0 := by
  norm_num [dropSix, centralValue]

end BioProblems.Statements.RadialTumourDiagram
