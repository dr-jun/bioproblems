import Mathlib

/- Equations (1)–(13), Theorems 1–4, Sections 3–4, including text after Theorem 3.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5700558.1/PMC5700558.1.xml -/
namespace BioProblems.Statements.CytokinePulses
noncomputable section

def expo (r τ μ m δ d : ℝ) := r*τ-δ*d/(m*μ)
theorem nonvacuous : expo 1 1 1 1 1 0 = 1 ∧ expo 1 1 1 1 1 1 = 0 := by
  norm_num [expo]

end
end BioProblems.Statements.CytokinePulses
