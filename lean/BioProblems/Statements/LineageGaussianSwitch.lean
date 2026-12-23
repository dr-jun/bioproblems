import Mathlib

namespace BioProblems.Statements.LineageGaussianSwitch

/- PMC13186565 · Figure 1A–C, Equations 1–3, Appendix 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13186565/ -/
open Filter MeasureTheory
open scoped Topology

noncomputable def kernel (x : ℝ) := Real.exp (-(1:ℝ)*x^2)
noncomputable def response (u : ℝ) :=
  1/2 + (∫ x in (0:ℝ)..u, kernel x) / Real.sqrt Real.pi
noncomputable def stalk (a b r s t : ℝ) :=
  response ((a-b*t-r)/(s*Real.sqrt 2))

theorem nonvacuous : ∃ a b r s t : ℝ, 0 < b ∧ 0 < s ∧ stalk a b r s t = 1/2 :=
  ⟨2,1,1,1,1, by norm_num [stalk,response]⟩

end BioProblems.Statements.LineageGaussianSwitch
