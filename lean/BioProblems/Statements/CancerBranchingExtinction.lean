import Mathlib

namespace BioProblems.Statements.CancerBranchingExtinction

/- PMC2766072 · Stochastic process, Eqs. 1–19 and Figs. 6–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2766072/ -/
noncomputable def first (b d u e z : ℝ) :=
  d + b*((1-u)*z^2 + u*e*z) - (b+d)*z
theorem nonvacuous : ∃ z : ℝ, 0 < z ∧ z < 1 ∧ first 2 3 (1/2) 0 z = 0 := by
  refine ⟨(5-Real.sqrt 13)/2,?_,?_,?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13), Real.sqrt_nonneg 13]
  · unfold first
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

end BioProblems.Statements.CancerBranchingExtinction
