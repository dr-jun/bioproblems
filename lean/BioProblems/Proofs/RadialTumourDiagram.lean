import BioProblems.Statements.RadialTumourDiagram
open BioProblems.Statements.RadialTumourDiagram

namespace BioProblems.Proofs.RadialTumourDiagram

/- arXiv 2303.15828, (P), §2 stationary problem ps and theorem th1 (2)(iii)
   https://arxiv.org/src/2303.15828 -/

theorem solution_matching (e l x μ U : ℝ) :
    U = μ + l*(1-x^2)/6 + l*(e-1)*x^2*(1-x)/3 ↔
    6*(U-μ) = l * dropSix e x := by
  unfold dropSix
  constructor
  · intro h
    linear_combination 6 * h
  · intro h
    linear_combination h / 6

theorem solution_critical_curve (e x : ℝ) :
    HasDerivAt (dropSix e) (2*x*((2*e-3)-3*(e-1)*x)) x := by
  unfold dropSix
  have hp := ((hasDerivAt_const x (1 : ℝ)).add
    (((hasDerivAt_id' x).pow 2).const_mul (2*e-3))).sub
    (((hasDerivAt_id' x).pow 3).const_mul (2*(e-1)))
  convert! hp using 1
  ring

theorem solution_counterexample :
    (12 : ℝ) > 6*(2-1) ∧ (2 : ℝ) > 3/2 ∧
    ¬ ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 6*(2-1) = 12*dropSix 2 x ∧
      0 ≤ centralValue 1 12 2 x := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨x, _, _, hm, hc⟩
  unfold dropSix at hm
  unfold centralValue at hc
  have h : 0 < 2*x-1 := by
    by_contra! hp
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hp]
  nlinarith

theorem solution_stationary (e l η x : ℝ) :
    l*e*x^3/3 + l*(1-x^3)/3 - η/3 = 0 ↔ η = l*(1+(e-1)*x^3) := by
  constructor
  · intro h
    linear_combination -3 * h
  · intro h
    linear_combination -h / 3

end BioProblems.Proofs.RadialTumourDiagram
