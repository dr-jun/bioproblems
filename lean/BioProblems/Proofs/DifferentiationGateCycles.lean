import BioProblems.Statements.DifferentiationGateCycles
open BioProblems.Statements.DifferentiationGateCycles

namespace BioProblems.Proofs.DifferentiationGateCycles

/- PMC10776358, Eqs. 1–6, Figs. 2–6, perturbation radius 0.4 and feedback arc sets · https://doi.org/10.1093/pnasnexus/pgad454 -/
theorem solution_no_double (x y : ℝ) (h : x^2+y^2 ≤ (2/5:ℝ)^2) :
    ¬ (margin x y ∧ margin y x) := by
  rintro ⟨hx,hy⟩
  unfold margin at *
  have h1 : 4/5 < x+y := by linarith
  nlinarith [sq_nonneg (x-y)]

theorem solution_committed (x y : ℝ) (h : x^2+y^2 ≤ (2/5:ℝ)^2) :
    margin (1+x) y ∧ ¬ margin y (1+x) := by
  unfold margin
  constructor
  · nlinarith [sq_nonneg (x+2/5),sq_nonneg (y-1/10)]
  · push Not
    nlinarith [sq_nonneg (y-2/5),sq_nonneg (x+1/10)]

theorem solution_cycle :
    (2:ℝ)^2*(2/5)^2/2 > (1/2)^2 ∧ 1 - Real.sqrt 2*(2/5) < 1/2 ∧
      1/2 < Real.sqrt 2*(2/5) := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h : (5/4:ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

end BioProblems.Proofs.DifferentiationGateCycles
