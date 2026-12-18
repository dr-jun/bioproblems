import BioProblems.Statements.NonlocalDoseInfimum

open BioProblems.Statements.NonlocalDoseInfimum

/- system0, Jcost, OC_problem, assumptions A1–A9 and thm:optimal_control
   https://arxiv.org/src/2503.09208 -/
namespace BioProblems.Proofs.NonlocalDoseInfimum
noncomputable section

theorem solution_scale (u : ℝ) (h : 0 ≤ u) (b : u ≤ 1) :
    0 ≤ u/2 ∧ u/2 ≤ 1 ∧ gate (u/2)=gate u := by
  refine ⟨by linarith, by linarith, ?_⟩
  unfold gate
  split_ifs <;> first | rfl | linarith
theorem solution_improvement (C E b : ℝ) (he : 0 < E) (hb : 0 < b) :
    C+b*(E/4) < C+b*E := by linarith [mul_pos he hb]
theorem solution_no_attainment (a b j : ℝ) (ha : a < b) (h : j = b ∨ a < j) :
    a < j := by rcases h with rfl|h <;> assumption
theorem solution_repair (a b x y : ℝ) (h : 0 < b) (e : 0 ≤ (2*b*x-a)*(y-x)) :
    b*x^2-a*x ≤ b*y^2-a*y := by
  nlinarith [mul_nonneg h.le (sq_nonneg (y-x))]

end
end BioProblems.Proofs.NonlocalDoseInfimum
