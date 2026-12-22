import BioProblems.Statements.FateEpigeneticCorners

noncomputable section
namespace BioProblems.Proofs.FateEpigeneticCorners
open BioProblems.Statements.FateEpigeneticCorners

theorem solution_finite (x : ℝ) : -1 < saturated x ∧ saturated x < 1 := by
  unfold saturated
  have h := Real.exp_pos (2*x)
  have g : 0 < Real.exp (2*x)+1 := by linarith
  rw [lt_div_iff₀ g,div_lt_iff₀ g]
  constructor <;> linarith

theorem solution_switch (a s h : ℝ) (hs : s^2=1) :
    0 < margin a s h ↔ -s*h < a := by
  have e : margin a s h = s*h+a := by unfold margin; linear_combination a*hs
  rw [e]
  constructor <;> intro g <;> linarith

theorem solution_index_counterexample :
    margin 1 1 (0+1) > 0 ∧ ¬ margin 1 1 (0-1) > 0 ∧
      (∀ a : ℝ, 0 < margin a 1 (-1) ↔ 1 < a) := by
  norm_num [margin]

theorem solution_threshold (v a x y : ℝ) (hv : 0 < v) :
    v*(a*x-y)=0 ↔ y=a*x := by
  rw [mul_eq_zero,or_iff_right hv.ne',sub_eq_zero,eq_comm]

theorem solution_mode (q j a v z : ℝ) :
    (z+1-q*j)*(z+v)-q*a*v = z^2+(1+v-q*j)*z+v*(1-q*(j+a)) := by ring

end BioProblems.Proofs.FateEpigeneticCorners
