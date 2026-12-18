import BioProblems.Statements.DiskRobinCycle

open BioProblems.Statements.DiskRobinCycle

/- seqn1–seqn6, dich, thm:pos, thm:vanish, thm:periodic, thm:persist
   https://arxiv.org/src/2606.11501 -/
namespace BioProblems.Proofs.DiskRobinCycle
noncomputable section

theorem solution_coefficient : StrictAnti coeff := by
  intro m n h
  unfold coeff
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem solution_pair {m n : ℕ} (h : m < n) {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    0 < (coeff m-coeff n)*(x^m*y^n-x^n*y^m) := by
  apply mul_pos (sub_pos.mpr (solution_coefficient h))
  have hp : 0 < y := hx.trans hy
  have hk : 1 < y/x := (one_lt_div hx).mpr hy
  have hg := pow_lt_pow_right₀ hk h
  rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hg
  apply sub_pos.mpr
  linarith

theorem solution_robin {a r s h k : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : r < s) (hk : 0 < k) (hh : k ≤ h) : robin a s k < robin a r h := by
  have hp := hk.trans_le hh
  have hq := hr.trans hs
  unfold robin
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a),show 0 < a*k*h*(s-r) from by
    exact mul_pos (by positivity) (sub_pos.mpr hs)]

theorem solution_period_obstruction {p q i : ℝ} (h : i < p/2) (he : i = q/2) : q < p := by linarith

end
end BioProblems.Proofs.DiskRobinCycle
