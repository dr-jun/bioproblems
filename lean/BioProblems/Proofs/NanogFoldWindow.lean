import BioProblems.Statements.NanogFoldWindow
open BioProblems.Statements.NanogFoldWindow

namespace BioProblems.Proofs.NanogFoldWindow

/- PMC6389130, five-node model, first three stochastic equations, Fig. 2 and Fig. S2 · https://doi.org/10.1186/s12918-018-0552-3 -/
theorem solution_equilibria (d b a k x : ℝ) (hk : 0 < k) :
    b+a*x^2/(k+x^2)-d*x=0 ↔ poly d b a k x=0 := by
  unfold poly
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_nonpositive (d b a k x : ℝ) (hd : 0 < d) (hb : 0 < b)
    (ha : 0 ≤ a) (hk : 0 < k) (hx : x ≤ 0) : poly d b a k x < 0 := by
  unfold poly
  have h₁ : x^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg x)]
  linarith [mul_nonpos_of_nonneg_of_nonpos hd.le h₁,
    mul_nonneg (show 0 ≤ b+a by linarith) (sq_nonneg x),
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hd hk).le hx,mul_pos hb hk]

theorem solution_fold (d b a k x : ℝ) (h : poly d b a k x = 0) :
    x*(3*d*x^2-2*(b+a)*x+d*k) = d*x^3-d*k*x+2*b*k := by
  unfold poly at h
  linear_combination 2*h

theorem solution_three (x : ℝ) :
    poly 1 (6/11) (60/11) 11 x = (x-1)*(x-2)*(x-3) := by unfold poly; ring

end BioProblems.Proofs.NanogFoldWindow
