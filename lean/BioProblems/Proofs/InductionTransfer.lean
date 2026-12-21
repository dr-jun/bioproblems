import BioProblems.Statements.InductionTransfer
open BioProblems.Statements.InductionTransfer

namespace BioProblems.Proofs.InductionTransfer

/- PMC7669719, Methods Eqs 1–14 and authors' Dynamic_resistancelib · https://doi.org/10.1158/0008-5472.CAN-19-3883 -/
theorem solution_conserve (A B k R P : ℝ) :
    (transfer A B k R P).1+(transfer A B k R P).2=A*R+B*P := by
  dsimp [transfer]
  ring
theorem solution_ratio_issue (A k P : ℝ) (hk : 0<k) (hp : 0<P) :
    (0:ℝ)*(A+k*P/0) ≠ (transfer A 1 k 0 P).1 := by
  simp [transfer,hk.ne',hp.ne']
theorem solution_singular (x : ℝ) (h : 0<x) :
    1 < x*Real.exp (1/x) := by
  have t := mul_lt_mul_of_pos_left (show 1/x < Real.exp (1/x) by linarith [Real.add_one_le_exp (1/x)]) h
  rwa [mul_one_div_cancel h.ne'] at t
theorem solution_finite (R P k u : ℝ) (hP : 0<P) (hk : 0<k) (hu : 0<u) :
    R < R+k*P*u := by linarith [mul_pos (mul_pos hk hP) hu]

end BioProblems.Proofs.InductionTransfer
