import BioProblems.Statements.StemCellArrestTransfer
open BioProblems.Statements.StemCellArrestTransfer

namespace BioProblems.Proofs.StemCellArrestTransfer

/- Methods, physiologically based kinetic model and sensitivity analysis, Eqs. (1)–(6), Fig. 2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4770280.1/PMC4770280.1.xml -/

theorem solution_normal (q a r d z : ℝ) :
    (z+q+a)*(z+r+d)-a*r = (z+q)*(z+r+d+a)+a*(d-q) := by ring

theorem solution_invariant (q a r d A R D z : ℝ)
    (hh : r+d+a=R+D+A) (hc : a*(d-q)=A*(D-q)) :
    totalKernel q a r d z = totalKernel q A R D z := by
  unfold totalKernel
  rw [solution_normal, solution_normal q A]
  have h : z+r+d+a=z+R+D+A := by linarith
  rw [h,hc]

theorem solution_obstruction :
    (∀ z : ℝ, totalKernel 1 1 4 3 z = totalKernel 1 2 4 2 z) ∧
    trapKernel 1 1 4 3 1 ≠ trapKernel 1 2 4 2 1 := by
  constructor
  · intro z
    apply solution_invariant <;> norm_num
  · norm_num [trapKernel]

theorem solution_balance (I q a r d X Y : ℝ) :
    (I-(q+a)*X+r*Y)+(a*X-(r+d)*Y)=I-q*X-d*Y := by ring

end BioProblems.Proofs.StemCellArrestTransfer
