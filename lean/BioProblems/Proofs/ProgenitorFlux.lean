import BioProblems.Statements.ProgenitorFlux
open BioProblems.Statements.ProgenitorFlux

namespace BioProblems.Proofs.ProgenitorFlux

/- PMC11556463 · Eqs 1–9 and Fig 2, migration and contact inhibition · https://pmc-oa-opendata.s3.amazonaws.com/PMC11556463.1/PMC11556463.1.xml -/
theorem solution_conservation (x y h k : ℝ) :
    pair x y h k = 0 ↔ h = k ∨ x = y := by
  rw [show pair x y h k = (h-k)*(y-x) by unfold pair; ring]
  simp [sub_eq_zero,eq_comm]
theorem solution_two_sites :
    2*(-7:ℝ)*(7/9) + 4*2*(7/9) + 6*(8/9) = 2/3 := by norm_num
theorem solution_edge (x y h k : ℝ) :
    pair x y ((h+k)/2) ((k+h)/2) = 0 ∧
    x*((h+k)/2*(y-x)) + y*((k+h)/2*(x-y)) = -(h+k)/2*(x-y)^2 := by
  unfold pair; constructor <;> ring
theorem solution_fate_balance (a b c d e f g h : ℝ) :
    (d-(g+h)*a)+(e+g*a)+(f+h*a)+b+c = d+e+f+b+c := by ring

end BioProblems.Proofs.ProgenitorFlux
