import BioProblems.Statements.TripletCaliperGeometry
open BioProblems.Statements.TripletCaliperGeometry

namespace BioProblems.Proofs.TripletCaliperGeometry

/- PMC3859481 · Eqs. (4)–(8), balance, simulation and empirical comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC3859481/ -/
theorem solution_diameter (a b c : ℝ) (h : a ≤ b+c) (hb : b ≤ a) (hc : c ≤ a) :
    2*a/3 ≤ meanDist a b c ∧ meanDist a b c ≤ a := by
  unfold meanDist; constructor <;> linarith
theorem solution_spread (x y z : ℝ) :
    let u := (x+y+z)/3
    (x-y)^2+(x-z)^2+(y-z)^2 = 3*((x-u)^2+(y-u)^2+(z-u)^2) := by
  dsimp; ring
theorem solution_larger (n m v b : ℝ) (hn : 0 < n) (hm : 0 < m) :
    risk n m v b < v/n ↔ n*m*b^2 < v*(n+m) := by
  have h : risk n m v b - v/n =
      m*(n*m*b^2-v*(n+m))/(n*(n+m)^2) := by
    unfold risk; field_simp; ring
  rw [← sub_neg,h,div_lt_iff₀ (by positivity),zero_mul,← mul_zero m,mul_lt_mul_iff_right₀ hm,sub_neg]
theorem solution_reversal : risk 1 1 1 0 < 1 ∧ 1 < risk 1 1 1 2 := by norm_num [risk]

end BioProblems.Proofs.TripletCaliperGeometry
