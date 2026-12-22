import BioProblems.Statements.RodField
open BioProblems.Statements.RodField

namespace BioProblems.Proofs.RodField

/- PMC3039627 · Electric field model and Appendix, Eq 1–2 and component derivations · https://pmc-oa-opendata.s3.amazonaws.com/PMC3039627.1/PMC3039627.1.xml -/
theorem solution_components (x y c : ℝ) :
    (x-c)*radiusSq (x+c) y-(x+c)*radiusSq (x-c) y=2*c*(x^2-y^2-c^2) ∧
    y*radiusSq (x+c) y-y*radiusSq (x-c) y=4*c*x*y := by
  unfold radiusSq
  constructor <;> ring

theorem solution_norm (x y c : ℝ) :
    (2*c*(x^2-y^2-c^2))^2+(4*c*x*y)^2=4*c^2*(radiusSq (x+c) y*radiusSq (x-c) y) := by
  unfold radiusSq
  ring

theorem solution_saddle (c u : ℝ) (hu : 0 < u) (hc : u < c) :
    radiusSq (u+c) 0*radiusSq (u-c) 0 < c^4 ∧ c^4 < radiusSq c u*radiusSq (-c) u := by
  have hp := sq_pos_of_pos hu
  have ht := mul_pos hp (show 0 < 2*c^2-u^2 by nlinarith)
  have hk := mul_pos hp (show 0 < 2*c^2+u^2 by nlinarith)
  unfold radiusSq
  constructor <;> linarith

theorem solution_sign_error (c : ℝ) (hc : 0 < c) :
    -c+c=0 ∧ -c-c ≠ 0 := by constructor <;> linarith

theorem solution_antipodal :
    (-1:ℝ)/Real.sqrt ((-1)^2+0^2) ≠ Real.cos (Real.arctan (0/(-1))) := by norm_num

theorem solution_direction (x y r : ℝ) (hr : 0 < r) (h : r^2=radiusSq x y) :
    radiusSq (x/r) (y/r)=1 := by
  unfold radiusSq at *
  field_simp
  linarith

end BioProblems.Proofs.RodField
