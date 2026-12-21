import BioProblems.Statements.AifScalingResponse
open BioProblems.Statements.AifScalingResponse

namespace BioProblems.Proofs.AifScalingResponse

/- PMC4958517, Equations 1–7, Appendix 1a and 2a · https://doi.org/10.1016/j.jmr.2016.05.018 -/
theorem solution_scale (x v k z b : ℝ) (hb : b ≠ 0) (h : poly x k v z = 0) :
    b * poly (b*x) k (v/b) z = (1-b)*v*z^2 := by
  unfold poly at *
  field_simp
  linear_combination b * h
theorem solution_tp (v K x b : ℝ) (hv : 0<v) (hb : 0<b) :
    K/b/(v/b) = K/v ∧ v/b*(b*x)=v*x := by
  constructor <;> field_simp

end BioProblems.Proofs.AifScalingResponse
