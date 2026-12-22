import BioProblems.Statements.NeonatalExposureScale
open BioProblems.Statements.NeonatalExposureScale

namespace BioProblems.Proofs.NeonatalExposureScale

/- PMC13120744 · Eqs. (9)–(16), Exposure–safety analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC13120744/ -/
theorem solution_scaling (F D x y w d : ℝ) :
    areaPK F D ((1/80)*(w*x)^3*(d*y)^97) =
    areaPK F D ((1/80)*w^3*d^97)/(x^3*y^97) := by
  unfold areaPK
  simp only [mul_pow]
  ring

theorem solution_balance (a k V z c : ℝ) (hv : 0 < V) :
    -a*z + V*(a*z/V-k*c) = -(V*k)*c := by field_simp; ring

theorem solution_equal (a t E D V : ℝ) :
    a*D*E/V-a*(a*D*t*E/V)=a*D*(E-a*t*E)/V := by ring

theorem solution_odds (x y : ℝ) (h : x < y) :
    -0.918-0.000160*y < -0.918-0.000160*x ∧
    -1.11+0.00000260*x < -1.11+0.00000260*y ∧
    -5.09+0.000395*x < -5.09+0.000395*y := by constructor <;> [linarith; constructor <;> linarith]

end BioProblems.Proofs.NeonatalExposureScale
