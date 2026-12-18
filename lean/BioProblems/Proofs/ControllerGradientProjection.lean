import BioProblems.Statements.ControllerGradientProjection

open BioProblems.Statements.ControllerGradientProjection

/- Eqs. (11)–(15), (19)–(22) and Theorem 1
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13719735.1/PMC13719735.1.xml -/
namespace BioProblems.Proofs.ControllerGradientProjection
noncomputable section

theorem solution_stationary (v : ℝ) :
    directionalMoment v 1 - directionalMoment v 0=0 := by unfold directionalMoment; ring
theorem solution_derivative (v t : ℝ) :
    HasDerivAt (directionalMoment v) (v*(1-2*t)) t := by
  unfold directionalMoment
  convert ((hasDerivAt_id' t).sub ((hasDerivAt_id' t).pow 2)).const_mul v using 1 <;> first | rfl | norm_num
theorem solution_failure : (1:ℝ)-2*(1/4) ≠ 0 := by norm_num
theorem solution_repair (x y : ℝ) (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

end
end BioProblems.Proofs.ControllerGradientProjection
