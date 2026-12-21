import BioProblems.Statements.TumorErgodicThreshold
open BioProblems.Statements.TumorErgodicThreshold

namespace BioProblems.Proofs.TumorErgodicThreshold

/- nonmodel, Smodel, stationary, extinction and bistability remark
   https://arxiv.org/src/2509.11048 -/

theorem solution_peak : IsGreatest (Set.range driftBound) (linearCoeff^2/400) := by
  constructor
  · exact ⟨linearCoeff/2,by unfold driftBound; ring⟩
  · rintro z ⟨y,rfl⟩
    unfold driftBound
    nlinarith [sq_nonneg (2*y-linearCoeff)]

theorem solution_incompatible :
    ratioBase/(linearCoeff^2/400) = 829785600/15358561 ∧
    1 < ratioBase/(linearCoeff^2/400) ∧ 4*(1/100:ℝ)/(1+1/2)<1 := by
  norm_num [linearCoeff,ratioBase]

theorem solution_corrected_drift (x y z w : ℝ) (hx : 0 < x+y+z+w) :
    (x+y+z+w)^2/4 ≤ x^2+y^2+z^2+w^2 ∧
    (x+y+z+w)/100-(x+y+z+w) < 0 := by
  constructor
  · nlinarith [sq_nonneg (x-y),sq_nonneg (z-w),sq_nonneg (x+y-z-w)]
  · linarith

end BioProblems.Proofs.TumorErgodicThreshold
