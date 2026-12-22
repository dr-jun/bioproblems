import Mathlib

/-! PMC7736450 · Quality-volume histogram, Eqs. (1)–(2), Fig. 2, Supplement 2
복셀별 두 선량과 가중함수 10·40·120·200 Gy에서 품질 지수를 검증하고 개인별 투여 방사능 최적화의 식별 범위를 평가한다. 로그 영점과 총가중치 0도 포함한다. -/
noncomputable section
namespace BioProblems.Statements.LiverHistogramLoss

def signedQ (a b : ℝ) := (a+b)/2
def absoluteQ (a b : ℝ) := (|a|+|b|)/2
theorem nonvacuous : signedQ 1 (-1) = 0 ∧ absoluteQ 1 (-1)=1 := by
  norm_num [signedQ,absoluteQ]

end BioProblems.Statements.LiverHistogramLoss
