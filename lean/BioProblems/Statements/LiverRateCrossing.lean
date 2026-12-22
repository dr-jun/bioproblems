import Mathlib

/-! PMC9339072 · Eqs. (1)–(14), Table 1, Fig. 5
25명 영상에서 추정하는 생존율, 재증식 시점과 선량률, 유한·무한 시간 선량과 종양 제어 확률의 관계를 조사한다. 초기 선량률이 임계 이하인 경우와 복구율이 붕괴율과 같은 경우도 포함한다. -/
noncomputable section
namespace BioProblems.Statements.LiverRateCrossing

def rate (r l t : ℝ) := r*Real.exp (-l*t)
def hit (r c l : ℝ) := Real.log (r/c)/l
theorem nonvacuous : rate 4 (Real.log 2) 0 = 4 ∧ 0 < Real.log 2 := by
  simp [rate, Real.log_pos (show (1 : ℝ)<2 by norm_num)]

end BioProblems.Statements.LiverRateCrossing
