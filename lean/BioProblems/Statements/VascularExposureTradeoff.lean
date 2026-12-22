import Mathlib

/-! PMC12439283 · Eqs. (1)–(3), Tables 2–3, exposure matching and efficacy
소아와 성인의 최고농도 및 30분 노출량, 기준 범위 내 비율, 효과와 안전성을 모두 고려한다. 표의 세 후보 최적성과 실제 임상 최적성은 별도로 판정한다. -/
noncomputable section
namespace BioProblems.Statements.VascularExposureTradeoff

def loss (a b c x y z : ℝ) := a*x+b*y+c*z
theorem nonvacuous : loss 162 1300 2500 1 0 0 < loss 263 1220 830 1 0 0 := by
  norm_num [loss]

end BioProblems.Statements.VascularExposureTradeoff
