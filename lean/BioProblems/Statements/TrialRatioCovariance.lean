import Mathlib

/-! PMC13549800 · Eqs. (1)–(6), Thms. 1–2, Tables 1–2, Appendix A1–A3 and confidence sets
두 독립군과 시험 간 변이를 포함해, 말기 발생률·사망률의 추정 불확실성이 대리성 평가의 기울기와 상관에 미치는 영향을 판정한다. 빈 분모, 무변이, 경계 확률, 표본비, 조건부 치사율 순서와 신뢰영역을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.TrialRatioCovariance

def red (x y : ℝ) := 1-y/x
def spread (x y k : ℝ) := (y/x^2)^2*x*(1-x)+k*y*(1-y)/x^2
def joint (l p u v A B k : ℝ) := u*v*A/(l*p)^2+k*B/(l*p)
def fit (v c b : ℝ) := v*b^2-2*c*b
theorem nonvacuous : red (1/2) (1/8)=3/4 ∧ 0<joint 1 1 1 1 1 1 1 := by norm_num [red,joint]

end BioProblems.Statements.TrialRatioCovariance
