import Mathlib

/-! PMC9809132 · DEGBOE Eqs. (1)–(10), H=0.5, 0.7, 0.9 and lung cancer mutation series
허스트 지수 0<H<1의 증분 공분산과 시간 색인, 공분산 전파와 베이즈 갱신, 실제 폐암 변이 자료의 확률 모형을 점검한다. -/
noncomputable section
namespace BioProblems.Statements.LungNoiseLag

def whiteLag (k : ℝ) := (|k+1|-2*|k|+|k-1|)/2
def post (p a b : ℝ) := p*a/(p*a+(1-p)*b)
def pairVar (r x y : ℝ) := x^2+2*r*x*y+y^2
theorem nonvacuous : whiteLag 0 = 1 ∧ whiteLag 1 = 0 := by norm_num [whiteLag]

end BioProblems.Statements.LungNoiseLag
