import Mathlib

/-! PMC7179958 · Study Highlights, Tables 1 and 3, Eqs. (2)–(4)
기질 단독·동시 측정의 모형별 식별성, 적합도와 수송체 기여율, 정적 예측 경계 및 생리 기반 모형 예측의 차이를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.TransporterIdentifiability

def risk (f c g d q k : ℝ) := 1+f*(c+g*d/q)/k
def fraction (u v : ℝ) := u/(u+v)
theorem nonvacuous : risk 1 1 1 1 1 20 = 11/10 := by norm_num [risk]

end BioProblems.Statements.TransporterIdentifiability
