import Mathlib

/-! PMC4072696 · Materials and Methods (1)–(2), Fig. 1 and ranking of FFLs
세 노드의 발현 차이와 공동 귀무가설의 Fisher 점수, 독립·종속 및 0·1 경계와 일곱 분류의 기능 해석을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ProstateLoopDependence

def score (x y z : ℝ) := -2*Real.log (x*y*z)
def tail (x : ℝ) := Real.exp (-x)*(1+x+x^2/2)
theorem nonvacuous : score 1 1 1=0 ∧ tail 0=1 := by norm_num [score,tail]

end BioProblems.Statements.ProstateLoopDependence
