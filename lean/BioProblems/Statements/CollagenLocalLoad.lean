import Mathlib

/-! PMC4227658 · Fiber network model, Eq. (1), imposed displacement and strain fields
섬유와 가교의 양의 강성, 국소 변위에서 최소 에너지와 유효 강성, 개별 구조의 식별 및 전체 망의 국소 응답을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.CollagenLocalLoad

def stored (a b d x : ℝ) := (a*x^2+b*(d-x)^2)/2
def share (a b d : ℝ) := b*d/(a+b)
def stiffness (a b : ℝ) := a*b/(a+b)
theorem nonvacuous : share 2 2 1 = 1/2 ∧ stiffness 2 2 = 1 := by norm_num [share,stiffness]

end BioProblems.Statements.CollagenLocalLoad
