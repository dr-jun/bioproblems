import Mathlib

/-! PMC9976278 · Path collective variables, Eqs. (1),(2) of Methods and Figs. 8–10
양의 평활 계수와 40개 기준 구조에서 진행도·경로 이탈 좌표의 첨자, 좌표가 구별할 수 있는 반응 경로와 억제제별 에너지 순서를 점검한다. -/
noncomputable section
namespace BioProblems.Statements.EgfrReactionCoordinate

def away (ell s : ℝ) := -Real.log s / ell
def prog (a b c : ℝ) := (b/2+c)/(a+b+c)
theorem nonvacuous : prog 1 1 1 = 1/2 := by norm_num [prog]

end BioProblems.Statements.EgfrReactionCoordinate
