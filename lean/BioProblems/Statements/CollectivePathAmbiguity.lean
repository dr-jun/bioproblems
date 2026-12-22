import Mathlib

/-! PMC9604284 · §2.3.2, Figs. 5–6 and Eqs. (1)–(3)
기록된 좌표에서 중심과 직진성을 구하고 정지, 길이 척도, 진행 방향, 선도·추종 세포의 상호작용을 분리할 수 있는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.CollectivePathAmbiguity

def straight (d l : ℝ) := d/l
def center (x y : ℝ) := (x+y)/2
theorem nonvacuous : straight 22 40 = 0.55 := by norm_num [straight]

end BioProblems.Statements.CollectivePathAmbiguity
