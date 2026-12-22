import Mathlib

/-! PMC12326358 · Eqs. (1)–(3), Tables 1–3, cannulated and intact animals
투여량을 보정한 양의 기준 노출에서 절대 림프 흡수와 상대 비율의 변화 방향, 네 물질과 두 제형의 표 및 분자 구조의 영향을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.LymphFormulationShare

def share (l p : ℝ) := l/(l+p)
theorem nonvacuous : share 1 1=1/2 := by norm_num [share]

end BioProblems.Statements.LymphFormulationShare
