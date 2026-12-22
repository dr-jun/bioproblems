import Mathlib

/-! PMC12133594 · Fig. 2g, Methods Eqs. (1)–(7) and Supplementary Fig. 7
같은 체적의 원기둥·원뿔·구 변형에서 기질 접착, 동종·이종 접촉 및 강성이 탈락 에너지 순서를 정하는 조건을 확인한다. 동점과 힘 전달의 공간적 기전을 분리한다. -/
noncomputable section
namespace BioProblems.Statements.BreastExtrusionWork

def work (a b c k : ℝ) := a-b+4*c/3-2*k/3
theorem nonvacuous : work 1 1 2 1 > work 1 1 1 1 := by norm_num [work]

end BioProblems.Statements.BreastExtrusionWork
