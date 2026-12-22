import Mathlib

/-! PMC13862823 · Eqs. (1)–(11), Surface adsorption isotherms and endocytosis
두 영역 면적 보존과 제한된 입자수에서 흡착 평형, 피복·이탈과 두 단계 막 장력 회복을 다룬다. 일정 면적 단계와 변동 단계를 구분한다. -/
noncomputable section
namespace BioProblems.Statements.MembraneReservoirBalance

def gap (b a n h x : ℝ) := b*x-a*(1-x)*(n-h*x)
theorem nonvacuous : gap 1 2 1 1 (1/2) = 0 ∧ (0:ℝ)<1-(1:ℝ)/2 := by norm_num [gap]

end BioProblems.Statements.MembraneReservoirBalance
