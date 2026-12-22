import Mathlib

/-! PMC10349186 · PK/PD Eqs. (5)–(9), EMAX fixed to 1
양의 기저 점수와 반효과 노출, 음이 아닌 누적 노출에서 반응률과 역함수, 유전자형에 따른 노출의 차이 및 집단 추정의 한계를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.TacrolimusResponseCurve

def fraction (e k a : ℝ) := e*a/(k+a)
theorem nonvacuous : fraction 1 17 17 = 1/2 := by norm_num [fraction]

end BioProblems.Statements.TacrolimusResponseCurve
