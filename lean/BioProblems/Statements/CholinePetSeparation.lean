import Mathlib

/-! PMC5360745 · Two-tissue tracer flux, Tables 1 and 2, Figs. 4–5
공개된 반올림 자료에서 추적자 유입률과 Patlak 기울기의 상관, 환자 내 비교, 병리 등급별 분리 및 검출 민감도를 구분한다. -/
noncomputable section
namespace BioProblems.Statements.CholinePetSeparation

def flux (a b c : ℝ) := a*c/(b+c)
theorem nonvacuous : flux 0.25 0.17 0.23=0.14375 := by norm_num [flux]

end BioProblems.Statements.CholinePetSeparation
