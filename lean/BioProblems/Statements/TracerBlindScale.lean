import Mathlib

/-! PMC3533373 · Eq. (1), MCBE tail normalization and Eqs. (2)–(3)
정확한 연속 관측에서 조직별 양의 속도와 혈장 분율을 갖는 약동학식의 공통 척도 및 모양 식별과 실제 표본의 잡음·지연을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.TracerBlindScale

def tissue (K I v C : ℝ) := K*I+v*C
def factor (K k v x : ℝ) := v+K/(x+k)
theorem nonvacuous : tissue 2 3 (1/4) 4 = 7 := by norm_num [tissue]

end BioProblems.Statements.TracerBlindScale
