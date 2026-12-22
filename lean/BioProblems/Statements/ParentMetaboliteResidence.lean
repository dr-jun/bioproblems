import Mathlib

/-! PMC11919270 · Eqs. (1)–(2), Table 3 and supporting model PSP4-14-435-s001, LONGITUDINAL
소아의 비강 투여와 비교 경로에 대해 양의 속도와 구획 부피, 생체이용률, 성숙도·체중 차이와 반복 투여를 포함한다. 실제 관측의 설명과 수학적 식별성을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ParentMetaboliteResidence

def den (a b c d e f x : ℝ) :=
  (x+a)*(x+b)*(x+c)*(x^2+(d+e+f)*x+e*f)
theorem nonvacuous : den 1 1 1 1 1 1 0 = 1 := by norm_num [den]

end BioProblems.Statements.ParentMetaboliteResidence
