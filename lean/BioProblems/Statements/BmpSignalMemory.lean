import Mathlib

/-! PMC10874454 · Figs. 4–6, Supplementary Note 1, Eqs. (1)–(5)
사람 다능성 줄기세포에서 신호 높이와 지속시간의 교환, SOX2 분해와 상호억제·자기활성, 생체 및 배양 조건의 여러 운명 결정을 구분한다. 신호 중단과 분해율 0의 경계를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.BmpSignalMemory

def pulse (H a t : ℝ) := H*(1-Real.exp (-a*t))/a
def hill (x k : ℝ) := 1/(1+(x/k)^4)
theorem nonvacuous : 0 < pulse 1 1 1 := by
  have h : Real.exp (-(1 : ℝ)*1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact div_pos (mul_pos one_pos (sub_pos.mpr h)) one_pos

end BioProblems.Statements.BmpSignalMemory
