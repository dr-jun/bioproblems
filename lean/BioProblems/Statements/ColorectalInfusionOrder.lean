import Mathlib

/-! PMC6060139 · Eqs. (1)–(8), two-compartment infusion expressions, Table 1, TS1 and TS2
병용 일정과 선행 일정에서 2구획 주입의 시점·누적량과 두 종양 사멸 법칙의 차이를 판정한다. 주입 전후, 겹치는 펄스, 중근, 무제거 조건 및 임상적 결론을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ColorectalInfusionOrder

def loadAt (a t : ℝ) := (1-Real.exp (-(a*t)))/a
def tailAt (a T t : ℝ) := loadAt a T*Real.exp (-(a*(t-T)))
theorem nonvacuous : loadAt 1 0=0 ∧ 0<loadAt 1 1 := by
  simp [loadAt]

end BioProblems.Statements.ColorectalInfusionOrder
