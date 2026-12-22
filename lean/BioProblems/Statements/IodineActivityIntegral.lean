import Mathlib

/-! PMC13589867 · Eqs. (1)–(8), thyroid peak 18–24 h and biexponential decay
양의 투입 방사능과 질량에서 주입 손실, 사다리꼴 구간과 두 지수함수의 꼬리, 장기별 선량 기여 및 연령과 성별의 차이를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.IodineActivityIntegral

def area (a b u v : ℝ) : ℝ := a/u+b/v
def tailFn (a b u v t : ℝ) : ℝ := a/u*Real.exp (-u*t)+b/v*Real.exp (-v*t)
theorem nonvacuous : area 1 1 1 2 = 3/2 := by norm_num [area]

end BioProblems.Statements.IodineActivityIntegral
