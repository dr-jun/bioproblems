import Mathlib

/-! PMC3691599 · Results, mathematical model of de novo methylation, Fig. 4a,b
양의 속도상수와 유한한 효소 소실률에서 약물 제거 후 두 집단의 즉시·지연 회복, 센서 정지와 재메틸화 수준을 대조한다. 조절 기전의 식별을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.ColonMethylationSwitch

def rate (g y w k : ℝ) := g*y*(1-w/k)
def input (η c w : ℝ) := η*max (c-w) 0
theorem nonvacuous : input 2 10 10 = 0 ∧ rate 80 (1/4000) 10 100 = 9/500 := by
  norm_num [rate,input]

end BioProblems.Statements.ColonMethylationSwitch
