import Mathlib

/-! PMC7544799 · MEDIRAD Eqs. (1)–(8), Tables 4–5 and dead-time factors
다섯 영상 장치의 부피별 회복계수, 계수율 손실 및 불확실성에서 출발해 환자 위험과 치료 최적화에 필요한 정량 범위를 다룬다. -/
noncomputable section
namespace BioProblems.Statements.RadioiodineRecovery

def corrected (t x : ℝ) := x/(1-t*x)
def recovery (r a y : ℝ) := r*y/(a+y)
theorem nonvacuous : corrected (1/2) 1 = 2 ∧ recovery 1 2 2 = 1/2 := by
  norm_num [corrected,recovery]

end BioProblems.Statements.RadioiodineRecovery
