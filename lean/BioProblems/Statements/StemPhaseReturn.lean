import Mathlib

/-! PMC12900431 · Eqs. 1–2 and Fig. 5A–B, piecewise linear phase response
위상을 1로 나눈 나머지로 표현한 자극 사상의 잠김 구역, 경계에서의 불연속과 주기, 이온 전류 모형과의 대응을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.StemPhaseReturn

def prc (r x : ℝ) := if x < r then 1 else x
def stepPhase (r t x : ℝ) := Int.fract (x+t-prc r x)
theorem nonvacuous : stepPhase (3/4) (1/4) (3/4) = 1/4 := by
  norm_num [stepPhase,prc,Int.fract]

end BioProblems.Statements.StemPhaseReturn
