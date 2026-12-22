import Mathlib

/-! PMC4004554 · Simple model Eqs. (1)–(5), (12)–(15), (20), Figs. 2–7 and periodic patterns
경쟁하는 세포 내부 신호와 일정하거나 인접 세포에서 유래하는 주신호를 모두 포함한다. 활성·억제·중립 경계, 자율 이중안정성과 육각 배열의 선형 불안정, 다양한 비율의 주기 및 국소 무늬의 가능성이 목표다. -/
noncomputable section
namespace BioProblems.Statements.CisSignalPatternModes

def signal (m e r l : ℝ) := (m+e*r*l)/(1+m+r*l)
def nullcline (l : ℝ) := (1-l)*(1+10*l)^2-36*l
theorem nonvacuous : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ nullcline l=0 :=
  ⟨1/5,by norm_num [nullcline]⟩

end BioProblems.Statements.CisSignalPatternModes
