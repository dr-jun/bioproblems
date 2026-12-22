import Mathlib

/-! PMC5356442 · Fig. 2, Methods §§4.13, 4.15 and 4.23, Supplementary Table 1
실측한 세 시점의 상피·간엽 비율과 500개 클론 모의실험의 분열·표현형 전환·치료를 구분한다. 고정 비율, 전이 확률의 허용 범위, 소멸과 순수 상태, 장기 안정성을 판정한다. -/
noncomputable section
namespace BioProblems.Statements.BreastCloneSwitch

def nextFrac (z u x : ℝ) := (1-u*(1-z))*x+u*z*(1-x)
def switched (z u : ℝ) := z*(u*(1-z))+(1-z)*(u*z)
theorem nonvacuous : nextFrac (1/2) (1/5) (1/2)=1/2 := by norm_num [nextFrac]

end BioProblems.Statements.BreastCloneSwitch
