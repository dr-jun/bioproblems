import Mathlib

/-! PMC3789713 · Model description, growth and apoptosis probabilities, e001–e004
기질 부착·탈락, 세포 장력과 두 문턱값의 변동이 성장 및 사멸 진입 확률을 어떻게 바꾸는지, 이것이 조직 수준의 암 진행을 설명하는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.EpithelialStressSwitch

def sigmoid (x : ℝ) := (1+x/Real.sqrt (1+x^2))/2
def growth (x s : ℝ) := s*sigmoid x
def death (y s : ℝ) := 1-s*sigmoid y
theorem nonvacuous : growth 0 1 = 1/2 ∧ death 0 1 = 1/2 := by
  norm_num [growth, death, sigmoid]

end BioProblems.Statements.EpithelialStressSwitch
