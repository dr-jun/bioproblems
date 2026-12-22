import Mathlib

/-! PMC2722018 · Tables 1–2, MM-GBSA, targeted dynamics and binding energies
두 효소의 정상형과 각 두 변이에서 활성 및 비활성 상태의 에너지 차와 전환 기전을 구별한다. 엔트로피와 표의 반올림, 강제 운동과 자유 전이를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.KinaseActivationContrast

def energy (gas sol entropy : ℝ) : ℝ := gas+sol-entropy
def shift (ai ii aw iw : ℝ) : ℝ := (ai-ii)-(aw-iw)
theorem nonvacuous : energy (-644853) (-328557) 320124 = -1293534 := by
  norm_num [energy]

end BioProblems.Statements.KinaseActivationContrast
