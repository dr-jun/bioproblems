import Mathlib

/-! PMC6123670 · Methods, Ts and Tc quantification, cell cycle equations, Fig. 2e–i
정상 생쥐 유선 상피에서 생식 주기 내·주기 간 증식 차이를 평가한다. 3시간과 14시간 표지 간격, S기와 전체 주기, 세포 유형 및 조직별 분산을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.MammaryPulseTimes

def cycle (q r : ℝ) := 14 + 3/q*r
theorem nonvacuous : cycle (15/37) (30/37) = 20 := by norm_num [cycle]

end BioProblems.Statements.MammaryPulseTimes
