import Mathlib

/-! PMC12340475 · Materials and methods, calibration equation and pixel-wise conversion
두 색 채널의 편차에서 선량을 역산하는 조건, 보정상수 식별성과 오차 전파, 실제 세포 위치의 오차량 검증을 다룬다. -/
noncomputable section
namespace BioProblems.Statements.FilmDoseRecovery

def channel (a b c d : ℝ) := a/(c+d)+b
def invert (a b c y : ℝ) := a/(y-b)-c
theorem nonvacuous : channel 6 1 1 2 = 3 := by norm_num [channel]

end BioProblems.Statements.FilmDoseRecovery
