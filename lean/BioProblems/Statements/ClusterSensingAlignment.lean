import Mathlib

/-! 1605.00712 · LEGI, Mmatrix, polarVec and the cellular Potts model
유방 상피세포 집단의 얕은 신호 기울기, 대칭적 접촉과 잡음, 세포 극성의 기억 및 실제 집단 이동을 구별한다. 고립 세포와 연결이 끊어진 경우도 포함한다. -/
noncomputable section
namespace BioProblems.Statements.ClusterSensingAlignment

def mode (k m l : ℝ) := k/m-k/(m+l)
theorem nonvacuous : mode 2 1 1 = 1 := by norm_num [mode]

end BioProblems.Statements.ClusterSensingAlignment
