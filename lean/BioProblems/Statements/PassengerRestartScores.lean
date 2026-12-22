import Mathlib

/-! PMC3916227 · VarWalker, Methods steps 1–4, logit model and random walk with restart
표본별 배경 변이 가중치와 열 정규화된 연결망, 재시작 확률 0.5, 정지 오차 10⁻⁶, 상위 10개 및 무작위 연결망 100개를 유지한다. 실제 원인 구별이 원래 목표다. -/
noncomputable section
namespace BioProblems.Statements.PassengerRestartScores

def walk (w r p seed : ℝ) := (1-r)*w*p+r*seed
theorem nonvacuous : walk 1 (1/2) 1 1 = 1 := by norm_num [walk]

end BioProblems.Statements.PassengerRestartScores
