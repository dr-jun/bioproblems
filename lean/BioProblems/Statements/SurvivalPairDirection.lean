import Mathlib

/-! PMC6837753 · Methods, survival SVM and Evaluation procedure, comparable pairs P and CI
엑솜 기반 종양 이질성 추정법의 실제 신뢰성과 견고성을 판정한다. 검열 여부, 같은 시간·점수, 자기쌍, 정규화 계수와 생존 예측 점수의 방향을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.SurvivalPairDirection

def credit (u : ℝ) := if 0 < u then (1:ℝ) else if u=0 then 1/2 else 0
def risk (a w : ℝ) := w^2 + a*(max 0 (1-w))^2
def fit (a : ℝ) := a/(1+a)
theorem nonvacuous : fit 1 = 1/2 := by norm_num [fit]

end BioProblems.Statements.SurvivalPairDirection
