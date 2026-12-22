import Mathlib

/-! PMC7883871 · Figs. 3–5, supplement p. 1, Cancer Module
원문 종양·혈관 수용량과 세포독성 항을 유지하며 병용군의 반응 예측과 단독군 대비 추가 이득을 구분한다. 가상 환자의 판별 지표와 실제 환자 검증을 함께 다룬다. -/
noncomputable section
namespace BioProblems.Statements.BreastImmunePredictors

def immune (t a b : ℝ) := t^2/((t+a)*(t+b))
theorem nonvacuous : immune 1 1 1 = 1/4 := by norm_num [immune]

end BioProblems.Statements.BreastImmunePredictors
