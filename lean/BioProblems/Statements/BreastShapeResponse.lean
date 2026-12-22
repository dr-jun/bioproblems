import Mathlib

/-! PMC4380925 · Prediction of changes in NF-κB from changes in morphology, m1, Fig. 4D
교란 전 유방 세포주의 모양·접촉 환경과 신호 활성의 관계 및 약물 처리 10개 세포주에서 주름, 핵과 세포질 면적비, 이웃 비율의 배수 변화가 설명하는 범위를 구별한다. -/
noncomputable section
namespace BioProblems.Statements.BreastShapeResponse

def foldEstimate (r a f : ℝ) := 0.055*r-0.72*a-0.3*f+1.99
theorem nonvacuous : foldEstimate 1 1 1 = 41/40 := by norm_num [foldEstimate]

end BioProblems.Statements.BreastShapeResponse
