import Mathlib

/-! PMC12657120 · Constrained logistic fit, ARR, RRR, ERR and Figs. 7–8
각 일치군의 로지스틱 회귀식과 양 끝의 하한, 위험 감소 지표 및 군별 차이의 성립 범위를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.AllograftLogisticFloor

def prob (z : ℝ) := 1/(1+Real.exp (-z))
def score (a b x : ℝ) := a+b*x
theorem nonvacuous : prob (score 0 0 300)=1/2 := by norm_num [prob,score]

end BioProblems.Statements.AllograftLogisticFloor
