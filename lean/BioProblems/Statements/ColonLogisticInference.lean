import Mathlib

/-! PMC7072410 · Methods logistic function, Table 1 and Figs. 1–6
최댓값 1인 진단 연령 곡선의 증가·감소와 특이점, 네 집단의 변곡점, 그 곡선으로 정상 상피의 자가촉매 중합 및 정상상태를 식별할 수 있는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.ColonLogisticInference

def curve (a k t : ℝ) := 1/(1+a*Real.exp (-(k*t)))
def rate (a k t : ℝ) := k/(1+a*Real.exp (-(k*t)))
theorem nonvacuous : curve 1 1 0 = 1/2 := by norm_num [curve]

end BioProblems.Statements.ColonLogisticInference
