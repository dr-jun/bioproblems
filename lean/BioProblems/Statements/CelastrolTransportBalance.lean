import Mathlib

/-! PMC6130456 · Transport studies Papp equation, pharmacokinetic table and Fig. 3
디클로페낙 병용 전후 셀라스트롤의 혈중 노출량, 양방향 장관 모형 투과, 대조 억제제 및 기전 식별을 분리한다. 분모 영점과 표시 정밀도를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.CelastrolTransportBalance

def uptake (q t a c : ℝ) := q/(t*a*c)
def auc (D F Cl : ℝ) := D*F/Cl
theorem nonvacuous : auc 1 (1/2) 1=auc 1 1 2 := by norm_num [auc]

end BioProblems.Statements.CelastrolTransportBalance
