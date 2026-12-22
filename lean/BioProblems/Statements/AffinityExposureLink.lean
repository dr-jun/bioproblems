import Mathlib

/-! PMC6738369 · Methods Eqs. 1–3, Table 2 and Sensitivity Analysis for Ki
양의 결합·해리율의 열역학 관계, 자유에너지 추정 오차가 억제 상수에 미치는 영향 및 생리 기반 노출량 예측의 식별 한계를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.AffinityExposureLink

def freeEnergy (t a b : ℝ) := -t*Real.log (a/b)
def affinity (g t : ℝ) := Real.exp (g/t)
theorem nonvacuous : affinity 0 1 = 1 := by norm_num [affinity]

end BioProblems.Statements.AffinityExposureLink
