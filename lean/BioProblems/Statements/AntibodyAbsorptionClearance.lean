import Mathlib

/-! PMC7531508 · Eq. (1), Table 3 and pharmacokinetic analysis
정맥과 피하 경로별 용량과 노출량, 제거율, 이용률 및 보유시간 지표에서 항체별 흡수 차이가 식별되는 조건을 판정한다. -/
noncomputable section
namespace BioProblems.Statements.AntibodyAbsorptionClearance

open scoped BigOperators
def exposure (d f c : ℝ) : ℝ := d*f/c
def retention (t o e : ℝ) := 100*(t-o)/(e-o)
theorem nonvacuous : exposure 1 (1/2) (1/4)=2 := by norm_num [exposure]

end BioProblems.Statements.AntibodyAbsorptionClearance
