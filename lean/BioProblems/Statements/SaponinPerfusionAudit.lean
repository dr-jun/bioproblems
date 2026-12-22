import Mathlib

/-! PMC4926073 · Eqs. (1)–(2), Tables 6 & 8, Figs. 5–8, Discussion
양의 면적·농도·유량, 부피 보정한 농도비, 동일 용량 20 mg/kg에서 두 물질의 투과·노출 차이를 판정하고 검출한계와 당사슬 구조 설명을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.SaponinPerfusionAudit

def apparent (flux area conc : ℝ) := flux / (area*conc)
def effective (q ratio surface : ℝ) := -q * Real.log ratio / surface
theorem nonvacuous : apparent 2 4 1 = 1/2 ∧ effective 1 1 2 = 0 := by
  norm_num [apparent,effective]

end BioProblems.Statements.SaponinPerfusionAudit
