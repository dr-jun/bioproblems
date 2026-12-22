import Mathlib

/-! PMC11385303 · Methods, covariate selection, Tables 1–3, final PopPK model and Discussion
간암 118명 및 비교군 78명의 약동학적 군 차이를 검토한다. 개별 효과와 체중·직접 빌리루빈 보정, 혼합효과 추정 오차와 유의성, 단일 구획 및 선형 소실을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.TransplantTacrolimusContrast

def traceAmount (d a k v x y : ℝ) := d*a*(x-y)/(v*(a-k))
theorem nonvacuous : traceAmount 1 2 1 1 (1/2) (1/4) > 0 := by norm_num [traceAmount]

end BioProblems.Statements.TransplantTacrolimusContrast
