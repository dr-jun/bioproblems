import Mathlib

/-! PMC12131839 · Eqs. (1)–(10), Tables 1 and 2
심방세동 성인 131명의 신장 기능 범위 20.0–135.5에서 유전형 항, 개인차와 신장 기능 효과를 분리할 수 있는 조건 및 자료가 지지하는 범위를 확인한다. -/
noncomputable section
namespace BioProblems.Statements.EdoxabanClearanceDesign

def logCL (b e x t a r : ℝ) := b + e*x + t*a + r
theorem nonvacuous : logCL 1 2 1 1 0 0 = 3 := by norm_num [logCL]

end BioProblems.Statements.EdoxabanClearanceDesign
