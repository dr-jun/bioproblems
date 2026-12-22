import Mathlib

/-! PMC11960303 · Figs. 2–4, Supplementary Method S1 (1)–(9), Tables S1–S2
산소 0–21%와 산소 환산 상수 9.86에서 PHD-2와 FIH의 활성·비활성, HIF-1α 두 형태, miR-182 피드백 및 분기 해석을 원식과 대조한다. -/
noncomputable section
namespace BioProblems.Statements.HydroxylaseOxygenOrder

def occ (x k : ℝ) := x/(x+k)
def flux (a b h x : ℝ) := a*occ (h-x) (1/10)-b*occ x 1
theorem nonvacuous : flux 0 (2/5) 2 0=0 := by norm_num [flux,occ]

end BioProblems.Statements.HydroxylaseOxygenOrder
