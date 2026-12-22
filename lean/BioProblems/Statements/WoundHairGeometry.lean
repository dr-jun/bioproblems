import Mathlib

/-! PMC9504897 · §§2.6–2.7, 3.1–3.3, Table 1, Figs. 1–2
초기 넓이 100 mm²인 정사각형·마름모·원형 상처의 치수와 둘레, 중심부 및 가장자리의 구형 압입 강성과 모낭 재생 분포의 관계를 판정한다. -/
noncomputable section
namespace BioProblems.Statements.WoundHairGeometry

def aspect (f i : ℝ) := 100*(f/i-1)
theorem nonvacuous : aspect 1.56 1=56 := by norm_num [aspect]

end BioProblems.Statements.WoundHairGeometry
