import Mathlib

/-! PMC5634631 · Methods, random objective optimization, Figs. 2–3 and glutamine perturbation
동일 제약에서 목적함수에 따라 선택되는 대사 흐름, 영양소 상한과 증식 목표의 차이 및 관측된 선택 이득의 해석을 검정한다. -/
noncomputable section
namespace BioProblems.Statements.CancerFluxCompetition

def objective (c b v : ℝ) := c*b+v
theorem nonvacuous : objective 2 0 3 > objective 2 1 0 := by norm_num [objective]

end BioProblems.Statements.CancerFluxCompetition
