import Mathlib

/-! PMC11908799 · Methods, StatOT and lineage-marking gene heat maps, consistent and variable genes
비용 평균을 정규화에 쓴 계통 할당과 유전자별 시간 점수의 가정, 연령별 계통 전환 및 조혈 전구세포의 변화 추론을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.HematopoiesisTimeOrder

def birthScore (a b x y : ℝ) := (a*x+b*y)/(x+y)
theorem nonvacuous : birthScore 0 1 1 1 = 1/2 := by norm_num [birthScore]

end BioProblems.Statements.HematopoiesisTimeOrder
