import Mathlib

/-! PMC7165384 · Spatial model, expected counts and posterior variance ratio
양의 기대 건수와 공간 로그위험에서 기준율과 지역효과의 분해, 공변량이 설명하는 분산과 질병 원인의 구분을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.ChildhoodCancerSpatialVariance

def fraction (x y : ℝ) : ℝ := x/(x+y)
def intensity (e x z : ℝ) := e*Real.exp (x+z)
theorem nonvacuous : fraction 1 1=1/2 := by norm_num [fraction]

end BioProblems.Statements.ChildhoodCancerSpatialVariance
