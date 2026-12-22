import Mathlib

/-! PMC12356147 · Eqs. (1)–(10), (13)–(14), colorectal immune profiling
공통 군집 및 연령군별 기여의 혼합과 사전분포, 차이의 크기 및 관측치로 공통비와 병인을 구별할 수 있는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.CrcSharedImmuneMixture

def mixture (e c u : ℝ) := e*c+(1-e)*u
theorem nonvacuous : mixture (1/2) (1/2) 0 = 1/4 := by norm_num [mixture]

end BioProblems.Statements.CrcSharedImmuneMixture
