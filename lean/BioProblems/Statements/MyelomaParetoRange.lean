import Mathlib

/-! PMC10503963 · Eq. (1), S1 Text, MOFA utopia, nadir and NNC
골수종과 기질세포의 공동 대사 모형에서 목적이 둘 이상일 때 대사량의 정규화, 파레토 경계와 실제 공동 배양에서의 대사 교환을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.MyelomaParetoRange

def loss (u n x : ℝ) := (x-u)/(n-u)
theorem nonvacuous : loss 1 0 (1/2) = 1/2 := by norm_num [loss]

end BioProblems.Statements.MyelomaParetoRange
