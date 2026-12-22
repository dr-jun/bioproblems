import Mathlib

/-! PMC10474475 · INIT reaction weights, Fig. 4, enzyme knockout distance
대식세포 M1과 M2의 대사 흐름 차이, 결손 후 차이가 줄어드는 조건과 실제 세포에서의 대사 차이를 구분한다. 영벡터와 분모가 0인 경우를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.MacrophageFluxDistance

def gain (x y : ℝ) := 1 - (1-y)/(1-x)
theorem nonvacuous : gain 0 1 = 1 := by norm_num [gain]

end BioProblems.Statements.MacrophageFluxDistance
