import Mathlib

/-! PMC10312429 · Preprint Methods, shifted Hill functions, RACIPE parameter ranges and z-scores
양의 생성·분해율과 문턱을 갖는 모형에서 활성과 억제, 조절 배율의 정규화, 표준화 유전자 점수와 표현형 전환을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.MelanomaPhenotypeScores

def shifted (a x l : ℝ) := (a+l*x)/(a+x)
theorem nonvacuous : shifted 1 1 3=2 := by norm_num [shifted]

end BioProblems.Statements.MelanomaPhenotypeScores
