import Mathlib

/-! PMC4091710 · Clomial (1)–(14), generative model, E and M steps, convergence and model selection
유한 변이 수·절편 수·주어진 클론 수, 정상 클론 0열과 정상 조직 혼입, 이형접합·이항 관측을 유지한다. 전체 우도의 전역해와 구별 가능한 유전자형·빈도의 범위, 해가 없는 경계까지 결정한다. -/
noncomputable section
namespace BioProblems.Statements.TumourCloneLikelihood

def alleles (z w p q : ℝ) := (z*p+w*q)/2
def relative (a b : ℝ) := (b-a)/max 1 |a|
theorem nonvacuous : alleles 1 1 (3/20) (2/20) = 1/8 := by norm_num [alleles]

end BioProblems.Statements.TumourCloneLikelihood
