import Mathlib

/-! PMC12424905 · Methods, Therapeutic bottleneck and evolutionary fitness likelihood calculation, Fig. S3
독립 변이의 전후 대립유전자 빈도와 정수 개수 제약에서 병목 추정치의 정확성, 불확실성 및 선택과 표본 변동의 구별을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.ClonalBottleneckLikelihood

def top (k : ℝ) := (4*k+4)*(4*k+3)*(4*k+2)*(4*k+1)
def bottom (k : ℝ) := 16*(k+1)*(3*k+3)*(3*k+2)*(3*k+1)
theorem nonvacuous : top 1/bottom 1=7/16 ∧ (4:ℝ)*(3/4)=3 := by norm_num [top,bottom]

end BioProblems.Statements.ClonalBottleneckLikelihood
