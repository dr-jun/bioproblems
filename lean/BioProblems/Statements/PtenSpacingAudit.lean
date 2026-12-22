import Mathlib

/-! PMC5552881 · Statistical significance of span, successive distances and evenness of MREs
독립 균일 귀무모형에서 결합 부위 수, 범위, 간격의 결합확률과 균등성 통계의 정규근사 및 실제 경쟁 기능과의 연관성을 평가한다. -/
noncomputable section
namespace BioProblems.Statements.PtenSpacingAudit

def gapFactor (n : ℝ) := (n+1)^4*(n+2)^2*(n+3)*(n+4)
def singleVar (n : ℝ) := 4*n*(2*n^3+2*n^2-3*n+3)/gapFactor n
def pairCov (n : ℝ) := -4*(n^3-n^2-6*n+2)/gapFactor n
def correctedVar (n : ℝ) := 4*(n^2+2*n-1)/((n+1)^4*(n+2)^2*(n+3))
def meanY (n : ℝ) := n/((n+1)^2*(n+2))
theorem nonvacuous : 0 < correctedVar 4 ∧ pairCov 4 < 0 := by
  norm_num [correctedVar,pairCov,gapFactor]

end BioProblems.Statements.PtenSpacingAudit
