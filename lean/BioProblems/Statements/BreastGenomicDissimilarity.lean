import Mathlib

/-! PMC2946304 · Methods, genomic distance-entrained clustering, two displayed equations and Additional file 7
793개 ER 양성 종양의 군집에서 위치와 발현 상관의 개별 기여를 검토한다. a=0.25, λ=0.5, h=10 Mb, 상관 범위 양 끝과 불변 유전자를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.BreastGenomicDissimilarity

def weight (x : ℝ) := 1/(1+Real.exp ((x-10)/4))
def curve (r : ℝ) := 2/(1+Real.exp (2*Real.pi*r))
def dissim (x r : ℝ) := weight x/2*curve r+(1-weight x/2)*(1-r)
theorem nonvacuous : dissim 10 0=1 := by norm_num [dissim,weight,curve]

end BioProblems.Statements.BreastGenomicDissimilarity
