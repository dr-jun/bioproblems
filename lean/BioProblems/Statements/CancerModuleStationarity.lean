import Mathlib

/-! PMC3851989 · Methods, Eqs. (1)–(3), β=1 and β=2, cutoff 0.1
비음수 점수와 대칭 가중치에서 제약 보존과 반복 극한의 국소 최대성, 실제 암 유발 유전자 집합 판별을 대조한다. -/
noncomputable section
namespace BioProblems.Statements.CancerModuleStationarity

def obj (x : ℝ) := 2*x*(1-x)+1
def update (x : ℝ) := x*(2*(1-x)+1)/(4*x*(1-x)+1)
theorem nonvacuous : update (1/2)=1/2 ∧ obj (1/2)=3/2 := by norm_num [update,obj]

end BioProblems.Statements.CancerModuleStationarity
