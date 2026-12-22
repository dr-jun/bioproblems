import Mathlib

/-! PMC2766098 · Parallel flow chamber Eq. (1), Eqs. (2)–(8), Figs. 5–6
양의 반지름과 유량, 접촉 부분과 결합당 힘이 양수인 모형에서 지름과 표면밀도에 따른 탈착 경계와 실제 확률적 결합을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.IcamCarrierThreshold

def wall (μ q h w : ℝ) := 6*μ*q/(h^2*w)
def printed (μ q h w : ℝ) := 6*μ*q/(h^3*w)
def limitStress (a d ρ f c j : ℝ) := d*ρ*f*j/(a*c*(5*j+12))
theorem nonvacuous : limitStress 1 1 17 1 1 1 = 1 := by norm_num [limitStress]

end BioProblems.Statements.IcamCarrierThreshold
