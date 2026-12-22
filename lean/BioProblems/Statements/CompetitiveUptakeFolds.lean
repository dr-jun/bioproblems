import Mathlib

/-! PMC6775169 · Model, five compartment balances and selectivity ξ, Results Figs. 4–7
양의 섭취량과 양의 전달률에서 전신의 물질수지와 선택성에 따른 평형 개수 변화를 구하고, 원래의 다섯 구획 동역학에서 각 평형의 안정성 및 매개변수 민감도까지 점검한다. -/
noncomputable section
namespace BioProblems.Statements.CompetitiveUptakeFolds

def selectivity (B s x : ℝ) := 1-B*Real.exp (-s*x)
def balance (p c e z : ℝ) := (1-e)*p*(1-z)-z*c*e
def fold (p c z : ℝ) := (1-z)*(p+(c-p)*z)
def uptakeResidual (z : ℝ) := Real.exp (5*z)*(1-z)-4/5*(1+9*z)
theorem nonvacuous : 0 < selectivity (4/5) 1 0 ∧ selectivity (4/5) 1 0 < 1 := by
  norm_num [selectivity]

end BioProblems.Statements.CompetitiveUptakeFolds
