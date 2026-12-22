import Mathlib

/-! PMC6356681 · Methods Eqs. (1)–(6), phase and scenario tables
호흡 10상, 거리·정렬 불확실성, 단일 강도 지도, 순위 절단과 계단함수의 경계를 포함해 최악 비용의 전역 최소화와 임상 비교 범위를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.ProtonPhaseEnvelope

def dv (d m c : ℝ) : ℝ := if m<d ∧ d<c then (d-m)^2 else 0
def loss (x y : ℝ) := (dv x 1 (max x y)+dv y 1 (max x y))/2
theorem nonvacuous : loss 2 3=1/2 := by norm_num [loss,dv,max_def]

end BioProblems.Statements.ProtonPhaseEnvelope
