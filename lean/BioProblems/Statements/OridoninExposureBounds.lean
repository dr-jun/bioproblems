import Mathlib

/-! PMC6882484 · Methods, Papp, microsomes and data analysis, Table 1, Figs. 1–2
쥐에서 병용 시 경구 생체이용률과 주요 기전을 판정한다. 군별 6개체의 평균·표준편차, 5% 유의수준, 두 용량 표기, 유한 노출·청소율·투과 및 대사를 구분한다. -/
noncomputable section
namespace BioProblems.Statements.OridoninExposureBounds

def score (d a b : ℝ) := 6*d^2/(a^2+b^2)
def central (z : ℝ) := z-4*z^3/3+6*z^5/5-4*z^7/7+z^9/9
def exposure (f c : ℝ) := f/c
theorem nonvacuous : central 1 = 128/315 := by norm_num [central]

end BioProblems.Statements.OridoninExposureBounds
