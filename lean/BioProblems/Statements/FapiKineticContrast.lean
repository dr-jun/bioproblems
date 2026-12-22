import Mathlib

/-! PMC13314683 · Pharmacokinetic modelling, 1T2k, 2T4k, 2T3k and Tables 2–3
양의 구획 속도상수와 상대 표준오차 25% 기준에서 가역·비가역 지표의 역산, 경계 및 실제 병변 감별 성능을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.FapiKineticContrast

def vt (a b c d : ℝ) := a/b*(1+c/d)
def influx (a b c : ℝ) := a*c/(b+c)
theorem nonvacuous : vt 2 1 1 1 = 4 ∧ influx 2 1 1 = 1 := by norm_num [vt,influx]

end BioProblems.Statements.FapiKineticContrast
