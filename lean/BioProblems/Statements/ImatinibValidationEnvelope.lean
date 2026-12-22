import Mathlib

/-! PMC12454585 · Eqs. 1–6, Table 3, Fig. 1, prediction, simulation and Bayesian forecasting diagnostics
원 논문의 외부 표본 39명, 모약물 122개·대사체 100개 농도에서 양의 체중·관측 농도, 15개 원 모형과 보정 가능 모형, 대사체, 소아와 성인 하위군 및 세 진단 방식을 유지한다. 사전 문턱은 절대 MDPE≤15%, MDAPE≤30%, F20≥35%, F30≥50%이다. -/
noncomputable section
namespace BioProblems.Statements.ImatinibValidationEnvelope

def acceptable (b a f g : ℝ) := |b| ≤ 15 ∧ a ≤ 30 ∧ 35/100 ≤ f ∧ 1/2 ≤ g
theorem nonvacuous : acceptable 15 30 (35/100) (1/2) := by norm_num [acceptable]

end BioProblems.Statements.ImatinibValidationEnvelope
