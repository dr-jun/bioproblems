import Mathlib

/-! PMC5543144 · Fig. 1 and Figs. 2–5, Supplementary information pp. 1–2
두 배양 환경에서 여덟 변수와 잡음에 의존하는 Nanog 저발현군의 지속과 증식 동역학을 검토한다. 외부 상태가 주어졌을 때의 모든 양의 정상근과 중근, 영 기저신호를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.NanogConditionalSwitch

def drift (d K a b x : ℝ) := b+a*x^2/(K+x^2)-d*x
def cubic (d K a b x : ℝ) := d*x^3-(a+b)*x^2+d*K*x-b*K
theorem nonvacuous : drift 1 11 (60/11) (6/11) 1 = 0 := by norm_num [drift]

end BioProblems.Statements.NanogConditionalSwitch
