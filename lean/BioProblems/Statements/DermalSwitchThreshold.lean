import Mathlib

/-! PMC11066433 · Fig. 4A–C, Fig. S8B, STAR Methods Eqs. 1–6 and 12, Haga2023 bifurcation_analysis
식 (1)–(6)의 양의 반응률, 실측 힐 지수 1.6·1.7과 출판 코드 c/d3=1을 고정한다. 양의 K1·K2에서 저·고 안정 평형의 분기와 THBS1의 우선 제어라는 논문 주장을 두 단면, 문턱, 중근, 영점까지 판정한다. -/
noncomputable section
namespace BioProblems.Statements.DermalSwitchThreshold

def activation (h f p q : ℝ) := h*q/((h+p)*(f+q))
def threshold (h f x q : ℝ) := h*(q/((f+q)*x)-1)
def characteristic (a b c u v z : ℝ) :=
  (z+a)*(z+b)*(z+c)-a*c*u*(z+b)-b*c*v*(z+a)
def ridge (t w : ℝ) :=
  (59/25)*t^6/(t^16+2/125)*((t^17+1/500)/(t^17+1/500+w)-t^10)
theorem nonvacuous : 14 < ridge (3/4) (33/50000) := by norm_num [ridge]

end BioProblems.Statements.DermalSwitchThreshold
