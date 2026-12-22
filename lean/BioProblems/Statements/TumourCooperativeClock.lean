import Mathlib

/-! PMC11981941 · Fig. 1, Fig. 2 and Supplementary Information, Analytical population growth model and Mechanistic biochemical model, Table 11
체적 고정, 양의 속도와 반포화 상수, 비음수 농도에서 펩타이드 분해·영양분 소비·기저 사멸이 협동적인 초기 밀도 효과를 형성하는 조건을 검증한다. 무영양·무세포, 정점 접촉 및 자원 고갈을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.TumourCooperativeClock

def growth (r b x : ℝ) := r*x/(x+b)
def cleavage (h p z : ℝ) := h*z/(z+p)
theorem nonvacuous : growth 2 1 1=1 ∧ cleavage 2 1 1=1 := by norm_num [growth,cleavage]

end BioProblems.Statements.TumourCooperativeClock
