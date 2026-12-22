import Mathlib

/-! PMC8262137 · Eqs. (1)–(3), Figs. 2–5
두 안트라사이클린의 약물 배출 기전과 반응 상수 차이를 판정한다. 농도 0부터 포화 극한까지 ATP 가수분해·형광 소광·잔류 신호와 수송 구조의 연결을 다룬다. -/
noncomputable section
namespace BioProblems.Statements.AnthracyclinePlateau

def rate (b p k x : ℝ) := b+(p-b)*x/(k+x)
def glow (f b k x : ℝ) := b+(f-b)/(1+k*x)
def dropAt (a k x : ℝ) := a*x/(k+x)
theorem nonvacuous : rate 586 515 62.55 62.55=550.5 := by norm_num [rate]

end BioProblems.Statements.AnthracyclinePlateau
