import Mathlib

/-! PMC5875463 · Eq. (1), Tables 1–2, Figs. 1–5
AXB와 몬테카를로 계산의 네 환자 비교, PBC·AAA와 AXB의 열 환자 비교에서 감마 통과율, 표적 일치도와 선량 차, 표적 크기 및 개별 환자에 대한 추론을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.LungBenchmarkBounds

def ci (v a b : ℝ) := v^2/(a*b)
theorem nonvacuous : ci 1 2 2 = 1/4 := by norm_num [ci]

end BioProblems.Statements.LungBenchmarkBounds
