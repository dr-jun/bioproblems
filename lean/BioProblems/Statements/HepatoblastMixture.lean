import Mathlib

/-! PMC10550115 · Figs. 1D–F, 3D, 4, Mathematical modelling and clone-size distributions
두 운명으로의 분화와 계통별 증식이 최종 비율에 미치는 효과, 분열수와 클론 크기 분포, 혼합 클론 비중에서 출발 세포 비중을 추론하는 조건을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.HepatoblastMixture

def bile (b r : ℝ) := r*b/(2-b+r*b)
theorem nonvacuous : bile (1/5) 1 = 1/10 := by norm_num [bile]

end BioProblems.Statements.HepatoblastMixture
