import Mathlib

/-! PMC8766907 · Quantification of synchrony, instantaneous phase and Z statistic
양의 세포 수와 시간 표본에서 위상벡터 통계량의 범위와 시간 평균, 동일한 동기화 값이 다른 이식 조직의 박동을 구별하는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.GraftBeatCoherence

def coher (z : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, z i) / n
theorem nonvacuous : coher (fun _ => 1) 2=1 := by norm_num [coher,Finset.sum_range_succ]

end BioProblems.Statements.GraftBeatCoherence
