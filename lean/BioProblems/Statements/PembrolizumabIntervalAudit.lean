import Mathlib

/-! PMC13331044 · Determination and validation of the PK model, V and Cl equations, Fig. 3, Statistics
3주에서 6주 간격으로 바뀐 66명의 단일 구획 모형, 알부민과 체표면적, 요법별 분포용적 및 개인 내 변동을 반영한다. 농도 변화와 실제 이상반응의 관련성을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.PembrolizumabIntervalAudit

def peak (z q : ℝ) := z/(1-q)
theorem nonvacuous : peak 2 ((1/2)^2) > peak 1 (1/2) := by norm_num [peak]

end BioProblems.Statements.PembrolizumabIntervalAudit
