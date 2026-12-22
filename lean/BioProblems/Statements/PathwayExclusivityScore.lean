import Mathlib

/-! PMC3662702 · Multi-Dendrix (1)–(7), disjoint gene sets and permutation distance
환자 m명, 유전자 n개, t개 경로의 크기 제약을 지키며 포괄성과 상호 배타성을 최대화한다. 최적 경로의 결정과 실제 발암 원인의 식별을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.PathwayExclusivityScore

def hit (h : ℕ) : ℕ := if h = 0 then 0 else 1
def row (h c : ℕ) : ℤ := 2 * (c : ℤ) - h
def pairScore (u v : ℕ) : ℤ := row u (hit u) + row v (hit v)
theorem nonvacuous : pairScore 1 0 = 1 := by norm_num [pairScore,row,hit]

end BioProblems.Statements.PathwayExclusivityScore
