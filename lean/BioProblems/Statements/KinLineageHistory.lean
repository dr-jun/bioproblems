import Mathlib

/-! PMC8577313 · Fig. 4b–e, Extended Data 9, Methods KCA and Calculating Time Spent in Each State
117개 집락의 정상·가역 전이행렬과 세대 거리 1–6의 친족 상관, 세 점 빈도, 역추정한 체류시간이 항상성 기전을 얼마나 결정하는지 판정한다. 비가역 대안과 영확률도 구분한다. -/
noncomputable section
namespace BioProblems.Statements.KinLineageHistory

def stay (x : ℝ) := (1+x)/2
def sib (x : ℝ) := ((stay x)^2+(1-stay x)^2)/2
def parent (x : ℝ) := (stay x)^2/(2*sib x)
theorem nonvacuous : 0 < stay (1/2) ∧ stay (1/2) < 1 ∧ sib (1/2) = 5/16 := by
  norm_num [stay,sib]

end BioProblems.Statements.KinLineageHistory
