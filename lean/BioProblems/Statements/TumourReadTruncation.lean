import Mathlib

/-! PMC8054914 · STAR Methods, SpoilSport, nrpcc and Fig. S2, Fig. 3
2,658개 종양 유전체의 하위 클론 범위·기원·동인을 판별한다. 단일 사본, 고정 깊이 이항 가정의 검출 문턱과 보정, 30%·사본당 10개 읽기 기준, 실제 암종별 기원을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.TumourReadTruncation

def retained (left : ℝ) := 1-left
def printed (left : ℝ) := retained left/left
def inverseRate (left : ℝ) := 1/retained left
def meanAt {ι : Type} (s : Finset ι) (x w : ι → ℝ) :=
    (∑ i ∈ s, x i * w i) / (∑ i ∈ s, w i)
theorem nonvacuous : (4:ℝ)*(1/2)^3*(1/2)+(1/2)^4=5/16 := by norm_num

end BioProblems.Statements.TumourReadTruncation
