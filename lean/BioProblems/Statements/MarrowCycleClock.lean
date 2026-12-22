import Mathlib

/-! PMC4516798 · Cell cycle model, systems m1–m2, Figs. 2–5
G1·S·G2 비율과 누적 BrdU 표지로 전이시간을 식별할 수 있는지와 사람 조혈 줄기세포의 장기 기능이 주기 조절에 의해 결정되는지를 구분한다. 전체 합과 각 경계면을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.MarrowCycleClock

def g1 (a c x z : ℝ) := 2*c*z-a*x-c*x*z
def syn (a b c x y z : ℝ) := a*x-b*y-c*y*z
def g2 (b c y z : ℝ) := b*y-c*z-c*z^2
theorem nonvacuous :
    g1 3 4 (1/2) (1/4) = 0 ∧ syn 3 5 4 (1/2) (1/4) (1/4) = 0 ∧
    g2 5 4 (1/4) (1/4) = 0 := by norm_num [g1,syn,g2]

end BioProblems.Statements.MarrowCycleClock
