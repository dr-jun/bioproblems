import Mathlib

/-! PMC3287488 · Reprogramming Markov Chain, Fig. 2, Table 1, Additional file 1 transition probabilities
두 세포주기마다 갱신되는 전이, 부분 재프로그래밍과 사멸, 네 단계의 전환 확률과 조건부 시간, 유전자 발현 변화 및 모형의 생물학적 타당성을 다룬다. -/
noncomputable section
namespace BioProblems.Statements.ReprogrammingPassage

def success (x y z w : ℝ) : Prop :=
  11*x=y ∧ 12*y=2*x+z ∧ 69*z=20*x+2*y+16*w+1 ∧ 15*w=8*x+4*y+2*z+1
theorem nonvacuous : success (31/128928) (341/128928) (4030/128928) (9240/128928) := by
  norm_num [success]

end BioProblems.Statements.ReprogrammingPassage
