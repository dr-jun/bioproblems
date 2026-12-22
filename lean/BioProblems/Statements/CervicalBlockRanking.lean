import Mathlib

/-! PMC5885420 · Eqs. (1)–(2), Tables 1, 3 and 4, Discussion
15명 × 19개 계획, 승인과 폐 지표의 총점, 30점 초과 선별, 표적 선량 일치성·균질성, 척수 선량과 시간, 유의성에 근거해 8 cm 방향성 차폐의 적합성을 평가한다. -/
noncomputable section
namespace BioProblems.Statements.CervicalBlockRanking

def lungScore (a b c v n : ℕ) :=
  n + ([550,440,385,330,275].filter (a ≤ ·)).length +
  ([370,296,259,222,185].filter (b ≤ ·)).length +
  ([250,200,175,150,125].filter (c ≤ ·)).length +
  ([1500,1800,1950,2100,2250].filter (· ≤ v)).length
theorem nonvacuous : lungScore 480 394 160 1747 15 = 20 := by decide

end BioProblems.Statements.CervicalBlockRanking
