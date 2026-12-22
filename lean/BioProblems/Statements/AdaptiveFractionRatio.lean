import Mathlib

/-! PMC13669425 · Eqs. (1)–(4), daily anatomy, 22 patients and 299 fractions, Fig. 3
총 물리선량 고정, 짝수·홀수 분할, 종양과 직장의 α/β=3 및 매일 다른 해부학적 계수를 유지한다. 환자별 실제 이득과 사후 최적 배정 가능성을 분리한다. -/
noncomputable section
namespace BioProblems.Statements.AdaptiveFractionRatio

def dose (a x : ℝ) := a*x*(3+a*x)
theorem nonvacuous : dose (1/5) (9/2)+dose (4/5) (3/2) <
    dose (4/5) (9/2)+dose (1/5) (3/2) := by norm_num [dose]

end BioProblems.Statements.AdaptiveFractionRatio
