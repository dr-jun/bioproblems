import Mathlib

/-! PMC12370192 · Fig. 2, S1 Text §§1.5–1.9, (21)–(38) and (47)
균질·이질 항원 발현과 기질 모집, 세포 내 약물량 및 사멸 대기 세 단계, 동일 시점의 전체 종양 부피와 장기 재성장을 구별해 우월성의 조건을 묻는다. -/
noncomputable section
namespace BioProblems.Statements.StromalRecruitmentBalance

def balance (g x y k a b : ℝ) := g*(x+y)-k*(a+b)
theorem nonvacuous : balance 1 1 1 1 2 1 < 0 := by norm_num [balance]

end BioProblems.Statements.StromalRecruitmentBalance
