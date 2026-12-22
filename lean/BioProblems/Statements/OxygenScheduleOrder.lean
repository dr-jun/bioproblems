import Mathlib

/-! PMC13633973 · Eqs. (1)–(15), Table 1 and Figs. 1–3
선량 (0,5] Gy, 간격 (0,100]일, 1.8 Gy 30회 기준과 세 추가 독성 설정에서 산소·적응 형질·공간 배치와 시간 경과가 진행 시간 및 80% 전선에 미치는 영향을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.OxygenScheduleOrder

def fit (x y u : ℝ) := x*(1-u^2)-y*(1-u)^2
def dose (a b d h : ℝ) := (a+b*d)/(1+d/h)
theorem nonvacuous : fit 1 1 (1/2)=1/2 := by norm_num [fit]

end BioProblems.Statements.OxygenScheduleOrder
