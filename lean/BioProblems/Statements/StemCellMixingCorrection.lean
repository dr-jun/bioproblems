import Mathlib

/-! PMC3160515 · Methods, cross-circulation Eqs. (1)–(4), Figs. 3–6
두 혈액 부피와 양방향 동일 유량, 순간 혼합 조건에서 세포 수와 농도, 초기값 두 방향, 교환 시간·역산 및 말초 조직별 분포를 다룬다. -/
noncomputable section
namespace BioProblems.Statements.StemCellMixingCorrection

def left (a x y z : ℝ) := a*(x+y)+(x-a*(x+y))*z
def right (a x y z : ℝ) := (1-a)*(x+y)-(x-a*(x+y))*z
theorem nonvacuous : left (1/2) 0 1 (1/2)=1/4 := by norm_num [left]

end BioProblems.Statements.StemCellMixingCorrection
