import Mathlib

/-! PMC10205748 · Eqs. (1)–(4), Fig. 2, Supplementary Theorems 1.1–1.4, Eqs. (12)–(19)
r,K 양수, c>1, 양의 일정한 약효와 비음수 초기량에서 감수성 세포 우세를 유지하고 허용량 미만으로 억제할 수 있는 범위의 존재와 양 끝을 판정한다. 초기 조성에 따른 흡인영역, 순수 집단, 허용량과 최대 효과 제한을 포함한다. 고정 종점 최적제어와 환자별 추정은 식 (4)의 존재 주장과 구분한다. -/
noncomputable section
namespace BioProblems.Statements.MelanomaWindowBarrier

/-- x=S/K, y=R/K, time scaled by r, d=δ/r, h=Ktol/K. -/
def fx (d x y : ℝ) := x*(1-d-x-y)
def fy (c x y : ℝ) := y*(1-c*x-y)
def window (c h d : ℝ) := 0<d ∧ 1-h<d ∧ d<1-1/c
theorem nonvacuous : window 2 (4/5) (1/4) ∧ fx (1/4) (3/4) 0 = 0 ∧
    fy 2 (3/4) 0 = 0 := by norm_num [window, fx,fy]

end BioProblems.Statements.MelanomaWindowBarrier
