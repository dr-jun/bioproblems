import Mathlib

/-! PMC13048877 · Eqs. (1)–(13), Figs. 1–4, WiDr parameters
단일세포의 생존 법칙이 구형 조직의 부피 평균에서도 지수형으로 남는지와 로그 곡선의 굽음 방향을 모든 비음수 선량에서 판정한다. 연속 산소장, 껍질 합, 두 영역, 괴사핵 유무와 순수 지수 경계를 포함한다. -/
noncomputable section
namespace BioProblems.Statements.SpheroidSurvivalCurvature

def survival (p q x t : ℝ) := (1+q*x*t)*Real.exp (-(p+q)*x*t)
def printed (M H P : ℝ) := (H+M*P)/(H+P)
def corrected (M H P : ℝ) := (M*H+P)/(H+P)
def core (a : ℝ) := (1-a)^2*(1+2*a)
theorem nonvacuous : survival 1 1 1 0 = 1 ∧ corrected 3 1 0 = 3 := by
  norm_num [survival, corrected]

end BioProblems.Statements.SpheroidSurvivalCurvature
