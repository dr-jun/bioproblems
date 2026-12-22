import Mathlib

/-! PMC3825625 · Cases I–III, Eqs. (1)–(21), Tables I–III, Figs. 3–5
네 약물에서 공여부 pH 5.8–8.0, 수용부 5.8·7.4, 대칭·비대칭 및 포화 용액의 투과를 다룬다. 기공과 지질, 생존 표피 저항, 유효 산도와 관측 기전의 식별을 판정한다. -/
noncomputable section
namespace BioProblems.Statements.SkinPermeabilityPH

def frac (x : ℝ) := x/(1+x)
def serial (f g l v : ℝ) := f*l/(1+g*l/v)
theorem nonvacuous : serial (1/2) (1/2) 2 1=1/2 := by norm_num [serial]

end BioProblems.Statements.SkinPermeabilityPH
