import Mathlib

/-! PMC9724730 · Data analysis, mono- and bi-exponential fits, Figs. 3–5
두 결합 부위의 결합·해리 및 삼중 복합체의 유효 결합력, 해리 속도가 같거나 진폭이 0인 경계와 농도 효과까지 비교한다. -/
noncomputable section
namespace BioProblems.Statements.AvidityExchangeModes

def hazard (a b r s : ℝ) := (a*r+b*s)/(a+b)
theorem nonvacuous : hazard 1 1 1 3=2 := by norm_num [hazard]

end BioProblems.Statements.AvidityExchangeModes
