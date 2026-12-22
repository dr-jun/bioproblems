import Mathlib

namespace BioProblems.Statements.ChromatinRecruitmentCusp

/- 1401.2749 · Model, Eqs. e1–e2 and ma1–ma2, Asymmetry and cusp catastrophe, Figs. 1–2 · https://arxiv.org/abs/1401.2749 -/
noncomputable def poly (a b t : ℝ) := t^3 - a*t^2 + b*t - 1
noncomputable def fx (a b x y : ℝ) := (1+a*x)*(1-x-y)-(1+b*y)*x
noncomputable def cubicSlope (a b t : ℝ) := 3*t^2-2*a*t+b
noncomputable def Vdot (h m : ℝ) := 2*h*(-6*h-9*h^2/2+3*m^2/2)+m*(-3*h*m)

theorem nonvacuous : poly 3 3 1 = 0 ∧ cubicSlope 3 3 1 = 0 ∧
    fx 3 3 (1/3) (1/3) = 0 := by norm_num [poly, cubicSlope, fx]

end BioProblems.Statements.ChromatinRecruitmentCusp
