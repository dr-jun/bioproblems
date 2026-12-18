import Mathlib

namespace BioProblems.Statements.StemnessPeakNormalization

noncomputable section

/- Celora et al., arXiv:2110.10105. eq:P, eq:p_coeff_with_ox, eq:SF3
and the two parameter tables. s is stemness, c is normalized oxygen. -/
def modeRate (p k g s c : ℝ) :=
  p*c^4/(k^4+c^4)*Real.exp (-(s^2/g))
def prolif (s c : ℝ) :=
  modeRate (1/200) (1/20) (1/100) s c +
  modeRate (1/50) (3/10) (1/25) (s-11/20) c
def sensitizer (p m φ : ℝ) := 1+p*(1-φ)/m
def upper : ℝ := (1/200)/(1+(1/20)^4)+(1/50)/(1+(3/10)^4)

theorem nonvacuous : prolif 0 0 = 0 ∧ sensitizer (1/100) (1/50) (1/2) = 5/4 := by
  norm_num [prolif,modeRate,sensitizer]

end

end BioProblems.Statements.StemnessPeakNormalization
