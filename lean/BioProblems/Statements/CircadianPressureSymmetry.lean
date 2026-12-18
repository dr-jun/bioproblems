import Mathlib

namespace BioProblems.Statements.CircadianPressureSymmetry

noncomputable section

/- PMC9704759, Eqs. 4–7, 14–15. b=F/Vd, u=Xa Ka(t), e=Ke(t).
Both pressure equations use the same Hill factor. -/
def pk (b u e c : ℝ) := b*u - e*c
def hill (c k n : ℝ) := c^n/(k^n + c^n)
def bp (m i c k n o p : ℝ) := m*(1-i*hill c k n)-o*p
def singleConst (N : ℝ) := -(N/2)*Real.log (2*Real.pi)
def printedLL (N rest : ℝ) := singleConst N + rest
def jointLL (k N rest : ℝ) := k * singleConst N + rest

theorem nonvacuous : pk 2 3 1 2 = 4 ∧ hill 2 2 1 = 1/2 := by
  norm_num [pk,hill]

end

end BioProblems.Statements.CircadianPressureSymmetry
