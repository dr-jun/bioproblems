import Mathlib

namespace BioProblems.Statements.ThermalImmuneJacobian

noncomputable section

/-! Barrera-León et al., PMC12749650, (1)–(10). As in the parameter list,
γ=1. Read g in the nullclines as η, the denominator constant in (1).
s=σ, r=ρ, e=η, m=μ, d=δ. The witness is constructed, not a fitted value. -/

def F (s r e m d x y : ℝ) := s+r*x*y/(e+y)-m*x*y-d*x
def G (a b x y : ℝ) := a*y*(1-b*y)-x*y
def L (s r e m d x : ℝ) := s+x*(r-d-m*e)
def disc (s r e m d x : ℝ) := (L s r e m d x)^2 - 4*m*x*e*(d*x-s)
def printedDisc (s r e m d x : ℝ) := (L s r e m d x)^2 + 4*m*x*(d*x-s)
def j11 (r e m d y : ℝ) := -d+r*y/(e+y)-m*y
def printedJ (r e m d x y : ℝ) := j11 r e m d y - r*e*x*y/(e+y)^2

def TargetNullcline : Prop :=
  ∀ s r e m d x y : ℝ, 0 < e → 0 < m → 0 < x → 0 ≤ y →
  (F s r e m d x y = 0 ↔ (2*m*x*y-L s r e m d x)^2 = disc s r e m d x) ∧
  (printedDisc s r e m d x = disc s r e m d x ↔ d*x = s)

def TargetJac : Prop :=
  ∀ s r e m d x y : ℝ, 0 < r → 0 < e → 0 < x → 0 < y →
  HasDerivAt (fun X => F s r e m d X y) (j11 r e m d y) x ∧
  printedJ r e m d x y < j11 r e m d y ∧
  (F s r e m d x y = 0 → j11 r e m d y = -s/x)

theorem nonvacuous : F 1 6 2 1 2 1 1 = 0 ∧ G 2 (1/2) 1 1 = 0 := by norm_num [F,G]

end

end BioProblems.Statements.ThermalImmuneJacobian
