import Mathlib

namespace BioProblems.Statements.WhiteCellRatioBarrier

noncomputable section

/-! Knauer, Stiehl & Marciniak-Czochra, arXiv:1812.02017.
M1*–M3*, proof of uniform boundedness. Write q=1/(1+k z),
r=x/y, s=y/z. p denotes the *rescaled* second division rate.
The following are pointwise drift bounds for positive compartments. -/

def dx (a q x : ℝ) := (2*a*q-1)*x
def dy (a b p q x y : ℝ) := (2*b*q-1)*p*y + 2*(1-a*q)*x
def dz (b p d q y z : ℝ) := 2*(1-b*q)*p*y - d*z
def dr (a b p q r : ℝ) :=
  ((2*a*q-1) - (2*b*q-1)*p - 2*(1-a*q)*r)*r
def ds (a b p d q r s : ℝ) :=
  ((2*b*q-1)*p + d + 2*(1-a*q)*r - 2*(1-b*q)*p*s)*s

def B₁ (a p : ℝ) := (1+p)/(2*(1-a))
def original (a b p d : ℝ) := (p+d+2*B₁ a p)/(2*(1-b))
def barrier (b p d M : ℝ) := (p+d+2*M)/(2*(1-b)*p)

def TargetBarrier : Prop :=
  ∀ a b p d q r s M : ℝ, 0 < a → 0 < b → b < 1 → 0 < p →
    0 < q → q ≤ 1 → 0 < r → r ≤ M → 0 < s → barrier b p d M ≤ s →
      ds a b p d q r s < 0

theorem nonvacuous :
    B₁ (3/4) (1/5) = 12/5 ∧ original (3/4) (1/2) (1/5) 1 = 6 ∧
    barrier (1/2) (1/5) 1 (12/5) = 30 := by
  norm_num [original, B₁, barrier]

end

end BioProblems.Statements.WhiteCellRatioBarrier
