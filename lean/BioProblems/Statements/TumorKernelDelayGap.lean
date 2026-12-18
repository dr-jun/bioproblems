import Mathlib

namespace BioProblems.Statements.TumorKernelDelayGap

noncomputable section

/-! Mircea et al., arXiv:math/0610656, (8)–(12), Proposition 1(iii).
A=a₁ b₁ x₀, B=b₃, C=a₂ b₂ x₀, q=b₁ x₀, s=τ₁, t=τ₂.
Only the spectrum of the two discrete delays is at issue. -/

def delta (A B C q s t : ℝ) (z : ℂ) : ℂ :=
  z^2+B*z-C+A*Complex.exp (-(z*s))-q*z*Complex.exp (-(z*t))

def TargetGap : Prop :=
  ∀ A B C q s t : ℝ, 0 < C → C < A → 0 < q → 0 ≤ s → 0 ≤ t →
    A*s < B-q → ∀ z : ℂ, 0 ≤ z.re → delta A B C q s t z ≠ 0

def oldBound (A B q s t : ℝ) : Prop := 0 ≤ s+t ∧ s+t < (B+q)/A

theorem nonvacuous : 0 < (10:ℝ) ∧ (10:ℝ) < 11 ∧
    (11:ℝ)*(1/22) < 4-3 ∧ oldBound 11 4 3 (1/22) 0 := by norm_num [oldBound]

end

end BioProblems.Statements.TumorKernelDelayGap
