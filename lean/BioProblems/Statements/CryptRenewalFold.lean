import Mathlib

namespace BioProblems.Statements.CryptRenewalFold

noncomputable section

/-! d'Onofrio & Tomlinson, arXiv:1309.3332, ModNonl, bife and
"Excess self-renewal". The printed piecewise example duplicates the low
condition. Use y>y₂ for the high branch. Here t₀=t₁, y₁=0, y₂=3,
β₃(y)=min(1/4+y/8,5/8) on y≥0. This is a constructed specialization. -/
open Real

def supply (k : ℝ) (β : ℝ → ℝ) (y : ℝ) := y*(1-k*β y)
def step (u y : ℝ) := min (1/2+y/4) (5/4)*y + u

def TargetFold : Prop :=
  ∀ u y : ℝ, 0 < u → 0 ≤ y →
    (step u y = y ↔ 0 < y ∧ y < 2 ∧ (y-1)^2 = 1-4*u)

def TargetCount : Prop :=
  ∀ u : ℝ, 0 < u →
    (u < 1/4 → ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ b < 2 ∧
      ∀ y : ℝ, 0 ≤ y → (step u y = y ↔ y = a ∨ y = b)) ∧
    (u = 1/4 → ∀ y : ℝ, 0 ≤ y → (step u y = y ↔ y = 1)) ∧
    (1/4 < u → ∀ y : ℝ, 0 ≤ y → y < step u y)

theorem nonvacuous :
    step (3/16) (1/2) = 1/2 ∧ step (3/16) (3/2) = 3/2 ∧ step (1/4) 1 = 1 := by
  norm_num [step]

end

end BioProblems.Statements.CryptRenewalFold
