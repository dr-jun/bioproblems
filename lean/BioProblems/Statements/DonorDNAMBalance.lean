import Mathlib

namespace BioProblems.Statements.DonorDNAMBalance

noncomputable section

/-! Goshima et al., PMC7010286, (1)–(2). u is the input λ times the gamma
density in the first equation. We need only integrability of this forcing.
A and B stand for accumulated donor concentrations, excluding recipient x₃. -/
open MeasureTheory

def share (A B : ℝ) := 100*A/(A+B)

def TargetBalance : Prop :=
  ∀ (x u : ℝ → ℝ) (μ T : ℝ), 0 < μ →
    IntervalIntegrable u volume 0 T → IntervalIntegrable x volume 0 T →
    (∀ s ∈ Set.uIcc 0 T, HasDerivAt x (u s - μ*x s) s) →
    (∫ s in (0:ℝ)..T, u s) = x T - x 0 + μ*(∫ s in (0:ℝ)..T, x s) ∧
    ((∫ s in (0:ℝ)..T, u s) = μ*(∫ s in (0:ℝ)..T, x s) ↔ x T = x 0)

def TargetChange : Prop :=
  ∀ (A B : ℝ → ℝ) (t a b : ℝ), 0 < A t → 0 < B t →
    HasDerivAt A a t → HasDerivAt B b t →
    0 < share (A t) (B t) ∧ share (A t) (B t) < 100 ∧
    HasDerivAt (fun s => share (A s) (B s)) (100*(a*B t-b*A t)/(A t+B t)^2) t ∧
    (0 < deriv (fun s => share (A s) (B s)) t ↔ b*A t < a*B t)

theorem nonvacuous :
    share 1 3 = 25 ∧ share 2 6 = 25 ∧ share 2 4 > 25 := by norm_num [share]

end

end BioProblems.Statements.DonorDNAMBalance
