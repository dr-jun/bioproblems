import Mathlib

/-!
# Multiexponential Analysis of Epidemic Infection Counts with Observation Errors

Source: https://mathoverflow.net/questions/356682
Seed attribution: Adapted from Left-to-Solve (`mo-356682`, statement authored by @dr-jun, Apache-2.0)
with added non-vacuity witness.
-/

namespace BioProblems.Statements.MultiexpInfectionAnalysis

noncomputable section

open Finset

def mixture (r K w t : ℝ) : ℝ := (1 - w) * Real.exp (r * t) + w * Real.exp (K * t)

def fraction (r K t y : ℝ) : ℝ := (y - Real.exp (r * t)) / (Real.exp (K * t) - Real.exp (r * t))

def leastFraction (t : Finset ℝ) (r K a : ℝ) (lo : ℝ → ℝ) : ℝ :=
  (insert a (t.image (fun s => fraction r K s (lo s)))).max' (insert_nonempty ..)

def observed {ι : Type} (T : Finset ι) (lo hi f : ι → ℝ) : Prop :=
  ∀ t ∈ T, lo t ≤ f t ∧ f t ≤ hi t

def positiveDistinct {n : ℕ} (k a : Fin n → ℝ) : Prop :=
  Function.Injective k ∧ ∀ i, 0 < a i ∧ 0 < k i

def hasLargest {n : ℕ} (q : Fin n → ℝ) (Q : ℝ) : Prop :=
  (∀ i, q i ≤ Q) ∧ ∃ i, q i = Q

/-- Three structural theorems for multiexponential infection-count analysis under deterministic
error bars: non-identifiability of fast hidden rates, exact single-pass two-component feasibility,
and polynomial reparameterization on regular sampling grids. -/
def Target : Prop :=
  (∀ T ε L : ℝ, 0 < T → 0 < ε → ∃ K w : ℝ,
    1 < K ∧ L < K ∧ 0 < w ∧ w < 1 ∧ mixture 1 K w 0 = 1 ∧
    ∀ t ∈ Set.Icc 0 T, |mixture 1 K w t - Real.exp t| ≤ ε) ∧
  (∀ (T : Finset ℝ) (r K a b : ℝ) (lo hi : ℝ → ℝ),
    r < K → (∀ s ∈ T, 0 < s) →
    ((∃ w ∈ Set.Icc a b, observed T lo hi (mixture r K w)) ↔
      leastFraction T r K a lo ≤ b ∧
      ∀ s ∈ T, leastFraction T r K a lo ≤ fraction r K s (hi s))) ∧
  ∀ (n : ℕ) (T : Finset ℕ) (δ Q : ℝ) (lo hi : ℕ → ℝ), 0 < δ →
    ((∃ k a : Fin n → ℝ, positiveDistinct k a ∧ hasLargest (fun i => Real.exp (δ * k i)) Q ∧
        observed T lo hi (fun j => ∑ i, a i * Real.exp ((j : ℝ) * δ * k i))) ↔
      ∃ q a : Fin n → ℝ, Function.Injective q ∧ (∀ i, 0 < a i ∧ 1 < q i) ∧
        hasLargest q Q ∧ observed T lo hi (fun j => ∑ i, a i * q i ^ j))

/-- Non-vacuity witness: unit horizon `T = 1`, tolerance `ε = 1/10`, and mixture `mixture 1 2 (1/2) 0 = 1`. -/
theorem nonvacuous :
    ∃ T ε K w : ℝ, 0 < T ∧ 0 < ε ∧ 1 < K ∧ 0 < w ∧ w < 1 ∧ mixture 1 K w 0 = 1 :=
  ⟨1, 1 / 10, 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [mixture]⟩

end

end BioProblems.Statements.MultiexpInfectionAnalysis
