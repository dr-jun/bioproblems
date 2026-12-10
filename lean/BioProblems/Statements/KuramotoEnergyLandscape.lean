import Mathlib

/-!
# BioProblems Statement: Kuramoto Neural Oscillator Potential Energy Landscape
Problem ID: `kuramoto-critical-connectivity-threshold`
Source: Townsend, Stillman & Strogatz (2020), arXiv:1906.10627
License: MIT
-/

namespace BioProblems.Statements.KuramotoEnergyLandscape

/-- Kuramoto potential energy `E(A, θ) = (1/2) * ∑_i ∑_j A i j * (1 - cos (θ j - θ i))`
for a finite network of `n` coupled oscillators with nonnegative symmetric coupling `A`. -/
noncomputable def kuramotoEnergy {n : ℕ} (A : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * (1 - Real.cos (θ j - θ i))

/-- Non-vacuity witness: a 2-neuron unit-coupled network attains energy `0` when
synchronized and strictly positive energy `2` in the anti-phase state `(0, π)`. -/
theorem nonvacuous :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (θ_sync θ_anti : Fin 2 → ℝ),
      (∀ i j, 0 ≤ A i j) ∧
      kuramotoEnergy A θ_sync = 0 ∧
      0 < kuramotoEnergy A θ_anti := by
  let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
  refine ⟨A, fun _ => 0, fun i => if i.val = 0 then 0 else Real.pi, ?_, ?_, ?_⟩
  · intro i j
    dsimp [A]
    split_ifs <;> norm_num
  · unfold kuramotoEnergy
    simp [A]
  · unfold kuramotoEnergy
    simp [Fin.sum_univ_two, A, Real.cos_pi, Real.cos_neg]

/-- Target H1: For every finite nonnegative coupling matrix `A`:
1. `0 ≤ kuramotoEnergy A θ` for all phase vectors `θ`;
2. `kuramotoEnergy A θ = 0` for any globally synchronized state (`∀ i j, θ i = θ j`);
3. Global phase-shift invariance `kuramotoEnergy A (fun i => θ i + c) = kuramotoEnergy A θ`;
4. Any positively coupled out-of-phase pair (`A i₀ j₀ > 0` and `cos (θ j₀ - θ i₀) < 1`)
   forces strictly positive energy `0 < kuramotoEnergy A θ`. -/
def TargetH1 : Prop :=
  ∀ {n : ℕ} (A : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (c : ℝ),
    (∀ i j, 0 ≤ A i j) →
    0 ≤ kuramotoEnergy A θ ∧
    ((∀ i j, θ i = θ j) → kuramotoEnergy A θ = 0) ∧
    kuramotoEnergy A (fun i => θ i + c) = kuramotoEnergy A θ ∧
    ((∃ i₀ j₀, 0 < A i₀ j₀ ∧ Real.cos (θ j₀ - θ i₀) < 1) → 0 < kuramotoEnergy A θ)

end BioProblems.Statements.KuramotoEnergyLandscape
