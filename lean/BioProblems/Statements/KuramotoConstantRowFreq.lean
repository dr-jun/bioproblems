import Mathlib

/-!
# Synchronization Frequency & Phase-Locking Threshold of Constant-Row Kuramoto Oscillators

Source: https://mathoverflow.net/questions/69752
Seed attribution: Adapted from Left-to-Solve (`mo-69752`, statement authored by @dr-jun, Apache-2.0)
with added non-vacuity witness.
-/

namespace BioProblems.Statements.KuramotoConstantRowFreq

open Filter Topology

/-- A differentiable trajectory solving the constant-row Kuramoto neural/biological oscillator system. -/
def IsKuramotoSol {n : ℕ} (c : Fin n → ℝ) (ω₀ K₀ : ℝ) (θ : Fin n → ℝ → ℝ) : Prop :=
  ∀ i t, HasDerivAt (θ i) (c i * (ω₀ + K₀ * ∑ j, Real.sin (θ j t - θ i t))) t

/-- Exact reciprocal-rate balance, strict harmonic-vs-arithmetic mean bound, and sharp
two-oscillator phase-locking threshold. -/
def Target : Prop :=
  (∀ (n : ℕ) (c : Fin n → ℝ) (ω₀ K₀ Ω : ℝ) (θ : Fin n → ℝ → ℝ),
    (∀ i, c i ≠ 0) →
    IsKuramotoSol c ω₀ K₀ θ →
    (∀ i, Tendsto (deriv (θ i)) atTop (𝓝 Ω)) →
    Ω * (∑ i, (c i)⁻¹) = (n : ℝ) * ω₀ ∧
      (0 < ω₀ → (∀ i, 0 < c i) →
        (n : ℝ) * Ω ≤ ∑ i, c i * ω₀ ∧
          ((∃ i j, c i ≠ c j) → (n : ℝ) * Ω < ∑ i, c i * ω₀))) ∧
  (∀ c₁ c₂ ω₀ K₀ : ℝ, 0 < c₁ → 0 < c₂ →
    ((∃ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
      IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ ∧ ∀ i t, HasDerivAt (θ i) Ω t) ↔
      |ω₀ * (c₂ - c₁)| ≤ |K₀| * (c₁ + c₂)) ∧
    (∀ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
      IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ → (∀ i t, HasDerivAt (θ i) Ω t) →
      Ω = 2 * c₁ * c₂ * ω₀ / (c₁ + c₂)))

/-- Non-vacuity witness: two identical oscillators `c₁ = c₂ = 1`, `ω₀ = 1`, `K₀ = 1`, `θ_i(t) = t`. -/
theorem nonvacuous :
    ∃ (c₁ c₂ ω₀ K₀ Ω : ℝ) (θ : Fin 2 → ℝ → ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ ∧ ∀ i t, HasDerivAt (θ i) Ω t :=
  ⟨1, 1, 1, 1, 1, fun _ t => t, by norm_num, by norm_num,
    fun i t => by
      fin_cases i <;> simpa [Fin.sum_univ_two] using hasDerivAt_id' t,
    fun _ t => hasDerivAt_id' t⟩

end BioProblems.Statements.KuramotoConstantRowFreq
