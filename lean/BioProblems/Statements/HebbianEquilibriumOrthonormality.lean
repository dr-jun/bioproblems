import Mathlib

/-!
# Equilibrium Filter Orthonormality in Hebbian/Anti-Hebbian Neural Subspace Networks

Source: https://doi.org/10.1162/neco.a.1524 (Lipshutz & Lipshutz, Neural Computation; arXiv:2601.13170)
Seed attribution: Reduction H1 adapted from Left-to-Solve (`aist-hebbian-antihebbian-global-stability`
reduction R1 credited to @pix3l-p33p3r, Apache-2.0); equilibrium algebra proof authored by @dr-jun.
-/

namespace BioProblems.Statements.HebbianEquilibriumOrthonormality

open Matrix

/-- Feedforward Hebbian weight vector field `rhsW(A, W, M) = M⁻¹ W A - W`. -/
noncomputable def rhsW {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  M⁻¹ * W * A - W

/-- Lateral anti-Hebbian weight vector field `rhsM(τ, A, W, M) = τ⁻¹ • (M⁻¹ W A Wᵀ M⁻¹ - M)`. -/
noncomputable def rhsM {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)

/-- Step H1 (Equilibrium algebra): at every positive-definite equilibrium `(W, M)` with `τ ≠ 0`,
the cortical subspace filters `F = M⁻¹ W` have orthonormal rows `F Fᵀ = I_k`. -/
def Target : Prop :=
  ∀ (k n : ℕ) (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ),
    τ ≠ 0 → M.PosDef → rhsW A W M = 0 → rhsM τ A W M = 0 →
      (M⁻¹ * W) * (M⁻¹ * W)ᵀ = 1

/-- Non-vacuity witness: `k = n = 1`, `τ = 1`, `A = W = M = 1`. -/
theorem nonvacuous :
    ∃ (τ : ℝ) (A W M : Matrix (Fin 1) (Fin 1) ℝ),
      τ ≠ 0 ∧ M.PosDef ∧ rhsW A W M = 0 ∧ rhsM τ A W M = 0 :=
  ⟨1, 1, 1, 1, one_ne_zero, Matrix.PosDef.one,
    by simp [rhsW], by simp [rhsM]⟩

end BioProblems.Statements.HebbianEquilibriumOrthonormality
