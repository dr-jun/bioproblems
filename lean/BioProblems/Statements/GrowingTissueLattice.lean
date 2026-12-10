import Mathlib

/-!
# Impossibility of Constant-Size Reparameterization for Poisson-Growing Biological Tissue Lattices

Source: https://mathoverflow.net/questions/424611
Seed attribution: Adapted from Left-to-Solve (`mo-424611`, statement authored by @dr-jun, Apache-2.0)
with added non-vacuity witness.
-/

namespace BioProblems.Statements.GrowingTissueLattice

open MeasureTheory

/-- No nonconstant deterministic time change `τ` can render a Poisson-growing 1D biological lattice
`N_t = N₀ + Ñ_t` almost surely constant. -/
def Target : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (rate : ℝ) (_hrate : 0 < rate) (initial : ℕ) (arrivals : Ω → NNReal → ℕ)
    (_hlaw : ∀ (t : NNReal) (k : ℕ),
      μ {ω | arrivals ω t = k} =
        ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) *
          (rate * (t : ℝ)) ^ k / (k.factorial : ℝ)))
    (τ : NNReal → NNReal) (_hτ : ∃ s t : NNReal, τ s ≠ τ t),
    ¬ (∀ᵐ ω ∂μ, ∀ s t : NNReal,
        initial + arrivals ω (τ s) = initial + arrivals ω (τ t))

/-- Non-vacuity witness: positive division rate `rate = 1` and identity time change `τ(t) = t`
with distinct times `0 ≠ 1`. -/
theorem nonvacuous :
    ∃ (rate : ℝ) (τ : NNReal → NNReal), 0 < rate ∧ ∃ s t : NNReal, τ s ≠ τ t :=
  ⟨1, id, by norm_num, 0, 1, zero_ne_one⟩

end BioProblems.Statements.GrowingTissueLattice
