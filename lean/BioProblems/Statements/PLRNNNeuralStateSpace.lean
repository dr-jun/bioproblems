import Mathlib

/-!
# Piecewise-Linear Recurrent Neural Networks (PLRNN) for Cortical State-Space Dynamics

Source: Durstewitz D (2017),
*A state space approach for piecewise-linear recurrent neural networks for identifying
computational dynamics from neural measurements*, PLoS Computational Biology 13(6):e1005542
(`DOI: 10.1371/journal.pcbi.1005542`, `PMID: 28574992`, `PMC5456035`).

We formalize the discrete-time Piecewise-Linear Recurrent Neural Network (PLRNN) state-space
dynamics (Eqs. 1–2):
`z_t = A z_{t-1} + W max(0, z_{t-1} - θ)`
where `A = diag(a₁, ..., a_M)` encodes individual membrane autoregression constants,
`W` is the off-diagonal synaptic connectivity matrix, and `θ` is the vector of firing thresholds:
1. **Exact Region-Indexed Fixed-Point Theorem** (`TargetRegionFixedPointCharacterization`, Eq. 2):
   For any latent dimension `M` and inactive-unit mask `Ω ⊆ Fin M`, an `Ω`-consistent state `z*`
   (`z*_m ≤ θ_m` for `m ∈ Ω`, `z*_m > θ_m` for `m ∉ Ω`) is a fixed point of the autonomous PLRNN
   if and only if `(A + W_Ω - I) z* = W_Ω θ`, and whenever `A + W_Ω - I` is invertible,
   region `Ω` contains at most one fixed point (bounding the total number of isolated fixed
   points across the state space by `2^M`).
2. **Global `ℓ_∞` Contraction & Monostability Criterion** (`TargetGlobalContractionAttractor`):
   Because the thresholded ReLU `φ(z) = max(0, z - θ)` is `1`-Lipschitz componentwise,
   the PLRNN map is `ℓ_∞`-Lipschitz with constant `L = max_i (|a_i| + ∑_j |W_{ij}|)`, and
   whenever `L < 1` the entire `2^M`-region network admits at most one fixed point.
3. **2-Neuron Mutual-Inhibition Working-Memory Multistability & Jury Stability**
   (`TargetTwoNeuronMultistabilityAndJury`): In the canonical 2-neuron PLRNN with negative
   firing thresholds `θ₁, θ₂ < 0` (tonic excitatory drive), membrane decay `|a₁|, |a₂| < 1`,
   and sufficiently strong mutual inhibition `w₁₂, w₂₁ < 0`, two strictly distinct locally
   asymptotically stable (Jury-stable) fixed points `z^(1,0)` and `z^(0,1)` coexist across
   separate linear subregions, separated by an unstable active saddle fixed point `z^(1,1)` —
   rigorously establishing multistable cortical memory impossible in any invertible linear
   state-space model.
-/

namespace BioProblems.Statements.PLRNNNeuralStateSpace

/-- Componentwise thresholded ReLU activation `φ(z)_i = max(0, z_i - θ_i)` (Eq. 1). -/
def reluThresh {M : ℕ} (θ z : Fin M → ℝ) (i : Fin M) : ℝ :=
  max 0 (z i - θ i)

/-- Deterministic autonomous PLRNN update `F(z) = diag(A) z + W max(0, z - θ)` (Eq. 1). -/
def plrnnStep {M : ℕ} (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ z : Fin M → ℝ) :
    Fin M → ℝ :=
  fun i => A i * z i + ∑ j : Fin M, W i j * reluThresh θ z j

/-- Region consistency: units in `Ω` are subthreshold (`z_i ≤ θ_i`) and units outside `Ω`
are active (`z_i > θ_i`) (Eq. 2). -/
def ConsistentMask {M : ℕ} (θ : Fin M → ℝ) (Ω : Finset (Fin M)) (z : Fin M → ℝ) : Prop :=
  (∀ i ∈ Ω, z i ≤ θ i) ∧ (∀ i ∉ Ω, θ i < z i)

/-- Column-masked synaptic weight matrix `W_Ω` obtained by zeroing columns `j ∈ Ω` (Eq. 2). -/
def maskedMatrix {M : ℕ} (W : Matrix (Fin M) (Fin M) ℝ) (Ω : Finset (Fin M)) :
    Matrix (Fin M) (Fin M) ℝ :=
  fun i j => if j ∈ Ω then 0 else W i j

/-- Regional linear fixed-point operator `A + W_Ω - I` (Eq. 2). -/
def regionSystemMatrix {M : ℕ} (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ)
    (Ω : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal A + maskedMatrix W Ω - 1

/-- Standard 2D discrete-time Jury / Schur–Cohn asymptotic stability criterion for
`λ^2 - tr * λ + det = 0` (`|tr| < 1 + det` and `det < 1`). -/
def IsJuryStable2 (tr det : ℝ) : Prop :=
  |tr| < 1 + det ∧ det < 1

/-- 2-neuron PLRNN update rule (`W` off-diagonal with weights `w12, w21`). -/
def plrnn2 (a1 a2 w12 w21 θ1 θ2 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (a1 * z.1 + w12 * max 0 (z.2 - θ2), a2 * z.2 + w21 * max 0 (z.1 - θ1))

/-- Target 1: Exact region-indexed linear fixed-point equation `(A + W_Ω - I) z* = W_Ω θ`
and per-region uniqueness under invertibility (Eq. 2). -/
def TargetRegionFixedPointCharacterization : Prop :=
  (∀ (M : ℕ) (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ : Fin M → ℝ)
      (Ω : Finset (Fin M)) (z : Fin M → ℝ),
    ConsistentMask θ Ω z →
    (plrnnStep A W θ z = z ↔
      (regionSystemMatrix A W Ω).mulVec z = (maskedMatrix W Ω).mulVec θ)) ∧
  (∀ (M : ℕ) (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ : Fin M → ℝ)
      (Ω : Finset (Fin M)) (z1 z2 : Fin M → ℝ),
    IsUnit (regionSystemMatrix A W Ω).det →
    ConsistentMask θ Ω z1 → ConsistentMask θ Ω z2 →
    plrnnStep A W θ z1 = z1 → plrnnStep A W θ z2 = z2 →
    z1 = z2)

/-- Target 2: Componentwise 1-Lipschitz ReLU, global `ℓ_∞`-Lipschitz bound, and global
fixed-point uniqueness whenever `max_i (|A_i| + ∑_j |W_{ij}|) < 1`. -/
def TargetGlobalContractionAttractor : Prop :=
  (∀ u v t : ℝ, |max 0 (u - t) - max 0 (v - t)| ≤ |u - v|) ∧
  (∀ (M : ℕ) (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ z1 z2 : Fin M → ℝ) (L D : ℝ),
    0 ≤ D →
    (∀ i, |A i| + ∑ j : Fin M, |W i j| ≤ L) →
    (∀ j, |z1 j - z2 j| ≤ D) →
    (∀ i, |plrnnStep A W θ z1 i - plrnnStep A W θ z2 i| ≤ L * D)) ∧
  (∀ (M : ℕ) (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ z1 z2 : Fin M → ℝ) (L : ℝ),
    L < 1 →
    (∀ i, |A i| + ∑ j : Fin M, |W i j| ≤ L) →
    plrnnStep A W θ z1 = z1 → plrnnStep A W θ z2 = z2 →
    z1 = z2)

/-- Target 3: Exact Jury-stability characterization for real eigenvalues and 2-neuron
mutual-inhibition working-memory bistability (two coexisting Jury-stable attractors
plus an unstable active saddle fixed point). -/
def TargetTwoNeuronMultistabilityAndJury : Prop :=
  (∀ tr det lam : ℝ, IsJuryStable2 tr det → lam ^ 2 - tr * lam + det = 0 → |lam| < 1) ∧
  (∀ a1 a2 w12 w21 θ1 θ2 : ℝ,
    |a1| < 1 → |a2| < 1 →
    θ1 < 0 → θ2 < 0 →
    w12 < 0 → w21 < 0 →
    (1 - a2) * (-θ2) < w21 * θ1 →
    (1 - a1) * (-θ1) < w12 * θ2 →
    let z10 : ℝ × ℝ := (0, -w21 * θ1 / (1 - a2))
    let z01 : ℝ × ℝ := (-w12 * θ2 / (1 - a1), 0)
    let Δ := (1 - a1) * (1 - a2) - w12 * w21
    let z11 : ℝ × ℝ := ((-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) / Δ,
                        (-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) / Δ)
    z10 ≠ z01 ∧
    plrnn2 a1 a2 w12 w21 θ1 θ2 z10 = z10 ∧
    plrnn2 a1 a2 w12 w21 θ1 θ2 z01 = z01 ∧
    IsJuryStable2 (a1 + a2) (a1 * a2) ∧
    Δ < 0 ∧
    z11.1 > θ1 ∧ z11.2 > θ2 ∧
    plrnn2 a1 a2 w12 w21 θ1 θ2 z11 = z11 ∧
    ¬ IsJuryStable2 (a1 + a2) (a1 * a2 - w12 * w21))

/-- Non-vacuity witness: symmetric 2-neuron mutual-inhibition cortical working-memory circuit
(`a₁ = a₂ = 1/2`, `w₁₂ = w₂₁ = -1`, `θ₁ = θ₂ = -1`) with coexisting stable attractors
`(0, -2)` and `(-2, 0)` and unstable saddle `(-2/3, -2/3)`. -/
theorem nonvacuous :
    plrnn2 (1 / 2) (1 / 2) (-1) (-1) (-1) (-1) (0, -2) = (0, -2) ∧
    plrnn2 (1 / 2) (1 / 2) (-1) (-1) (-1) (-1) (-2, 0) = (-2, 0) ∧
    plrnn2 (1 / 2) (1 / 2) (-1) (-1) (-1) (-1) (-2 / 3, -2 / 3) = (-2 / 3, -2 / 3) := by
  unfold plrnn2
  norm_num

end BioProblems.Statements.PLRNNNeuralStateSpace
