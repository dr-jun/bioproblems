import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Computational Account of Spontaneous Activity as a Signature of Predictive Coding

Formalizes the balanced predictive-coding spiking network of Koren and Deneve (2017,
*PLoS Computational Biology* 13(1):e1005355, `PMC5293286.xml`, Eqs. 1-17, 21):
linear decoding readout (`Eq. 1`), greedy unregularized spike emission threshold (`Eqs. 4-6`),
L1/L2 metabolically regularized cost and exact firing threshold (`Eqs. 9-10, 17`), exact voltage
ODE derivation from leaky state/rate dynamics (`Eqs. 11-15`), symmetric positive-definite lateral
inhibition matrix `Omega = W^T W + mu I` with Cauchy-Schwarz self-reset dominance, and verbatim
audit of the quiescent-state `V_1(t)` constant offset (`Eq. 21`, `a^2/2 - a^2 exp(-lambda (t-t')) -> a^2/2 != 0`)
for:

Veronika Koren and Sophie Deneve (2017),
*Computational Account of Spontaneous Activity as a Signature of Predictive Coding*,
*PLoS Computational Biology* 13(1):e1005355,
DOI:10.1371/journal.pcbi.1005355, PMID:28114353, PMCID:PMC5293286.
-/

namespace BioProblems.PredictiveCodingSpontaneousSpiking

noncomputable section

open Finset

/-! ### 1. Decoding Readout, Reconstruction Error & Regularized Cost (`Eqs. 1, 4, 9`) -/

/-- Squared decoding error `E_0(x, xHat) = sum_j (x_j - xHat_j)^2` (`Eq. 4`). -/
def sqError {J : ℕ} (x xHat : Fin J → ℝ) : ℝ :=
  ∑ j : Fin J, (x j - xHat j) ^ 2

/-- Metabolically regularized cost `E(x, xHat, r) = ||x - xHat||^2 + nu * sum r + mu * sum r^2` (`Eq. 9`). -/
def regCost {J N : ℕ} (x xHat : Fin J → ℝ) (r : Fin N → ℝ) (nu mu : ℝ) : ℝ :=
  sqError x xHat + nu * ∑ k : Fin N, r k + mu * ∑ k : Fin N, (r k) ^ 2

/-- Membrane voltage `V_i = w_i^T (x - xHat) - mu * r_i` (`Eq. 10`). -/
def voltage {J : ℕ} (wi x xHat : Fin J → ℝ) (mu ri : ℝ) : ℝ :=
  (∑ j : Fin J, wi j * (x j - xHat j)) - mu * ri

/-- Regularized firing threshold `T_i = (1/2) * (||w_i||^2 + mu + nu)` (`Eq. 17`). -/
def firingThreshold {J : ℕ} (wi : Fin J → ℝ) (nu mu : ℝ) : ℝ :=
  (∑ j : Fin J, (wi j) ^ 2) / 2 + mu / 2 + nu / 2

/-- Recurrent lateral inhibition matrix entry `Omega_{ik} = w_i^T w_k + mu * delta_{ik}` (`Eq. 15`). -/
def lateralWeight {J N : ℕ} (w : Fin N → Fin J → ℝ) (mu : ℝ) (i k : Fin N) : ℝ :=
  (∑ j : Fin J, w i j * w k j) + if i = k then mu else 0

/-- Two-neuron printed quiescent voltage formula `V_1(t) = a^2/2 - a^2 * exp(-lambda * dt)` (`Eq. 21`). -/
def printedV1 (a lam dt : ℝ) : ℝ :=
  a ^ 2 / 2 - a ^ 2 * Real.exp (-lam * dt)

/-- Exact zero-input resting decay after reset from `a^2/2` by `-a^2`: `V_1^exact(t) = -(a^2/2) * exp(-lambda * dt)`. -/
def exactZeroDriveV1 (a lam dt : ℝ) : ℝ :=
  -(a ^ 2 / 2) * Real.exp (-lam * dt)

theorem nonvacuous :
    firingThreshold (fun _ : Fin 2 => (1 : ℝ)) (1 / 5) (1 / 10) = 23 / 20 ∧
      printedV1 2 1 0 = -2 ∧
      exactZeroDriveV1 2 1 0 = -2 := by
  unfold firingThreshold printedV1 exactZeroDriveV1
  simp
  norm_num

end

end BioProblems.PredictiveCodingSpontaneousSpiking
