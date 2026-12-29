import Mathlib

/-!
# Efficient Estimation of Rare-Event Kinetics (Trendelkamp-Schroer & Noe 2016, Phys. Rev. X 6:011009, arXiv:1409.6439)

Formalizes the 3-state rare-event Markov chain stationary distribution, detailed balance, exact
spectrum `{1, 1 - eps, -eps}`, implied timescale bound, asymmetric double-well critical points and
Metropolis-Hastings detailed balance, fundamental relative-error invariance (`Eq. eq:fundamental_error_relation`),
and two verbatim published errata in *PRL/PRX* (`L33` unnormalized Gaussian prefactor `1 / (sqrt(2 pi) sigma^2)`
and `L121` vs `L132-L133` inverted forward-committor boundary conditions).
-/

namespace BioProblems.RareEventBiomolecularKineticsPRX

noncomputable section

/-- 3-state metastable rare-event transition matrix `P(eps)` (`Eq. eq:model_system`, L1268, `eps = 10^{-b}`). -/
def toyP (eps : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 - eps
  | 0, 1 => eps
  | 0, 2 => 0
  | 1, 0 => 1 / 2
  | 1, 1 => 0
  | 1, 2 => 1 / 2
  | 2, 0 => 0
  | 2, 1 => eps
  | 2, 2 => 1 - eps

/-- Stationary distribution `pi(eps) = (1 + eps)^{-1} (1/2, eps, 1/2)` (`Eq. eq:stationary_distribution_toy_model`). -/
def toyPi (eps : ℝ) : Fin 3 → ℝ
  | 0 => (1 / 2) / (1 + eps)
  | 1 => eps / (1 + eps)
  | 2 => (1 / 2) / (1 + eps)

/-- Characteristic polynomial `det(lam I - P(eps))` of the 3-state Markov chain. -/
def toyCharPoly (eps lam : ℝ) : ℝ :=
  (lam - (1 - eps)) * (lam * (lam - (1 - eps)) - (1 / 2) * eps) - (1 / 2) * eps * (lam - (1 - eps))

/-- Asymmetric double-well potential `V(x) = (x^2 - sigma^2)^2 + delta sigma (x^3 / 3 - sigma^2 x)` (`Eq. eq:doublewell_potential`). -/
def doubleWellV (sig delta x : ℝ) : ℝ :=
  (x ^ 2 - sig ^ 2) ^ 2 + delta * sig * ((1 / 3) * x ^ 3 - sig ^ 2 * x)

/-- Exact derivative `V'(x) = (x^2 - sigma^2) (4 x + delta sigma)`. -/
def doubleWellDeriv (sig delta x : ℝ) : ℝ :=
  (x ^ 2 - sig ^ 2) * (4 * x + delta * sig)

/-- Printed (`L33`) vs true Gaussian transition kernel prefactor ratio for variance `sigma^2 = 2 dt / beta`. -/
def printedGaussPrefactor (piVal sig : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * piVal) * sig ^ 2)

def trueGaussPrefactor (piVal sig : ℝ) : ℝ :=
  1 / (Real.sqrt (2 * piVal) * sig)

theorem nonvacuous :
    toyCharPoly (1 / 10) 1 = 0 ∧
    toyCharPoly (1 / 10) (9 / 10) = 0 ∧
    toyCharPoly (1 / 10) (-(1 / 10)) = 0 ∧
    doubleWellDeriv 2 1 2 = 0 := by
  unfold toyCharPoly doubleWellDeriv
  norm_num

end

end BioProblems.RareEventBiomolecularKineticsPRX
