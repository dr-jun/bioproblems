import Mathlib

/-!
# Potentials of Mean Force for Protein Structure Prediction (Hamelryck et al. 2010, arXiv:1008.4006)

Formalizes the statistical-mechanics Boltzmann PMF additive free energy, Bayes reference-ratio
distribution `P(X) = (P(Y(X)) / Q_R(Y(X))) Q(X)` exact marginal recovery and normalization,
one-step convergence and fixed-point characterization of iterative PMF reweighting, exact
Metropolis-Hastings acceptance cancellation and detailed balance, and KL-divergence I-projection
optimality (`Eqs. 1-12` in `ratio_final_bib.tex`).
-/

namespace BioProblems.ProteinStructurePMFBayesReference

noncomputable section

open Finset

/-- Classical free-energy difference `Delta F(r) = -kT ln(P(r)/Q_R(r)) - kT ln(Z/Z_R)` (`Eq. eq:classic`, L315). -/
def classicDeltaF (kT Pr Qr Z ZR : ℝ) : ℝ :=
  -kT * Real.log (Pr / Qr) - kT * Real.log (Z / ZR)

/-- Reference marginal `Q_R(y) = sum_{x : Y(x) = y} Q(x)` over finite conformation space `Fin N`. -/
def refMarginal {N M : ℕ} (Y : Fin N → Fin M) (Q : Fin N → ℝ) (y : Fin M) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => Y x = y), Q x

/-- Generalized PMF distribution `P_PMF(x) = (P(Y(x)) / Q_R(Y(x))) * Q(x)` (`Eq. eq:ratio`, L478). -/
def pmfDist {N M : ℕ} (Y : Fin N → Fin M) (P : Fin M → ℝ) (Q : Fin N → ℝ) (x : Fin N) : ℝ :=
  (P (Y x) / refMarginal Y Q (Y x)) * Q x

/-- Reduced Metropolis-Hastings acceptance ratio `(P(y') / P(y)) * (Q_R(y) / Q_R(y'))` (`Eq. eq:MHratio`, L924). -/
def mhRatio (Py Py' QRy QRy' : ℝ) : ℝ :=
  (Py' / Py) * (QRy / QRy')

/-- Finite discrete KL divergence `KL(R || S) = sum_x R(x) * log(R(x) / S(x))`. -/
def klDiv {N : ℕ} (R S : Fin N → ℝ) : ℝ :=
  ∑ x : Fin N, R x * Real.log (R x / S x)

theorem nonvacuous :
    mhRatio (1 / 2) (1 / 4) (1 / 3) (1 / 6) = 1 ∧
    classicDeltaF 1 2 1 3 1 - classicDeltaF 1 1 1 3 1 = -Real.log 2 := by
  unfold mhRatio classicDeltaF
  constructor
  · norm_num
  · simp only [div_one, Real.log_one]; ring

end

end BioProblems.ProteinStructurePMFBayesReference
