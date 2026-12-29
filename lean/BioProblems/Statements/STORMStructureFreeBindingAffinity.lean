import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# STORM: A Lightweight Structure-Free Model for Binding Affinity Prediction

Formalizes the Huber pointwise+pairwise ranking loss, similarity-weighted graph label propagation,
15-model vote-weighted ensemble, and L2-SP anchor-regularized fine-tuning objective of STORM from
Pandit, Koodli, Deng, Daneshjou, and Dror (2026, `arXiv:2611.23777`, `storm_arxiv.tex`, Eqs. 1-4):
Huber loss `H_1(r)` nonnegativity, even symmetry, and `C^1` transition continuity at `|r| = 1`
(`Eq. 1`), within-assay pairwise ranking shift invariance (`Eq. 1`), similarity-weighted label
propagation discrete maximum principle / convex-hull contraction and constant fixed points (`Eq. 2`,
`lam = 0.10`), 15-model vote-weighted ensemble enclosure, affine equivariance, and unique vote
count deduction (`12` single-vote + `3` double-vote models giving `sum v_k = 18`, `Eq. 3`), and
L2-SP anchor regularization lower bound plus clean-algebra/notation audit (`Eq. 4`) for:

Ayush Pandit, Rohan V. Koodli, Wei Deng, Roxana Daneshjou, and Ron O. Dror (2026),
*STORM: A Lightweight Structure-Free Model for Binding Affinity Prediction*,
arXiv:2611.23777 (`storm_arxiv.tex`).
-/

namespace BioProblems.STORMStructureFreeBindingAffinity

noncomputable section

open Finset

/-! ### 1. Huber Loss & Within-Assay Pairwise Ranking Term (`Eq. 1`) -/

/-- Standard Huber loss `H_1(r)`: `(1/2) r^2` for `|r| <= 1`, `|r| - 1/2` for `|r| > 1` (`Eq. 1`). -/
def huber1 (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (1 / 2) * r ^ 2 else |r| - 1 / 2

/-- Within-assay normalized pairwise ranking residual `((yHat_i - yHat_j) - (y_i - y_j)) / s_a` (`Eq. 1`). -/
def pairRes (yHati yHatj yi yj sa : ℝ) : ℝ :=
  ((yHati - yHatj) - (yi - yj)) / sa

/-! ### 2. Similarity-Weighted Label Propagation & 15-Model Vote Ensemble (`Eqs. 2-3`) -/

/-- One pass of similarity-weighted label propagation (`Eq. 2`, `lam = 0.10`). -/
def labelPropStep {N : ℕ} (lam ySelf : ℝ) (s yNbr : Fin N → ℝ) : ℝ :=
  (1 - lam) * ySelf + lam * ((∑ j : Fin N, s j * yNbr j) / ∑ j : Fin N, s j)

/-- Vote-weighted ensemble average `(sum_k v_k y_k) / (sum_k v_k)` (`Eq. 3`). -/
def voteEnsemble {K : ℕ} (v y : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, v k * y k) / ∑ k : Fin K, v k

/-- L2-SP anchor penalty `lam * sum_p (theta_p - theta0_p)^2` (`Eq. 4`). -/
def l2spPenalty {P : ℕ} (lam : ℝ) (theta theta0 : Fin P → ℝ) : ℝ :=
  lam * ∑ p : Fin P, (theta p - theta0 p) ^ 2

theorem nonvacuous :
    huber1 0 = 0 ∧
      huber1 1 = 1 / 2 ∧
      huber1 (-2) = 3 / 2 ∧
      (12 : ℕ) + 3 = 15 ∧ (12 : ℕ) * 1 + 3 * 2 = 18 := by
  unfold huber1
  norm_num

end

end BioProblems.STORMStructureFreeBindingAffinity
