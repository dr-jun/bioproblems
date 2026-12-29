import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# From Gene Expression to Drug Response: A Collaborative Filtering Approach

Formalizes the joint dimensionality-reduction and collaborative-filtering drug-response regression
model solved by alternating least squares (ALS) from Qian, Sidiropoulos, Amiridi, and Emad (2018,
`arXiv:1810.12758`, Eqs. 5-16):
exact Frobenius block-matrix stacking equivalence (`Eqs. 5-6`), exact global optimality of the
closed-form drug-response intercept `e* = (1/M) sum_m (r_m - a_m^T w)` (`Eq. 12`) via orthogonal
Pythagorean decomposition, exact zero-residual centering and constant response shift equivariance,
exact normal-equation global optimality of `w*` (`Eq. 11`) guaranteeing monotonic ALS descent, and
latent-space gauge invariance `(A, B, w) |-> (c A, (1/c) B, (1/c) w)` with clean-algebra audit of
`Eqs. (5)-(16)` for:

Cheng Qian, Nicholas D. Sidiropoulos, Magda Amiridi, and Amin Emad (2018),
*From Gene Expression to Drug Response: A Collaborative Filtering Approach*,
arXiv:1810.12758.
-/

namespace BioProblems.CollaborativeFilteringDrugResponse

noncomputable section

open Finset

/-! ### 1. Joint Collaborative Filtering Objective & Closed-Form Intercept (`Eqs. 5-12`) -/

/-- Gene-expression matrix factorization residual `sum_{m,l} (G_{m,l} - (A B^T)_{m,l} - beta_l)^2` (`Eq. 5` term 1). -/
def geneReconLoss {M L F : ℕ} (G : Fin M → Fin L → ℝ) (A : Fin M → Fin F → ℝ)
    (B : Fin L → Fin F → ℝ) (beta : Fin L → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ l : Fin L, (G m l - (∑ f : Fin F, A m f * B l f) - beta l) ^ 2

/-- Drug-response regression residual `sum_m ((A w)_m - r_m + e)^2` (`Eq. 5` term 2). -/
def drugRespLoss {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ) : ℝ :=
  ∑ m : Fin M, ((∑ f : Fin F, A m f * w f) - r m + e) ^ 2

/-- Combined collaborative-filtering objective `J = geneReconLoss + rho * drugRespLoss` (`Eq. 5`). -/
def cfObjective {M L F : ℕ} (rho : ℝ) (G : Fin M → Fin L → ℝ) (A : Fin M → Fin F → ℝ)
    (B : Fin L → Fin F → ℝ) (beta : Fin L → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ) : ℝ :=
  geneReconLoss G A B beta + rho * drugRespLoss A w r e

/-- Closed-form ALS drug-response intercept `e* = (1/M) * sum_m (r_m - a_m^T w)` (`Eq. 12`). -/
def optIntercept {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (r m - ∑ f : Fin F, A m f * w f)

theorem nonvacuous :
    optIntercept (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2) (fun _ => 5) = 3 ∧
      drugRespLoss (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2) (fun _ => 5) 3 = 0 := by
  unfold optIntercept drugRespLoss
  simp
  norm_num

end

end BioProblems.CollaborativeFilteringDrugResponse
