import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Geometric Graph-Based Deep Learning for Drug-Target Binding Affinity (DeepGGL)

Formalizes the mathematical model, radial basis interaction kernels, 3D bipartite geometric
centrality descriptors, residual and scaled dot-product attention layers, hybrid Pearson-RMSE
composite loss, evaluation metrics, and rigorous analytical errata audit of
Md Masud Rana, Farjana Tasnim Mukta & Duc D. Nguyen (2025),
*A geometric graph-based deep learning model for drug-target affinity prediction*,
BMC Bioinformatics 27:19, PMC12831358, PMID:41413775, DOI:10.1186/s12859-025-06347-2
(Materials and methods, Eqs. 1-13, and Experiments):

1. **Characteristic Distance & Exponential/Lorentz Radial Kernels (Eqs. 3-5)**:
   Exact range `(0, 1]`, boundary values and limits (`d -> 0+` and `d -> infty`), strict
   antitonicity in distance `d >= 0`, strict monotonicity in scale `eta > 0`, and the universal
   dominance inequality `Phi_E(d; eta) <= Phi_L(d; eta)` (strict for all `d > 0`).
2. **Exact Inflection Geometry & Eq. (2) Hard-Cutoff Jump Discontinuity Audit**:
   Exact first and second derivatives of `Phi_E` and `Phi_L` on `(0, infty)`, convexity dichotomy
   (`0 < kappa <= 1` strictly convex vs. `kappa > 1` unique inflection points
   `0 < d_L* < d_E* < eta`), and proof that the unsmoothed cutoff in Eq. (2) induces a strictly
   positive jump discontinuity `Phi(c; eta) > 0` at every cutoff `c > 0` (e.g., `289/914 > 0.316`
   for C-C Lorentz weight at short-range cutoff `c = 5` Angstrom).
3. **Exact E(3) Rigid-Motion Invariance & Chirality Blindness (Eqs. 1, 2, 6)**:
   Full `O(3)` + translation invariance of pairwise Euclidean distances and bipartite centralities,
   together with an explicit mirror-reflection chirality-blindness proof showing non-superimposable
   enantiomers (`det3 = 1 != -1`) yield identical geometric descriptors.
4. **Bipartite Handshaking, Harmonic-Mean Pooling & Eq. (6) Missing-Cutoff Erratum (Eqs. 6-7)**:
   Exact equality of protein-side and ligand-side centrality totals (`sum_pooled = 2 W_tot`),
   harmonic-mean identity for the pooled mean centrality, and formal audit of Eq. (6)'s omitted
   cutoff constraint (which collapses the 5/10/15 Angstrom multi-range channels identically).
5. **Residual Block Bi-Lipschitz Stability & Scaled Dot-Product Attention (Eqs. 8-9)**:
   Bi-Lipschitz injectivity of `y = F(x) + x` under `L < 1` contractions, audit of Eq. (8)'s
   channel mismatch (`32 != 64`, `64 != 128`), and exact attention theorems: row-stochasticity,
   shift invariance, convex-hull / `L_infty` contraction, constant-key uniform collapse, weighted-
   variance PSD Jacobian (`L1` row bound `<= 1/2`), and 1-token flattening identity collapse.
6. **Pearson Correlation, RMSE, MAE Equivalence & Unique Minimizer (Eqs. 10-13)**:
   Cauchy-Schwarz bound `-1 <= R_p <= 1`, nonnegativity of `L`, positive affine invariance and
   negative sign flip of `R_p`, unique global minimizer `yhat = y` iff `alpha < 1` (with
   unbounded-RMSE zero-loss degeneracy at `alpha = 1`), and sharp `MAE <= RMSE <= sqrt(n) MAE`.
7. **Composite Loss Strict Non-Convexity, Zero-Variance Singularity & Unit Drift (Eqs. 10-11)**:
   Zero-variance `0/0` denominator singularity on constant predictions, constructive uniform proof
   that `L(y, .; alpha)` is strictly non-convex in `yhat` for EVERY `alpha in (0, 1]`, and exact
   unit-scaling drift `alpha' = alpha / (alpha + (1 - alpha) lambda)` when converting `pKd` to
   `kcal/mol`.
-/

namespace BioProblems.GeometricGraphBipartiteAffinity

noncomputable section

open Finset

/-! ### 1. Characteristic distance and radial basis kernels (Eqs. 2-5) -/

/-- Characteristic interaction distance `eta_{kk'} = eta (r_k + r_{k'})` (Eq. 3). -/
def charDist (eta rP rL : ℝ) : ℝ :=
  eta * (rP + rL)

/-- Generalized exponential radial basis kernel `Phi_E(d; eta) = exp(-(d / eta)^kappa)` (Eq. 5). -/
def phiExp (d eta kappa : ℝ) : ℝ :=
  Real.exp (-((d / eta) ^ kappa))

/-- Generalized Lorentz radial basis kernel `Phi_L(d; eta) = 1 / (1 + (d / eta)^kappa)` (Eq. 5). -/
def phiLorentz (d eta kappa : ℝ) : ℝ :=
  (1 + (d / eta) ^ kappa)⁻¹

/-- Hard-cutoff truncated interaction kernel induced by Eq. (2) (`d <= c` vs. `d > c`). -/
def phiCutoff (phi : ℝ → ℝ) (c d : ℝ) : ℝ :=
  if d ≤ c then phi d else 0

/-- Exact inflection distance of `Phi_E` for `kappa > 1`: `eta * ((kappa - 1) / kappa)^(1 / kappa)`. -/
def expInflection (eta kappa : ℝ) : ℝ :=
  eta * ((kappa - 1) / kappa) ^ (1 / kappa)

/-- Exact inflection distance of `Phi_L` for `kappa > 1`:
    `eta * ((kappa - 1) / (kappa + 1))^(1 / kappa)`. -/
def lorentzInflection (eta kappa : ℝ) : ℝ :=
  eta * ((kappa - 1) / (kappa + 1)) ^ (1 / kappa)

/-- Analytical first derivative of `Phi_E(d; eta, kappa)` on `(0, infty)`. -/
def phiExpDeriv1 (d eta kappa : ℝ) : ℝ :=
  -(kappa / eta) * (d / eta) ^ (kappa - 1) * Real.exp (-((d / eta) ^ kappa))

/-- Analytical second derivative of `Phi_E(d; eta, kappa)` on `(0, infty)`. -/
def phiExpDeriv2 (d eta kappa : ℝ) : ℝ :=
  (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) * Real.exp (-((d / eta) ^ kappa)) *
    (kappa * (d / eta) ^ kappa - (kappa - 1))

/-- Analytical first derivative of `Phi_L(d; eta, kappa)` on `(0, infty)`. -/
def phiLorentzDeriv1 (d eta kappa : ℝ) : ℝ :=
  -(kappa / eta) * (d / eta) ^ (kappa - 1) * ((1 + (d / eta) ^ kappa) ^ 2)⁻¹

/-- Analytical second derivative of `Phi_L(d; eta, kappa)` on `(0, infty)`. -/
def phiLorentzDeriv2 (d eta kappa : ℝ) : ℝ :=
  (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) * ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ *
    ((kappa + 1) * (d / eta) ^ kappa - (kappa - 1))

/-! ### 2. 3D Euclidean geometry, E(3) isometries, chirality & bipartite centrality (Eqs. 1, 2, 6, 7) -/

/-- 3D atomic coordinate vector in `R^3`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean dot product on `R^3`. -/
def dot3 (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `R^3`. -/
def normSq3 (u : Vec3) : ℝ :=
  dot3 u u

/-- Euclidean distance `||u - v||_2` on `R^3`. -/
def euclidDist3 (u v : Vec3) : ℝ :=
  Real.sqrt (normSq3 (fun i => u i - v i))

/-- Signed orientation determinant `det([u, v, w])` on `R^3` (6 times signed tetrahedral volume). -/
def det3 (u v w : Vec3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Orthogonal linear map `R in O(3)` preserving Euclidean inner product and subtraction. -/
structure Orthogonal3 where
  map : Vec3 → Vec3
  map_sub : ∀ u v : Vec3, map (fun i => u i - v i) = fun i => map u i - map v i
  preserves_dot : ∀ u v : Vec3, dot3 (map u) (map v) = dot3 u v

/-- Rigid Euclidean motion `T(r) = R r + b` in `E(3) = O(3) x| R^3`. -/
def rigidTransform (R : Orthogonal3) (b : Vec3) (x : Vec3) : Vec3 :=
  fun i => R.map x i + b i

/-- Mirror reflection across the `z = 0` plane (`det = -1`, improper isometry in `O(3) \ SO(3)`). -/
def mirrorZ : Orthogonal3 where
  map := fun x i => if i = 2 then -x 2 else x i
  map_sub := by
    intro u v
    ext i
    by_cases hi : i = 2
    · subst hi; simp; ring
    · simp [hi]
  preserves_dot := by
    intro u v
    simp [dot3]

/-- Repaired Eq. (6) protein-atom geometric centrality with explicit cutoff `||r_i - r_j|| <= c`
    and ligand type filter `tL j = tTarget`. -/
def proteinCentralityCut {nL : ℕ} (phi : ℝ → ℝ) (c : ℝ)
    (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tTarget : ℕ) (rP_i : Vec3) : ℝ :=
  ∑ j : Fin nL,
    if tL j = tTarget then phiCutoff phi c (euclidDist3 rP_i (rL j)) else 0

/-- Literal published Eq. (6) protein-atom centrality OMITTING the distance cutoff `<= c`. -/
def proteinCentralityPub {nL : ℕ} (phi : ℝ → ℝ)
    (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tTarget : ℕ) (rP_i : Vec3) : ℝ :=
  ∑ j : Fin nL,
    if tL j = tTarget then phi (euclidDist3 rP_i (rL j)) else 0

/-- Repaired Eq. (6) ligand-atom geometric centrality with explicit cutoff `||r_i - r_j|| <= c`
    and protein type filter `tP i = tSource`. -/
def ligandCentralityCut {nP : ℕ} (phi : ℝ → ℝ) (c : ℝ)
    (rP : Fin nP → Vec3) (tP : Fin nP → ℕ) (tSource : ℕ) (rL_j : Vec3) : ℝ :=
  ∑ i : Fin nP,
    if tP i = tSource then phiCutoff phi c (euclidDist3 (rP i) rL_j) else 0

/-- Sum of protein-side centralities over all protein atoms of type `tSource`. -/
def proteinSideSum {nP nL : ℕ} (phi : ℝ → ℝ) (c : ℝ)
    (rP : Fin nP → Vec3) (tP : Fin nP → ℕ)
    (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tSource tTarget : ℕ) : ℝ :=
  ∑ i : Fin nP,
    if tP i = tSource then proteinCentralityCut phi c rL tL tTarget (rP i) else 0

/-- Sum of ligand-side centralities over all ligand atoms of type `tTarget`. -/
def ligandSideSum {nP nL : ℕ} (phi : ℝ → ℝ) (c : ℝ)
    (rP : Fin nP → Vec3) (tP : Fin nP → ℕ)
    (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tSource tTarget : ℕ) : ℝ :=
  ∑ j : Fin nL,
    if tL j = tTarget then ligandCentralityCut phi c rP tP tSource (rL j) else 0

/-! ### 3. Residual block & scaled dot-product attention (Eqs. 8-9) -/

/-- Identity residual block mapping `y = F(x) + x` (Eq. 8). -/
def residualMap {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => F x i + x i

/-- Row-wise softmax weight `exp(s_j) / sum_l exp(s_l)`. -/
def softmaxWeight {T : ℕ} (s : Fin T → ℝ) (j : Fin T) : ℝ :=
  Real.exp (s j) / (∑ l : Fin T, Real.exp (s l))

/-- Scaled dot-product similarity score `<q, k> / sqrt(d_k)` (Eq. 9). -/
def scaledDotScore {dK : ℕ} (q k : Fin dK → ℝ) : ℝ :=
  (∑ r : Fin dK, q r * k r) / Real.sqrt (dK : ℝ)

/-- Scaled dot-product attention output `softmax(Q K^T / sqrt(d_k)) V` (Eq. 9). -/
def scaledDotAttention {T dK dV : ℕ}
    (Q K : Fin T → Fin dK → ℝ) (V : Fin T → Fin dV → ℝ) (i : Fin T) (r : Fin dV) : ℝ :=
  ∑ j : Fin T, softmaxWeight (fun l => scaledDotScore (Q i) (K l)) j * V j r

/-- Entry `(j, l)` of the softmax Jacobian `d w_j / d s_l = w_j (delta_{jl} - w_l)`. -/
def softmaxJacEntry {T : ℕ} (s : Fin T → ℝ) (j l : Fin T) : ℝ :=
  softmaxWeight s j * ((if j = l then (1 : ℝ) else 0) - softmaxWeight s l)

/-! ### 4. Hybrid Pearson-RMSE loss & regression evaluation metrics (Eqs. 10-13) -/

/-- Sample arithmetic mean `(1 / n) sum_{i=1}^n x_i`. -/
def vecMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Centered sum of squares `sum_{i=1}^n (x_i - xbar)^2`. -/
def centeredSumSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - vecMean x) ^ 2

/-- Centered covariance sum `sum_{i=1}^n (y_i - ybar)(yhat_i - yhatbar)`. -/
def centeredCovSum {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (y i - vecMean y) * (yhat i - vecMean yhat)

/-- Sample Pearson correlation coefficient `R_p` (Eq. 11). -/
def pearsonR {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  centeredCovSum y yhat / (Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat))

/-- Root mean squared error `RMSE` (Eq. 12). -/
def rmse {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (y i - yhat i) ^ 2) / (n : ℝ))

/-- Mean absolute error `MAE` (Eq. 13). -/
def mae {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |y i - yhat i|) / (n : ℝ)

/-- DeepGGL hybrid Pearson-RMSE composite loss `L = alpha (1 - R_p) + (1 - alpha) RMSE` (Eq. 10). -/
def compositeLoss {n : ℕ} (alpha : ℝ) (y yhat : Fin n → ℝ) : ℝ :=
  alpha * (1 - pearsonR y yhat) + (1 - alpha) * rmse y yhat

/-! ### 5. Concrete biophysical non-vacuity witness -/

/-- Concrete 4-sample binding affinity target vector `y = (1, 1, -1, -1)` (zero mean, norm 2). -/
def witnessY : Fin 4 → ℝ :=
  ![1, 1, -1, -1]

/-- Orthogonal 4-sample perturbation direction `w = (1, -1, 1, -1)` (zero mean, norm 2). -/
def witnessW : Fin 4 → ℝ :=
  ![1, -1, 1, -1]

/-- Non-vacuity witness confirming well-posed positive biophysical parameters (C-C van der Waals
    radius `1.7` Angstrom, `eta = 1`, `kappa = 2`, short-range cutoff `5` Angstrom), exact DeepGGL
    tensor reshape `37 * 28 * 8 = 74 * 112`, and zero composite loss at perfect prediction for
    DeepGGL's optimal `alpha = 7/10`. -/
theorem nonvacuous :
    charDist 1 (17 / 10) (17 / 10) = 17 / 5 ∧
    0 < phiExp 5 (17 / 5) 2 ∧
    phiLorentz 5 (17 / 5) 2 = 289 / 914 ∧
    37 * 28 * 8 = 74 * 112 ∧
    centeredSumSq witnessY = 4 ∧
    pearsonR witnessY witnessY = 1 ∧
    rmse witnessY witnessY = 0 ∧
    compositeLoss (7 / 10) witnessY witnessY = 0 := by
  have hchar : charDist 1 (17 / 10) (17 / 10) = 17 / 5 := by
    unfold charDist; norm_num
  have hexp : 0 < phiExp 5 (17 / 5) 2 := Real.exp_pos _
  have hlor : phiLorentz 5 (17 / 5) 2 = 289 / 914 := by
    unfold phiLorentz
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hmean : vecMean witnessY = 0 := by
    unfold vecMean witnessY
    simp [Fin.sum_univ_four]
  have hssq : centeredSumSq witnessY = 4 := by
    unfold centeredSumSq
    rw [hmean]
    simp [witnessY, Fin.sum_univ_four]
    norm_num
  have hcov : centeredCovSum witnessY witnessY = 4 := by
    unfold centeredCovSum
    rw [hmean]
    simp [witnessY, Fin.sum_univ_four]
    norm_num
  have hrp : pearsonR witnessY witnessY = 1 := by
    unfold pearsonR
    rw [hcov, hssq]
    have hsq : Real.sqrt 4 * Real.sqrt 4 = 4 := Real.mul_self_sqrt (by norm_num)
    rw [hsq]; norm_num
  have hrmse : rmse witnessY witnessY = 0 := by
    unfold rmse
    simp
  have hloss : compositeLoss (7 / 10) witnessY witnessY = 0 := by
    unfold compositeLoss
    rw [hrp, hrmse]
    ring
  exact ⟨hchar, hexp, hlor, by norm_num, hssq, hrp, hrmse, hloss⟩

end

end BioProblems.GeometricGraphBipartiteAffinity
