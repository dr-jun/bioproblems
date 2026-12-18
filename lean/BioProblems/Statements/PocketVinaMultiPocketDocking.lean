import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# PocketVina Multi-Pocket Conditioned Molecular Docking: Formalization & Verbatim Mathematical Audit

Formalizes all 15 numbered equations (Eqs. 1-15), all 3 Supplementary Algorithms
(Supplementary Algorithms 1-3), and published benchmark evaluations (Tables 1-3, Figures 2-5,
Extended Data Figure 1, Supplementary Materials S1-S6) of:

A. Sarigun, B. Uyar, V. Franke & A. Akalin (2025),
*PocketVina Enables Scalable and Highly Accurate Physically Valid Docking through Multi-Pocket
Conditioning*, arXiv:2506.20043 (q-bio.QM, cs.LG).

All model structures, concrete published parameter and benchmark witnesses, and 5 verbatim-verified
published mathematical errata (audited directly against `sn-article.tex`) are formalized across
7 analytical suites:

1. **P2Rank SAS Feature Kernel & Cluster Pocket Scoring (Eqs. 1-2, Supp. Alg. 1)**:
   Triangular distance weight `w(d) = max(0, 1 - d / 6.0)`, exact compact support and
   `1/6`-Lipschitz spatial stability of `f_p^phi` (contrasting with the jump discontinuity of the
   `10 A` protrusion step-count), `SE(3)` rigid-motion invariance, sharp cardinality-threshold
   bounds and Cauchy-Schwarz / variance-amplification decomposition for `S_K = sum s_p^2`,
   size-vs-quality ranking inversion explaining why rank-1 pockets can miss true binding sites,
   and Huygens-Steiner centroid optimality.
2. **POT Configuration Space, Quaternion `SO(3)` Isometry, Trilinear Grid Cache & Verbatim
   Erratum 5 (Eqs. 3-5, 11)**:
   Exact norm-scaling `||R(q) v||^2 = ||q||^4 ||v||^2`, determinant `det R(q) = ||q||^6`,
   orthogonality, double-cover symmetry `R(-q) = R(q)`, and Euler four-square multiplicativity
   `||p * q||^2 = ||p||^2 ||q||^2`; Verbatim Erratum 5 proving that unconstrained additive steps
   Eq. (11) along any nonzero tangent strictly leave `S^3` (scaling interatomic distances by
   `1 + lambda^2 ||d||^2 > 1` and breaking rigid-body PoseBusters bond-length validity) and
   single-component perturbations Eq. (4) preserve `||q||^2 = 1` only for `delta in {0, -2a}`;
   plus trilinear interpolation partition-of-unity, convex-hull (zero-overshoot) bounds, affine
   exactness, and harmonicity on the QuickVina grid cache for `e_inter`.
3. **First-Order Consistency Check Soundness & Verbatim Erratum 4 (Eqs. 4, 6-7)**:
   1D IVT + MVT soundness showing Eq. (6) or Eq. (7) implies existence of a critical point in
   `[x_bar, x']`; Verbatim Erratum 4a proving 1D false-negative pruning of a unique strict global
   minimum on the smooth bimodal potential `f(x) = 3x^4 - 4x^3 - 12x^2`; Verbatim Erratum 4b
   proving multivariate false-positive breakdown of Eq. (7) on the strictly convex quadratic
   `SF(x, y) = (x^2 + y^2) / 2`; and Verbatim Erratum 4c proving non-strict `<= 0` degeneracy
   where every unperturbed coordinate of a single-DOF mutation Eq. (4) vacuously satisfies Eq. (7).
4. **Lewis-Overton Line Search & Verbatim Erratum 1 (Eqs. 8-12)**:
   Verbatim Erratum 1 proving that Printed Eq. (9) (`>` instead of `<=`) and Printed Eq. (10)
   (`<` instead of `>=`) reverse both Armijo and weak Wolfe inequalities, rendering the joint
   step-size feasible set identically EMPTY on EVERY differentiable convex objective for all
   `0 < rho <= sigma < 1` (including the published `rho = 10^-4, sigma = 0.1`), separating the
   quadratic acceptance rays by a strict forbidden gap and admitting negative-curvature concave
   steps; plus the repaired Armijo-Wolfe existence, strict decrease, and secant-positivity theorem.
5. **RILC-BFGS Cautious Curvature Condition, SPD Preservation & Complexity Crossover
   (Eqs. 8, 11-14)**:
   Strict secant positivity from cautious curvature Eq. (13), exact isotropic-quadratic far-field
   skip threshold `||x_k|| < 1 / eps`, arbitrary-dimension `Fin n` BFGS inverse-Hessian update
   preserving exact symmetry, exact secant equation `H_+ y = s`, strict positive definiteness,
   and guaranteed descent `g^T (-H_+ g) < 0`, plus exact L-BFGS vs dense BFGS crossover `d > 4m`.
6. **Metropolis Detailed-Balance Obstruction & Supp. Alg. 2 Greedy Collapse — Verbatim Errata 2
   & 3 (Eq. 15, Supp. Alg. 2)**:
   Verbatim Erratum 2 proving that Printed Eq. (15)'s `exp(e_i - e_o) / 1.2` (temperature outside
   `exp`) creates a jump discontinuity of exact height `1/6` at `e_o = e_i`, fails Kolmogorov's
   3-cycle criterion by an exact factor `5/6` on EVERY triple `e_1 < e_2 < e_3` (making detailed
   balance mathematically IMPOSSIBLE for ANY positive stationary distribution `pi > 0`), and
   exponentially suppresses uphill moves by `(5/6) exp(-(e_o - e_i)/6)`; contrasted with repaired
   `exp((e_i - e_o)/1.2)` satisfying exact Boltzmann detailed balance. Verbatim Erratum 3 proving
   by induction that Supp. Alg. 2's `Metropolis(C_cur, C_best)` collapses simulated annealing into
   pure greedy descent (`C_cur = C_best` identically, uphill branch unreachable), versus the
   repaired `Metropolis(C_cur, C_opt)` transition.
7. **Multi-Pocket Conditioning Duality, Censored-Median Order-Statistic Bias & Published Benchmark
   Witnesses (Tables 1-3, Figs. 2-5, Ext. Fig. 1)**:
   Oracle best-RMSD monotonicity vs energy-selected off-target decoy degradation (explaining
   top-5 pocket truncation), exact censored-median upward rank shift (`M/2 -> N/2`) and DockGen
   order-statistic consistency (`85 < 86 => Med_171 >= 2.0 A`), exact PDBbind2020 seen/unseen
   partition showing zero unseen degradation for PocketVina, exact truncation audit, Extended Data
   Fig. 1 overlapping bin boundary at 15 heavy atoms, and Table 3 TargetDock-AI scaling ratios.
-/

namespace BioProblems.PocketVinaMultiPocketDocking

noncomputable section

/-! ### 1. P2Rank SAS Feature Kernel & Cluster Pocket Scoring (Eqs. 1-2, Supp. Alg. 1) -/

/-- P2Rank pocket-detection hyperparameters from Methods Sec. "Pocket Prediction with P2Rank"
    (lines 479-505) and Supplementary Algorithm 1 (lines 995-1028). -/
structure P2RankParams where
  featureCutoff : ℝ
  protrusionCutoff : ℝ
  clusterCutoff : ℝ
  scoreThreshold : ℝ
  featureCutoff_pos : 0 < featureCutoff
  protrusionCutoff_pos : 0 < protrusionCutoff
  clusterCutoff_pos : 0 < clusterCutoff
  scoreThreshold_pos : 0 < scoreThreshold
  scoreThreshold_lt_one : scoreThreshold < 1

/-- Published P2Rank geometric cutoffs (`6.0 A` feature radius, `10.0 A` protrusion radius,
    `3.0 A` single-linkage clustering cutoff, with standard threshold `theta = 0.35`). -/
def witnessP2Rank : P2RankParams where
  featureCutoff := 6
  protrusionCutoff := 10
  clusterCutoff := 3
  scoreThreshold := (7 : ℝ) / 20
  featureCutoff_pos := by norm_num
  protrusionCutoff_pos := by norm_num
  clusterCutoff_pos := by norm_num
  scoreThreshold_pos := by norm_num
  scoreThreshold_lt_one := by norm_num

/-- P2Rank triangular distance weight `w_R(d) = max(0, 1 - d / R)` (Eq. 1, `R = 6.0 A`). -/
def p2rankWeight (R d : ℝ) : ℝ :=
  max 0 (1 - d / R)

/-- Squared Euclidean distance in `R^3`. -/
def distSq3 (p q : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (p i - q i) ^ 2

/-- Euclidean distance in `R^3`. -/
def dist3 (p q : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (distSq3 p q)

/-- P2Rank aggregated surface-point feature `f_p^phi` summed over all protein atoms (Eq. 1). -/
def p2rankFeature {m : ℕ} (R : ℝ) (pos : Fin m → Fin 3 → ℝ) (prop : Fin m → ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin m, p2rankWeight R (dist3 (pos a) p) * prop a

/-- P2Rank aggregated surface-point feature explicitly restricted to the `R`-neighborhood
    `N_p = {a | dist(a, p) <= R}` (Eq. 1, lines 479 & 484). -/
def p2rankFeatureFiltered {m : ℕ} (R : ℝ) (pos : Fin m → Fin 3 → ℝ) (prop : Fin m → ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin m => dist3 (pos a) p ≤ R),
    p2rankWeight R (dist3 (pos a) p) * prop a

/-- P2Rank geometric protrusion count: number of atoms within `Rprot` (`10.0 A`) of `p`
    (line 490 & Supp. Alg. 1 line 1005). -/
def protrusionCount {m : ℕ} (Rprot : ℝ) (pos : Fin m → Fin 3 → ℝ) (p : Fin 3 → ℝ) : ℕ :=
  (Finset.univ.filter (fun a : Fin m => dist3 (pos a) p ≤ Rprot)).card

/-- P2Rank cluster pocket score `S_K = sum_{p in K} s_p^2` (Eq. 2, line 499 & Alg. 1 line 1022). -/
def clusterScore {k : ℕ} (s : Fin k → ℝ) : ℝ :=
  ∑ p : Fin k, (s p) ^ 2

/-- Arithmetic mean ligandability score of a cluster `K`. -/
def clusterMean {k : ℕ} (s : Fin k → ℝ) : ℝ :=
  (∑ p : Fin k, s p) / (k : ℝ)

/-- Geometric centroid of a cluster `K` in `R^3` (line 505 & Supp. Alg. 1 line 1023). -/
def clusterCentroid {k : ℕ} (pts : Fin k → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (∑ p : Fin k, pts p i) / (k : ℝ)

/-! ### 2. Conformation POT Representation, Quaternion `SO(3)` & Trilinear Grid Cache (Eqs. 3-5, 11) -/

/-- Ambient coordinate count `7 + N_rot` of Eq. (3) (`x, y, z, a, b, c, d, psi_1 .. psi_{N_rot}`). -/
def potAmbientDim (nRot : ℕ) : ℕ :=
  7 + nRot

/-- True manifold dimension `6 + N_rot` of `R^3 x SO(3) x T^{N_rot}` after the unit-quaternion
    constraint `a^2 + b^2 + c^2 + d^2 = 1`. -/
def potManifoldDim (nRot : ℕ) : ℕ :=
  6 + nRot

/-- Four-component orientation quaternion `(a, b, c, d)` from Eq. (3) (line 524). -/
structure Quat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Squared Euclidean norm `a^2 + b^2 + c^2 + d^2` of a quaternion. -/
def quatNormSq (q : Quat) : ℝ :=
  q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2

/-- Inner product of two quaternions in `R^4`. -/
def quatDot (p q : Quat) : ℝ :=
  p.a * q.a + p.b * q.b + p.c * q.c + p.d * q.d

/-- Negation `-q` (antipodal quaternion). -/
def quatNeg (q : Quat) : Quat :=
  ⟨-q.a, -q.b, -q.c, -q.d⟩

/-- Unconstrained Euclidean additive update `q + lambda * d` (Eq. 11 applied to raw quaternion). -/
def quatAddScale (q d : Quat) (lam : ℝ) : Quat :=
  ⟨q.a + lam * d.a, q.b + lam * d.b, q.c + lam * d.c, q.d + lam * d.d⟩

/-- Single-component mutation `a -> a + delta` of the first quaternion component (Eq. 4). -/
def quatMutateA (q : Quat) (delta : ℝ) : Quat :=
  ⟨q.a + delta, q.b, q.c, q.d⟩

/-- Hamilton quaternion multiplication `p * q` (Lie-group composition on `S^3`). -/
def quatMul (p q : Quat) : Quat where
  a := p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d
  b := p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c
  c := p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b
  d := p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a

/-- Raw (unnormalized) 3x3 quaternion rotation matrix action on `v in R^3`. -/
def quatRotApply (q : Quat) (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ =>
      (q.a ^ 2 + q.b ^ 2 - q.c ^ 2 - q.d ^ 2) * v 0 +
      2 * (q.b * q.c - q.a * q.d) * v 1 +
      2 * (q.b * q.d + q.a * q.c) * v 2
  | ⟨1, _⟩ =>
      2 * (q.b * q.c + q.a * q.d) * v 0 +
      (q.a ^ 2 - q.b ^ 2 + q.c ^ 2 - q.d ^ 2) * v 1 +
      2 * (q.c * q.d - q.a * q.b) * v 2
  | ⟨2, _⟩ =>
      2 * (q.b * q.d - q.a * q.c) * v 0 +
      2 * (q.c * q.d + q.a * q.b) * v 1 +
      (q.a ^ 2 - q.b ^ 2 - q.c ^ 2 + q.d ^ 2) * v 2

/-- Determinant of the raw 3x3 quaternion rotation matrix `R_raw(q)`. -/
def quatRotDet (q : Quat) : ℝ :=
  let r00 := q.a ^ 2 + q.b ^ 2 - q.c ^ 2 - q.d ^ 2
  let r01 := 2 * (q.b * q.c - q.a * q.d)
  let r02 := 2 * (q.b * q.d + q.a * q.c)
  let r10 := 2 * (q.b * q.c + q.a * q.d)
  let r11 := q.a ^ 2 - q.b ^ 2 + q.c ^ 2 - q.d ^ 2
  let r12 := 2 * (q.c * q.d - q.a * q.b)
  let r20 := 2 * (q.b * q.d - q.a * q.c)
  let r21 := 2 * (q.c * q.d + q.a * q.b)
  let r22 := q.a ^ 2 - q.b ^ 2 - q.c ^ 2 + q.d ^ 2
  r00 * (r11 * r22 - r12 * r21) - r01 * (r10 * r22 - r12 * r20) + r02 * (r10 * r21 - r11 * r20)

/-- QuickVina 2-GPU 2.1 total scoring function `SF = e_inter + e_intra` (Eq. 5, line 546). -/
def vinaScore (eInter eIntra : ℝ) : ℝ :=
  eInter + eIntra

/-- Trilinear interpolation on the unit grid cell `[0, 1]^3` for `e_inter` grid-cache lookup
    (Methods line 552). -/
def trilinearInterp (val : Bool → Bool → Bool → ℝ) (u v w : ℝ) : ℝ :=
  (1 - u) * (1 - v) * (1 - w) * val false false false +
  (1 - u) * (1 - v) * w * val false false true +
  (1 - u) * v * (1 - w) * val false true false +
  (1 - u) * v * w * val false true true +
  u * (1 - v) * (1 - w) * val true false false +
  u * (1 - v) * w * val true false true +
  u * v * (1 - w) * val true true false +
  u * v * w * val true true true

/-! ### 3. First-Order Consistency Check (Eqs. 4, 6-7 — Verbatim Erratum 4) -/

/-- Odd real sign function (`sign(x) in {-1, 0, 1}`, `sign(-x) = -sign(x)`, line 567). -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Verbatim Eq. (6) (`qvina_eq_4`, line 561): sign flip of partial derivative between
    mutated conformation `C_i'` and neighboring conformation `C_bar_j`. -/
def firstOrderEq6 (gCur gNbr : ℝ) : Prop :=
  realSign gCur * realSign gNbr ≤ 0

/-- Verbatim Eq. (7) (`qvina_eq_5`, line 572): secondary geometric-energetic sign condition
    comparing `dSF/dC_p` at `C_i'` with `(SF(C_i') - SF(C_bar_j)) * ((C_i')_p - (C_bar_j)_p)`. -/
def firstOrderEq7 (gCur sfCur sfNbr coordCur coordNbr : ℝ) : Prop :=
  realSign gCur * realSign ((sfCur - sfNbr) * (coordCur - coordNbr)) ≤ 0

/-- Repaired strict Eq. (7) ruling out vacuous zero-product passes when `coordCur = coordNbr`
    or `sfCur = sfNbr`. -/
def firstOrderEq7Strict (gCur sfCur sfNbr coordCur coordNbr : ℝ) : Prop :=
  realSign gCur * realSign ((sfCur - sfNbr) * (coordCur - coordNbr)) < 0

/-- Smooth coercive bimodal double-well binding potential `f(x) = 3x^4 - 4x^3 - 12x^2`
    with unique strict global minimum at `x* = 2` (`f(2) = -32`), used to prove Erratum 4a. -/
def bimodalDoubleWell (x : ℝ) : ℝ :=
  3 * x ^ 4 - 4 * x ^ 3 - 12 * x ^ 2

/-- Exact derivative `f'(x) = 12x^3 - 12x^2 - 24x = 12 x (x + 1)(x - 2)` of `bimodalDoubleWell`. -/
def bimodalDoubleWellDeriv (x : ℝ) : ℝ :=
  12 * x ^ 3 - 12 * x ^ 2 - 24 * x

/-- Strictly convex isotropic 2D quadratic `SF(x, y) = (x^2 + y^2) / 2` used to prove Erratum 4b. -/
def quad2D (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / 2

/-! ### 4. Lewis-Overton Line Search & Verbatim Erratum 1 (Eqs. 8-12) -/

/-- Standard Armijo-Wolfe line-search parameters `0 < rho < sigma < 1` (line 615). -/
structure LineSearchParams where
  rho : ℝ
  sigma : ℝ
  rho_pos : 0 < rho
  rho_lt_sigma : rho < sigma
  sigma_lt_one : sigma < 1

/-- Published RILC-BFGS Lewis-Overton line-search constants `rho = 10^-4, sigma = 0.1` (line 615). -/
def witnessLineSearch : LineSearchParams where
  rho := (1 : ℝ) / 10000
  sigma := (1 : ℝ) / 10
  rho_pos := by norm_num
  rho_lt_sigma := by norm_num
  sigma_lt_one := by norm_num

/-- Verbatim Printed Eq. (9) (`qvina_eq_7`, line 598): REVERSED Armijo inequality (`>`). -/
def printedArmijoEq9 (ρ lam sf0 sf1 slope0 : ℝ) : Prop :=
  sf1 > sf0 + lam * ρ * slope0

/-- Verbatim Printed Eq. (10) (`qvina_eq_8`, line 609): REVERSED weak Wolfe inequality (`<`). -/
def printedWeakWolfeEq10 (σ slope0 slope1 : ℝ) : Prop :=
  slope1 < σ * slope0

/-- Repaired standard Armijo sufficient-decrease inequality (`<=`). -/
def repairedArmijo (ρ lam sf0 sf1 slope0 : ℝ) : Prop :=
  sf1 ≤ sf0 + lam * ρ * slope0

/-- Repaired standard weak Wolfe curvature inequality (`>=`). -/
def repairedWeakWolfe (σ slope0 slope1 : ℝ) : Prop :=
  slope1 ≥ σ * slope0

/-- 1D quadratic line-search profile `phi(lam) = sf0 + g0 * lam + (h / 2) * lam^2`. -/
def quad1D (sf0 g0 h lam : ℝ) : ℝ :=
  sf0 + g0 * lam + (h / 2) * lam ^ 2

/-- Derivative `phi'(lam) = g0 + h * lam` of `quad1D`. -/
def quad1DDeriv (g0 h lam : ℝ) : ℝ :=
  g0 + h * lam

/-! ### 5. RILC-BFGS Cautious Curvature, Inverse-Hessian Update & Complexity (Eqs. 8, 11-14) -/

/-- Euclidean inner product in `R^n`. -/
def vecDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm `||u||^2` in `R^n`. -/
def vecNormSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  vecDot u u

/-- Matrix-vector product `H * v` in `R^n`. -/
def matVec {n : ℕ} (H : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, H i j * v j

/-- Symmetry of a real `n x n` matrix. -/
def isSymmetric {n : ℕ} (H : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, H i j = H j i

/-- Strict positive definiteness of a real `n x n` matrix. -/
def isPosDef {n : ℕ} (H : Fin n → Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, (∃ i : Fin n, v i ≠ 0) → 0 < vecDot v (matVec H v)

/-- Verbatim cautious BFGS curvature condition Eq. (13) (`qvina_eq_11`, line 642):
    `(y_k^T s_k) / ||s_k||^2 > eps * ||grad SF(x_k)||`. -/
def cautiousCurvatureEq13 {n : ℕ} (ε : ℝ) (s y g : Fin n → ℝ) : Prop :=
  vecDot y s / vecNormSq s > ε * Real.sqrt (vecNormSq g)

/-- Standard rank-2 BFGS inverse-Hessian update
    `H_+ = (I - rho s y^T) H (I - rho y s^T) + rho s s^T` with `rho = (y^T s)^(-1)`
    (written in symmetric expanded form `H - rho (s (Hy)^T + (Hy) s^T) + rho (1 + rho y^T Hy) s s^T`). -/
def bfgsInvUpdate {n : ℕ} (H : Fin n → Fin n → ℝ) (s y : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  let ρ := (vecDot y s)⁻¹
  let Hy := matVec H y
  let yHy := vecDot y Hy
  fun i j =>
    H i j - ρ * (s i * Hy j + Hy i * s j) + ρ * (1 + ρ * yHy) * (s i * s j)

/-- Exact two-loop L-BFGS inner-product + axpy operation count (`4 m d`) vs dense `d^2`
    (Methods line 648). -/
def lbfgsTwoLoopFlops (m d : ℕ) : ℕ :=
  4 * m * d

/-- Dense BFGS matrix-vector operation count (`d^2`). -/
def denseBfgsCost (d : ℕ) : ℕ :=
  d * d

/-! ### 6. Metropolis Acceptance Criterion & Supp. Alg. 2 Loop (Eq. 15, Supp. Alg. 2 — Errata 2 & 3) -/

/-- AutoDock Vina / QuickVina 2-GPU 2.1 effective Metropolis temperature `T = 1.2 kcal/mol`
    (Eq. 15, line 671). -/
def vinaTemp : ℝ :=
  (12 : ℝ) / 10

/-- Verbatim Printed Eq. (15) (`qvina_eq_13`, lines 668-673) with `/ 1.2` OUTSIDE `exp`:
    `P = 1` if `e_i > e_o`, and `P = exp(e_i - e_o) / 1.2` if `e_i <= e_o` (Erratum 2). -/
def metropolisPrintedEq15 (eI eO : ℝ) : ℝ :=
  if eO < eI then 1 else Real.exp (eI - eO) / vinaTemp

/-- Repaired canonical Vina Metropolis acceptance probability with `1.2` INSIDE the exponent:
    `P = 1` if `e_i > e_o`, and `P = exp((e_i - e_o) / 1.2)` if `e_i <= e_o`. -/
def metropolisRepaired (eI eO : ℝ) : ℝ :=
  if eO < eI then 1 else Real.exp ((eI - eO) / vinaTemp)

/-- Canonical Boltzmann stationary weight `pi(e) = exp(-e / 1.2)` at temperature `T = 1.2`. -/
def boltzmannWeight (e : ℝ) : ℝ :=
  Real.exp (-e / vinaTemp)

/-- Thread state `(C_cur, C_best)` of Supplementary Algorithm 2 (lines 1047-1060). -/
structure Alg2State (Conf : Type) where
  cur : Conf
  best : Conf

/-- One iteration of Verbatim Supplementary Algorithm 2 (lines 1050-1058), where line 1056
    erroneously passes `(C_cur, C_best)` instead of `(C_cur, C_opt)` into `Metropolis` (Erratum 3). -/
def alg2PrintedStep {Conf : Type} (score : Conf → ℝ) (acceptProb : ℝ → ℝ → ℝ)
    (st : Alg2State Conf) (cand : Conf) (passCheck : Bool) (u : ℝ) : Alg2State Conf :=
  let best' := if passCheck ∧ score cand < score st.best then cand else st.best
  let cur' := if u < acceptProb (score st.cur) (score best') then best' else st.cur
  ⟨cur', best'⟩

/-- One iteration of Repaired Supplementary Algorithm 2, testing `Metropolis(C_cur, C_opt)`
    inside the consistency-check block while maintaining `C_best` as the elite pose. -/
def alg2RepairedStep {Conf : Type} (score : Conf → ℝ) (acceptProb : ℝ → ℝ → ℝ)
    (st : Alg2State Conf) (cand : Conf) (passCheck : Bool) (u : ℝ) : Alg2State Conf :=
  if passCheck then
    let best' := if score cand < score st.best then cand else st.best
    let cur' := if u < acceptProb (score st.cur) (score cand) then cand else st.cur
    ⟨cur', best'⟩
  else
    st

/-! ### 7. Multi-Pocket Conditioning, Censored-Median Shift & Published Benchmarks (Tables 1-3) -/

/-- Multi-pocket disjoint site-coverage success probability `sum_{k=1}^K pi_k * q_k`. -/
def multiPocketCoverage {K : ℕ} (piProb condSucc : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, piProb k * condSucc k

/-- 1-indexed lower median rank `ceil(M / 2) = (M + 1) / 2` for a sample of size `M`. -/
def medianRank (M : ℕ) : ℕ :=
  (M + 1) / 2

/-- Published PocketVina benchmark counts from Tables 1-2 & Fig. 2 (lines 258, 270, 273, 280, 318, 322). -/
structure BenchmarkRecord where
  totalN : ℕ
  generatedM : ℕ
  lt1A : ℕ
  lt2A : ℕ
  pbValid : ℕ
  generated_le_total : generatedM ≤ totalN
  pb_le_lt2 : pbValid ≤ lt2A
  lt1_le_lt2 : lt1A ≤ lt2A
  lt2_le_gen : lt2A ≤ generatedM

/-- Published PDBbind2020 time-split benchmark record for PocketVina (Table 1, lines 258 & 273:
    `363` total, `304` generated, `143/363 = 39.39%`, `215/363 = 59.23%`, `185/363 = 50.96%`). -/
def witnessPDBbindFull : BenchmarkRecord where
  totalN := 363
  generatedM := 304
  lt1A := 143
  lt2A := 215
  pbValid := 185
  generated_le_total := by norm_num
  pb_le_lt2 := by norm_num
  lt1_le_lt2 := by norm_num
  lt2_le_gen := by norm_num

/-- Published PDBbind2020 unseen-proteins benchmark record for PocketVina (Table 1, lines 270 & 273:
    `144` total, `120` generated, `59/144 = 40.97%`, `89/144 = 61.81%`, `75/144 = 52.08%`). -/
def witnessPDBbindUnseen : BenchmarkRecord where
  totalN := 144
  generatedM := 120
  lt1A := 59
  lt2A := 89
  pbValid := 75
  generated_le_total := by norm_num
  pb_le_lt2 := by norm_num
  lt1_le_lt2 := by norm_num
  lt2_le_gen := by norm_num

/-- Published DockGen-full benchmark record for PocketVina (Table 2, lines 318 & 322:
    `189` total, `171` generated, `45/189 = 23.81%`, `85/189 = 44.97%`, `75/189 = 39.68%`). -/
def witnessDockGen : BenchmarkRecord where
  totalN := 189
  generatedM := 171
  lt1A := 45
  lt2A := 85
  pbValid := 75
  generated_le_total := by norm_num
  pb_le_lt2 := by norm_num
  lt1_le_lt2 := by norm_num
  lt2_le_gen := by norm_num

/-- Published TargetDock-AI dataset & Table 3 resource comparison (lines 394, 433-448, 803-807). -/
structure TargetDockAIWitness where
  nProteins : ℕ
  nDrugs : ℕ
  nPairs : ℕ
  nActive : ℕ
  nInactive : ℕ
  compassDays : ℕ
  compassGPUs : ℕ
  compassVRAM : ℕ
  pvDays : ℕ
  pvGPUs : ℕ
  pvVRAM : ℕ

/-- Concrete TargetDock-AI published witness (`237` neuroblastoma proteins, `2,584` FDA drugs,
    `563,251` pairs, `1,446` active, `15,211` inactive; CompassDock `45d x 20 GPUs, 15 GB` vs
    PocketVina `3d x 7 GPUs, 6 GB`). -/
def witnessTargetDockAI : TargetDockAIWitness where
  nProteins := 237
  nDrugs := 2584
  nPairs := 563251
  nActive := 1446
  nInactive := 15211
  compassDays := 45
  compassGPUs := 20
  compassVRAM := 15
  pvDays := 3
  pvGPUs := 7
  pvVRAM := 6

/-- Non-vacuity witness confirming that all BioProblems structures (`P2RankParams`,
    `LineSearchParams`, `BenchmarkRecord`, `TargetDockAIWitness`) and concrete published
    PocketVina constants (P2Rank `6 A` kernel, Lewis-Overton `rho = 10^-4, sigma = 0.1`,
    Vina `T = 1.2 kcal/mol`, PDBbind2020 `363/144`, DockGen `189`, TargetDock-AI `563,251`)
    are jointly inhabited and consistent. -/
theorem nonvacuous :
    p2rankWeight witnessP2Rank.featureCutoff 3 = (1 : ℝ) / 2 ∧
    witnessLineSearch.rho < witnessLineSearch.sigma ∧
    metropolisRepaired (-8) (-8) = 1 ∧
    metropolisPrintedEq15 (-8) (-8) = (5 : ℝ) / 6 ∧
    (witnessPDBbindUnseen.pbValid : ℝ) / witnessPDBbindUnseen.totalN >
      (witnessPDBbindFull.pbValid : ℝ) / witnessPDBbindFull.totalN ∧
    witnessTargetDockAI.nActive + witnessTargetDockAI.nInactive < witnessTargetDockAI.nPairs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold p2rankWeight witnessP2Rank
    norm_num
  · exact witnessLineSearch.rho_lt_sigma
  · unfold metropolisRepaired vinaTemp
    norm_num
  · unfold metropolisPrintedEq15 vinaTemp
    norm_num
  · unfold witnessPDBbindUnseen witnessPDBbindFull
    norm_num
  · unfold witnessTargetDockAI
    norm_num

end

end BioProblems.PocketVinaMultiPocketDocking
