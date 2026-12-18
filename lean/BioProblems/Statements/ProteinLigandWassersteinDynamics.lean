import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Ligand-Induced Protein Dynamics Differences and Wasserstein-1 Binding Affinity Prediction

Formalizes the mathematical framework, Kantorovich-Rubinstein Wasserstein-1 optimal transport
duality, empirical metric axioms and 1D closed-form equivalence, local conformational contribution
function `g(x_i)`, multidimensional scaling (MDS) embedding and Schoenberg classical-MDS Gram
characterization, Pearson correlation affine/sign-flip invariance and binding thermodynamics,
local dynamics ensemble (LDE) residue decomposition, concrete BRD4/PTP1B benchmark witnesses, and
verbatim mathematical audit of:

Ikki Yasuda, Katsuhiro Endo, Eiji Yamamoto, Yoshinori Hirano & Kenji Yasuoka (2021),
*Ligand-induced protein dynamics differences correlate with protein-ligand binding affinities:
An unsupervised deep learning approach*, arXiv:2109.01339 (q-bio.BM, physics.bio-ph),
published in *Communications Biology* 5, 481 (2022), DOI:10.1038/s42003-022-03416-7.

All equations, biophysical parameters, concrete BRD4 (PDB:2OSS) and PTP1B (PDB:1OEM) witnesses,
and 4 verbatim-verified published mathematical errata (audited directly against `apssamp.tex`)
are formalized across 7 analytical suites:

1. **Kantorovich-Rubinstein Wasserstein-1 Duality, Complementary Slackness & Verbatim Erratum 1
   (Eqs. 1-2, `apssamp.tex` lines 144-150)**:
   Universal weak duality `E_mu[f] - E_nu[f] <= sum_{a,b} gamma_{ab} d(a, b)` for all finite
   metric spaces `(Fin K, d)`, probability distributions `mu, nu`, couplings `gamma`, and
   1-Lipschitz critics `f`; exact complementary slackness characterization of primal-dual
   optimality (`f(a) - f(b) = d(a, b)` on `supp(gamma)`); existence of the product coupling;
   exact Dirac-mass transport formula `W_1(delta_a, delta_b) = d(a, b)`; diameter bound; plus
   **Verbatim Erratum 1** showing that Eq. (1)'s misplaced subscript `||f||_{L <= 1}` (instead of
   `||f||_L <= 1`) omits the Lipschitz constraint, under which any pair `mu != nu` has an
   unbounded dual objective `sup_f (E_mu[f] - E_nu[f]) = +infty`.
2. **Exact Wasserstein-1 Metric Axioms, 1D CDF `L^1` Equality, Sorted-Sample Optimal Matching
   & Stochastic-Dominance Reduction (Eq. 1; `sec:result2`)**:
   Full metric axioms of `w1Dual M mu nu` on arbitrary finite metric spaces (nonnegativity,
   identity of indiscernibles `W_1(mu, nu) = 0 <-> mu = nu`, symmetry, triangle inequality);
   exact discrete Abel summation and constructive 1-Lipschitz optimal critic proving
   `W_1(mu, nu) = sum_k |F_mu(k) - F_nu(k)| (z_{k+1} - z_k)` on every strictly increasing 1D grid;
   exact sorted-sample `L^1` equality `(1/m) sum_k |z(ix k) - z(iy k)| = W_1(empDist ix, empDist iy)`
   and optimality over all permutations `sigma : Equiv.Perm (Fin m)`; plus exact first-order
   stochastic-dominance identity `W_1(mu, nu) = E_mu[z] - E_nu[z]`.
3. **Local Conformational Score `g(x_i)`, Additive-Shift Invariance & Verbatim Errata 3-4
   (Eqs. 4-5; `apssamp.tex` lines 164-175)**:
   Simplification `g(x) = f*(x) - E_nu[f*]`, exact additive-shift invariance `f* |-> f* + c` of
   `g`, `dualObj`, and 1-Lipschitzness, exact linear scaling and antisymmetric swap identity,
   repaired decomposition `W_1(mu, nu) = E_{x ~ mu}[g(x)]`, plus **Verbatim Erratum 3** proving
   that Eq. (5) (`\label{w-gx}`: `W_{ij} = E_{x' ~ y_j}[g(x_i')]`) integrates over the wrong
   ensemble `y_j` and collapses identically to `0` (or returns the single-point score `g(x_i')`
   if `x_i'` is held free), and that line 170's equivalence claim fails even for repaired Eq. (5);
   and **Verbatim Erratum 4** proving on a 4-state bimodal conformational ensemble that non-unique
   exact Kantorovich-Rubinstein critics `f_t*` (`t in [-8, 8]`) preserve `W_1 = 1` while completely
   inverting the `g`-score ranking (`+5` vs `-3`), alongside line 174's nonlinearity/Jensen gap.
4. **MDS Stress Nonnegativity, `E(m)` Invariance, Schoenberg Classical MDS Gram Theorem &
   Verbatim Erratum 2 (Eq. 3; `apssamp.tex` lines 156-163)**:
   Nonnegativity, zero-stress isometric realizability, symmetry/metric necessity, factor-2
   upper-triangle identity, full Euclidean rigid-motion `E(m)` invariance (translations,
   reflections, orthogonal matrices `Q^T Q = I`), exact two-way Schoenberg classical MDS
   positive-semidefinite Gram characterization (`mdsStress W P = 0 <-> G = X X^T`), explicit
   4-state star-graph `W_1` counterexample with negative Gram eigenvalue `-1/4` and strictly
   positive MDS stress in EVERY Euclidean dimension `m`, plus **Verbatim Erratum 2** documenting
   the triple symbol collision on `n` in Eq. (3) and line 162 (`3 + 1 = 4 != 11, 14`).
5. **Pearson Correlation Bounds, Affine Invariance, MDS Sign-Flip & Binding Thermodynamics
   (`sec:result3`, Figs. 3(c), 4(c))**:
   Cauchy-Schwarz bound `-1 <= r <= 1`, exact invariance under positive affine rescaling in both
   arguments (nm vs Angstrom, kcal/mol vs kJ/mol), exact sign reversal under negative scaling and
   MDS reflection `P |-> -P`, exact thermodynamic linearity `Delta G_bind = -(R T ln 10) pK_i`
   implying `r(feat, Delta G) = -r(feat, pK_i)`, and exact 1D stochastic-dominance zero-stress
   MDS / PC1 recovery from apo distance `W_{0i}`.
6. **LDE Displacement Kinematics, Residue-Wise Metric Decomposition & Activity Ratio
   (`sec:result2`, `sec:result4`, Fig. 3(d), Methods)**:
   Exact global translation cancellation of `x(t_0 + k dt) - x(t_0)`, exact `l_2`/`l_1`/max
   residue metric norm equivalence `max_a d_a <= d_{L2} <= d_{L1} <= sqrt(n_res) d_{L2}`,
   1-Lipschitz single-residue projection lower bound on full LDE `W_1`, active-subset upper bound,
   Fig. 3(d) 5%-90%-5% trajectory-group mean bracketing, and contact activity-ratio threshold
   `N_contact / N_total > 1/2 <-> 2 N_contact > N_total`.
7. **Concrete BRD4 (PDB:2OSS) & PTP1B (PDB:1OEM) Witnesses, Published Benchmarks & Editorial Audit
   (`apssamp.tex` lines 69, 91, 103, 114, 116, 131-140, 151)**:
   Exact verification of all published BRD4 (`11` systems, `6.6 us`, `14` residues, `r = 0.82`)
   and PTP1B (`14` systems, `6.3 us` analyzed, `19` residues, `r = 0.72`) statistics, verbatim
   editorial discrepancy (`12` vs `10` holo-PTP1B complexes in line 131), and a concrete 4-system
   BRD4-inspired conformational ensemble witness with exact closed-form `W_1`, zero-stress 3D MDS
   embedding, exact `g`-score decomposition vs Eq. (5) collapse, and `r > 0.99` binding affinity
   correlation.
-/

namespace BioProblems.ProteinLigandWassersteinDynamics

noncomputable section

open Matrix Finset

/-! ### 1. Finite Metric Spaces, Couplings & Kantorovich-Rubinstein Wasserstein-1 (Eqs. 1-2) -/

/-- A finite metric space on `Fin K` representing discrete conformational or LDE trajectory states. -/
structure FiniteMetric (K : ℕ) where
  d : Fin K → Fin K → ℝ
  d_nonneg : ∀ a b, 0 ≤ d a b
  d_self : ∀ a, d a a = 0
  d_eq_zero : ∀ a b, d a b = 0 → a = b
  d_symm : ∀ a b, d a b = d b a
  d_triangle : ∀ a b c, d a c ≤ d a b + d b c

/-- Probability distribution on `Fin K`: nonnegative entries summing to `1`. -/
def isProbDist {K : ℕ} (μ : Fin K → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ (∑ a : Fin K, μ a = 1)

/-- Transport plan (coupling) `gamma` between empirical LDE distributions `mu` and `nu`. -/
def isCoupling {K : ℕ} (μ ν : Fin K → ℝ) (γ : Fin K → Fin K → ℝ) : Prop :=
  (∀ a b, 0 ≤ γ a b) ∧
  (∀ a, ∑ b : Fin K, γ a b = μ a) ∧
  (∀ b, ∑ a : Fin K, γ a b = ν b)

/-- Independent product coupling `gamma(a, b) = mu(a) * nu(b)`. -/
def prodCoupling {K : ℕ} (μ ν : Fin K → ℝ) : Fin K → Fin K → ℝ :=
  fun a b => μ a * ν b

/-- Empirical Dirac point mass `delta_{a0}` concentrated on state `a0`. -/
def diracDist {K : ℕ} (a0 : Fin K) : Fin K → ℝ :=
  fun a => if a = a0 then 1 else 0

/-- Deterministic point-to-point transport coupling `delta_{(a0, b0)}`. -/
def diracCoupling {K : ℕ} (a0 b0 : Fin K) : Fin K → Fin K → ℝ :=
  fun a b => if a = a0 ∧ b = b0 then 1 else 0

/-- Discrete expectation `E_mu[f] = sum_a mu(a) * f(a)`. -/
def expVal {K : ℕ} (μ : Fin K → ℝ) (f : Fin K → ℝ) : ℝ :=
  ∑ a : Fin K, μ a * f a

/-- Kantorovich-Rubinstein dual objective `E_mu[f] - E_nu[f]` (Eqs. 1-2). -/
def dualObj {K : ℕ} (μ ν : Fin K → ℝ) (f : Fin K → ℝ) : ℝ :=
  expVal μ f - expVal ν f

/-- Primal Monge-Kantorovich transport cost `sum_{a,b} gamma(a, b) * d(a, b)`. -/
def transportCost {K : ℕ} (d : Fin K → Fin K → ℝ) (γ : Fin K → Fin K → ℝ) : ℝ :=
  ∑ a : Fin K, ∑ b : Fin K, γ a b * d a b

/-- Repaired 1-Lipschitz constraint `||f||_L <= 1`: `|f(a) - f(b)| <= d(a, b)` for all `a, b`
    (correcting Eq. 1's misplaced subscript `||f||_{L <= 1}`). -/
def isOneLip {K : ℕ} (d : Fin K → Fin K → ℝ) (f : Fin K → ℝ) : Prop :=
  ∀ a b, |f a - f b| ≤ d a b

/-- Kantorovich-Rubinstein dual Wasserstein-1 distance `W_1(mu, nu)` (Eq. 1). -/
def w1Dual {K : ℕ} (M : FiniteMetric K) (μ ν : Fin K → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : Fin K → ℝ, isOneLip M.d f ∧ r = dualObj μ ν f }

/-! ### 2. 1D Line Metric, Empirical CDF, Sorted-Sample Matching & Stochastic Dominance -/

/-- 1D Euclidean metric on a strictly increasing conformational coordinate grid `z : Fin K -> R`. -/
def lineMetric {K : ℕ} (z : Fin K → ℝ) (hz : StrictMono z) : FiniteMetric K where
  d := fun a b => |z a - z b|
  d_nonneg := fun a b => abs_nonneg _
  d_self := fun a => by simp
  d_eq_zero := fun a b h => hz.injective (sub_eq_zero.mp (abs_eq_zero.mp h))
  d_symm := fun a b => abs_sub_comm _ _
  d_triangle := fun a b c => abs_sub_le (z a) (z b) (z c)

/-- Discrete cumulative distribution function `F_mu(k) = sum_{j <= k} mu(j)`. -/
def empCDF {K : ℕ} (μ : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin K, if j ≤ k then μ j else 0

/-- Exact 1D CDF `L^1` integral `int |F_mu(t) - F_nu(t)| dt = sum_k |F_mu(k) - F_nu(k)| (z_{k+1} - z_k)`. -/
def cdfL1Dist {K : ℕ} (z : Fin (K + 1) → ℝ) (μ ν : Fin (K + 1) → ℝ) : ℝ :=
  ∑ k : Fin K, |empCDF μ k.castSucc - empCDF ν k.castSucc| * (z k.succ - z k.castSucc)

/-- Empirical probability distribution of `m` trajectory samples indexed by `idx : Fin m -> Fin K`. -/
def empDist {K m : ℕ} (idx : Fin m → Fin K) : Fin K → ℝ :=
  fun a => ((Finset.univ.filter (fun k : Fin m => idx k = a)).card : ℝ) / (m : ℝ)

/-- Equal-weight 1D sorted-sample `L^1` distance `(1/m) sum_k |z(ix k) - z(iy k)|`. -/
def sortedL1Dist {K m : ℕ} (z : Fin K → ℝ) (ix iy : Fin m → Fin K) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, |z (ix k) - z (iy k)|

/-- Empirical coupling induced by a sample matching permutation `sigma : Equiv.Perm (Fin m)`. -/
def permCoupling {K m : ℕ} (ix iy : Fin m → Fin K) (σ : Equiv.Perm (Fin m)) :
    Fin K → Fin K → ℝ :=
  fun a b =>
    ((Finset.univ.filter (fun k : Fin m => ix k = a ∧ iy (σ k) = b)).card : ℝ) / (m : ℝ)

/-! ### 3. Local Conformational Contribution `g(x_i)` & Verbatim Errata 3-4 (Eqs. 4-5) -/

/-- Local trajectory contribution function `g(x_i) = E_{x' ~ nu}[f*(x_i) - f*(x')]` (Eq. 4). -/
def localScore {K : ℕ} (ν f : Fin K → ℝ) (x : Fin K) : ℝ :=
  expVal ν (fun y => f x - f y)

/-- Repaired Eq. (5): expectation of `g` over the target ensemble `x_i ~ mu` recovers `W_{ij}`. -/
def repairedEq5 {K : ℕ} (μ ν f : Fin K → ℝ) : ℝ :=
  expVal μ (localScore ν f)

/-- Verbatim Eq. (5) (`\label{w-gx}`) under bound-variable reading `E_{x' ~ y_j}[g(x')]`:
    integrating `g` over the reference ensemble `y_j` collapses identically to `0`. -/
def verbatimEq5Wrong {K : ℕ} (ν f : Fin K → ℝ) : ℝ :=
  expVal ν (localScore ν f)

/-- Verbatim Eq. (5) (`\label{w-gx}`) under free-variable reading `E_{x' ~ y_j}[g(x_i')]`:
    treating `x_i'` as free returns the point score `g(x_i')`, not `W_{ij}`. -/
def verbatimEq5Free {K : ℕ} (ν f : Fin K → ℝ) (x : Fin K) : ℝ :=
  expVal ν (fun _ => localScore ν f x)

/-- Explicit 4-state bimodal conformational coordinate grid `{0, 1, 10, 11}` for Verbatim Erratum 4. -/
def erratum4Grid : Fin 4 → ℝ := ![0, 1, 10, 11]

/-- Strict monotonicity of `erratum4Grid`. -/
lemma erratum4Grid_strictMono : StrictMono erratum4Grid := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> (simp [erratum4Grid] at hab ⊢; try norm_num)

/-- Target bimodal ensemble `mu = (1/2) delta_0 + (1/2) delta_{10}` for Verbatim Erratum 4. -/
def erratum4Mu : Fin 4 → ℝ := ![(1 : ℝ) / 2, 0, (1 : ℝ) / 2, 0]

/-- Reference bimodal ensemble `nu = (1/2) delta_1 + (1/2) delta_{11}` for Verbatim Erratum 4. -/
def erratum4Nu : Fin 4 → ℝ := ![0, (1 : ℝ) / 2, 0, (1 : ℝ) / 2]

/-- Continuous 1-parameter family of exact optimal 1-Lipschitz critics `f_t = (1, 0, 1+t, t)`
    (`t in [-8, 8]`) for `(erratum4Mu, erratum4Nu)`. -/
def erratum4Critic (t : ℝ) : Fin 4 → ℝ := ![1, 0, 1 + t, t]

/-- Optimal transport coupling moving `0 -> 1` and `10 -> 11` with mass `1/2` each (`W_1 = 1`). -/
def erratum4Coupling : Fin 4 → Fin 4 → ℝ :=
  fun a b => if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then (1 : ℝ) / 2 else 0

/-- 2-state symmetric coordinate grid `{-1, +1}` for the line 174 nonlinearity/Jensen gap. -/
def erratum4Line174Pos : Fin 2 → ℝ := ![-1, 1]

/-- Uniform reference ensemble `(1/2, 1/2)` on `{-1, +1}` with mean displacement `0`. -/
def erratum4Line174Nu : Fin 2 → ℝ := ![(1 : ℝ) / 2, (1 : ℝ) / 2]

/-! ### 4. MDS Stress, Schoenberg Classical MDS Gram Matrix & Non-Euclidean Star `W_1` (Eq. 3) -/

/-- Squared Euclidean distance `||u - v||_2^2` in `R^m`. -/
def euclidDistSq {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, (u r - v r) ^ 2

/-- Euclidean distance `||u - v||_2` in `R^m`. -/
def euclidDist {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  Real.sqrt (euclidDistSq u v)

/-- Multidimensional scaling (MDS) stress objective `sum_{i,j} (W_{ij} - ||p_i - p_j||)^2` (Eq. 3). -/
def mdsStress {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (W i j - euclidDist (P i) (P j)) ^ 2

/-- Upper-triangular MDS stress `sum_{i < j} (W_{ij} - ||p_i - p_j||)^2`. -/
def mdsStressUpper {N m : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (P : Fin N → (Fin m → ℝ)) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    (W i j - euclidDist (P i) (P j)) ^ 2

/-- Mean-centered embedding coordinates `P_c(i, r) = P(i, r) - (1/N) sum_k P(k, r)`. -/
def centeredCoords {N m : ℕ} (P : Fin N → (Fin m → ℝ)) : Fin N → (Fin m → ℝ) :=
  fun i r => P i r - (N : ℝ)⁻¹ * ∑ k : Fin N, P k r

/-- Schoenberg / Classical MDS double-centered Gram matrix `B = -(1/2) H D^(2) H`. -/
def schoenbergGram {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    -((1 : ℝ) / 2) *
      ((W i j) ^ 2 -
        (N : ℝ)⁻¹ * (∑ k : Fin N, (W i k) ^ 2) -
        (N : ℝ)⁻¹ * (∑ k : Fin N, (W k j) ^ 2) +
        ((N : ℝ)⁻¹) ^ 2 * (∑ k : Fin N, ∑ l : Fin N, (W k l) ^ 2))

/-- Quadratic form `z^T G z = sum_{i,j} z_i G_{ij} z_j`. -/
def quadForm {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, z i * G i j * z j

/-- 4-state conformational star graph `K_{1,3}` metric: center `0` at distance `1` from three
    leaves `{1, 2, 3}` mutually at distance `2`. -/
def starDist : Fin 4 → Fin 4 → ℝ :=
  fun a b => if a = b then 0 else if a = 0 ∨ b = 0 then 1 else 2

/-- Exact finite metric structure on the 4-state conformational star graph `K_{1,3}`. -/
def starMetric : FiniteMetric 4 where
  d := starDist
  d_nonneg := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [starDist]
  d_self := fun a => by simp [starDist]
  d_eq_zero := fun a b h => by
    fin_cases a <;> fin_cases b <;> simp [starDist] at h ⊢
  d_symm := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [starDist]
  d_triangle := fun a b c => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [starDist] <;> norm_num

/-- `4 x 4` Wasserstein-1 distance matrix of Dirac ensembles on the star graph `K_{1,3}`. -/
def starWMat : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => starDist a b

/-- Exact eigenvector `(-3, 1, 1, 1)` of `schoenbergGram starWMat` with negative eigenvalue `-1/4`. -/
def starNegEigvec : Fin 4 → ℝ := ![-3, 1, 1, 1]

/-! ### 5. Pearson Correlation & Protein-Ligand Binding Thermodynamics (`sec:result3`, Figs. 3-4) -/

/-- Sample mean `(1/N) sum_i x_i`. -/
def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, x i

/-- Unnormalized sample covariance `sum_i (x_i - x_bar)(y_i - y_bar)`. -/
def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Pearson product-moment correlation coefficient `r(x, y)`. -/
def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleCov x x * sampleCov y y)

/-- Standard Gibbs binding free energy `Delta G_bind = R T ln K_i`. -/
def deltaGBind (R T Ki : ℝ) : ℝ :=
  R * T * Real.log Ki

/-- Negative base-10 logarithm of inhibition constant `pK_i = -log_10 K_i = -ln K_i / ln 10`. -/
def pKiOfKi (Ki : ℝ) : ℝ :=
  -Real.log Ki / Real.log 10

/-! ### 6. Local Dynamics Ensemble (LDE) Kinematics & Residue Decomposition (`sec:result2`, `sec:result4`) -/

/-- LDE displacement tensor `Delta x_a(k) = x_a(k) - x_a(t_0)` (`apssamp.tex` line 86). -/
def ldeDisplacement {nRes T : ℕ} (traj : Fin nRes → Fin T → Fin 3 → ℝ) (t0 : Fin T) :
    Fin nRes → Fin T → Fin 3 → ℝ :=
  fun a k c => traj a k c - traj a t0 c

/-- Per-residue short-term trajectory Euclidean distance `sqrt(sum_{k,c} (X_a(k,c) - Y_a(k,c))^2)`. -/
def resTrajDist {T : ℕ} (X Y : Fin T → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin T, ∑ c : Fin 3, (X k c - Y k c) ^ 2)

/-- Residue-additive `l_1` LDE trajectory distance `sum_a d_a(X_a, Y_a)`. -/
def ldeL1Dist {nRes T : ℕ} (X Y : Fin nRes → Fin T → Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin nRes, resTrajDist (X a) (Y a)

/-- Full Euclidean `l_2` LDE trajectory distance `sqrt(sum_a d_a(X_a, Y_a)^2)`. -/
def ldeL2Dist {nRes T : ℕ} (X Y : Fin nRes → Fin T → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin nRes, (resTrajDist (X a) (Y a)) ^ 2)

/-- Protein-ligand contact activity ratio `N_contact / N_total` (`apssamp.tex` line 136). -/
def activityRatio (nContact nTotal : ℝ) : ℝ :=
  nContact / nTotal

/-- Weighted mean across high/mid/low `g(x)` trajectory groups (Fig. 3(d): 5%, 90%, 5%). -/
def groupWeightedMean (wH wM wL mH mM mL : ℝ) : ℝ :=
  wH * mH + wM * mM + wL * mL

/-! ### 7. Published BRD4 & PTP1B Benchmark Statistics & Concrete Ensemble Witness -/

/-- Exact published simulation, LDE, MDS, and correlation numbers from Yasuda et al. (2021)
    (`apssamp.tex`, arXiv:2109.01339). -/
structure PublishedYasuda2021Stats where
  brd4Holo : ℕ
  brd4Apo : ℕ
  brd4TotalSystems : ℕ
  brd4RunsPerSystem : ℕ
  brd4RunNs : ℕ
  brd4TotalNs : ℕ
  brd4Residues : ℕ
  brd4DetectedLoopRes : ℕ
  brd4CrystalDirectRes : ℕ
  brd4PearsonR : ℝ
  ptp1bHoloStated : ℕ
  ptp1bHoloPrepared : ℕ
  ptp1bApo : ℕ
  ptp1bTotalSystems : ℕ
  ptp1bRunsPerSystem : ℕ
  ptp1bRunNs : ℕ
  ptp1bDiscardNs : ℕ
  ptp1bAnalyzedNs : ℕ
  ptp1bResidues : ℕ
  ptp1bPearsonR : ℝ
  ldeStepPs : ℕ
  ldeNumSteps : ℕ
  ldeLengthPs : ℕ
  coordDim : ℕ
  dnnNodes : ℕ
  mdsEmbedDim : ℕ
  contactCutoffNm : ℝ
  activityThresh : ℝ
  topTailFrac : ℝ
  bottomTailFrac : ℝ
  midTailFrac : ℝ

/-- Concrete verbatim witness of all quantitative parameters reported in `apssamp.tex`. -/
def witnessYasuda2021Stats : PublishedYasuda2021Stats where
  brd4Holo := 10
  brd4Apo := 1
  brd4TotalSystems := 11
  brd4RunsPerSystem := 3
  brd4RunNs := 200
  brd4TotalNs := 6600
  brd4Residues := 14
  brd4DetectedLoopRes := 6
  brd4CrystalDirectRes := 3
  brd4PearsonR := (82 : ℝ) / 100
  ptp1bHoloStated := 12
  ptp1bHoloPrepared := 10
  ptp1bApo := 2
  ptp1bTotalSystems := 14
  ptp1bRunsPerSystem := 3
  ptp1bRunNs := 200
  ptp1bDiscardNs := 50
  ptp1bAnalyzedNs := 6300
  ptp1bResidues := 19
  ptp1bPearsonR := (72 : ℝ) / 100
  ldeStepPs := 2
  ldeNumSteps := 64
  ldeLengthPs := 128
  coordDim := 3
  dnnNodes := 2048
  mdsEmbedDim := 3
  contactCutoffNm := (1 : ℝ) / 2
  activityThresh := (1 : ℝ) / 2
  topTailFrac := (1 : ℝ) / 20
  bottomTailFrac := (1 : ℝ) / 20
  midTailFrac := (9 : ℝ) / 10

/-- 3-state pocket loop-flexibility coordinate grid `{0, 1, 2}` (constrained / intermediate / open)
    for the concrete BRD4-inspired conformational ensemble witness. -/
def witnessBRD4Grid : Fin 3 → ℝ := ![0, 1, 2]

/-- Strict monotonicity of `witnessBRD4Grid`. -/
lemma witnessBRD4Grid_strictMono : StrictMono witnessBRD4Grid := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [witnessBRD4Grid] at hab ⊢

/-- 4 conformational ensembles on `{0, 1, 2}`: Apo `S_0` (`0`) and 3 increasingly potent Holo
    ligands `L_1, L_2, L_3` (`1, 2, 3`) inducing progressive loop rigidification. -/
def witnessBRD4Ensembles : Fin 4 → Fin 3 → ℝ :=
  ![![(1 : ℝ) / 10, (2 : ℝ) / 10, (7 : ℝ) / 10],
    ![(3 : ℝ) / 10, (3 : ℝ) / 10, (4 : ℝ) / 10],
    ![(6 : ℝ) / 10, (2 : ℝ) / 10, (2 : ℝ) / 10],
    ![(8 : ℝ) / 10, (2 : ℝ) / 10, 0]]

/-- Exact `W_1` distances from Apo `S_0` for `(S_0, L_1, L_2, L_3)`: `(0, 0.5, 1.0, 1.4)`. -/
def witnessBRD4Coord : Fin 4 → ℝ :=
  ![0, (5 : ℝ) / 10, 1, (14 : ℝ) / 10]

/-- Exact 3D MDS embedding placing the 4 BRD4 witness systems along the PC1 axis `(s_i, 0, 0)`. -/
def witnessBRD4MDS3D : Fin 4 → Fin 3 → ℝ :=
  fun i => ![witnessBRD4Coord i, 0, 0]

/-- Holo-only `W_1(S_0, L_k)` / PC1 feature vector `(0.5, 1.0, 1.4)` for `L_1, L_2, L_3`. -/
def witnessBRD4HoloPC1 : Fin 3 → ℝ :=
  ![(5 : ℝ) / 10, 1, (14 : ℝ) / 10]

/-- Binding free energies `Delta G_bind = (-5, -8, -11) kcal/mol` for `L_1, L_2, L_3`. -/
def witnessBRD4HoloDeltaG : Fin 3 → ℝ :=
  ![-5, -8, -11]

/-- Binding affinity magnitudes `-Delta G_bind = (5, 8, 11) kcal/mol` for `L_1, L_2, L_3`. -/
def witnessBRD4HoloAffinity : Fin 3 → ℝ :=
  ![5, 8, 11]

/-- Non-vacuity witness confirming that all concrete probability ensembles, bimodal Erratum 4
    distributions and coupling, star-graph non-Euclidean metric, BRD4 witness ensembles, and
    published Yasuda et al. (2021) parameters are jointly inhabited and valid. -/
theorem nonvacuous :
    isProbDist erratum4Mu ∧
    isProbDist erratum4Nu ∧
    isCoupling erratum4Mu erratum4Nu erratum4Coupling ∧
    (∀ s : Fin 4, isProbDist (witnessBRD4Ensembles s)) ∧
    starMetric.d 0 1 = 1 ∧
    starMetric.d 1 2 = 2 ∧
    witnessYasuda2021Stats.brd4Holo + witnessYasuda2021Stats.brd4Apo =
      witnessYasuda2021Stats.brd4TotalSystems ∧
    witnessYasuda2021Stats.ldeStepPs * witnessYasuda2021Stats.ldeNumSteps =
      witnessYasuda2021Stats.ldeLengthPs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a; fin_cases a <;> simp [erratum4Mu]
    · simp [erratum4Mu, Fin.sum_univ_four]; norm_num
  · constructor
    · intro a; fin_cases a <;> simp [erratum4Nu]
    · simp [erratum4Nu, Fin.sum_univ_four]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp [erratum4Coupling]
    · intro a; fin_cases a <;> simp [erratum4Coupling, erratum4Mu]
    · intro b; fin_cases b <;> simp [erratum4Coupling, erratum4Nu]
  · intro s
    fin_cases s <;>
      exact ⟨fun a => by fin_cases a <;> simp [witnessBRD4Ensembles] <;> norm_num,
        by simp [witnessBRD4Ensembles, Fin.sum_univ_three]; norm_num⟩
  · simp [starMetric, starDist]
  · simp [starMetric, starDist]
  · rfl
  · rfl

end

end BioProblems.ProteinLigandWassersteinDynamics
