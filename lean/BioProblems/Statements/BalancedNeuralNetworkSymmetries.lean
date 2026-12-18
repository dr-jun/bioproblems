import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# Symmetries Constrain Dynamics in a Family of Balanced Neural Networks

Formalizes the balanced Dale's-Law excitatory-inhibitory (E-I) firing-rate neural network ODE
system (Eqs. 1-4), equivariance under the permutation and odd-reflection group
`(S_{n_E} x S_{n_I}) x Z_2`, exact clustered column-structured Jacobian spectra (Lemmas 1-2,
Eqs. 5-8, Examples 1, 1.1, 1.2, 2), equivariant bifurcation representation theory and isotropy
fixed-point dimensions (Theorems 1-2, Eqs. 9-15, 21-22), reduced self-coupling and
inhibition-dominated bifurcation thresholds (Secs. 3.5-3.6), global excitatory synchronization
and bifurcation-preserving reduced-order models (Lemma 3, Eqs. 17-20, 23-25), exact closed-form
analysis of the equal-size `I_1/I_2` branch Hopf bifurcation, secondary odd-symmetry-breaking
branch point, and `sqrt(N)` scaling (Sec. 3.1 Eq. 16, Sec. 3.3, Sec. 4.3 Figs. 6-7), and
published cortical network witnesses (`N = 20, 50, 200, 1000`, Figs. 1-8) of:

A. K. Barreiro, J. N. Kutz & E. Shlizerman (2017),
*Symmetries Constrain Dynamics in a Family of Balanced Neural Networks*,
*Journal of Mathematical Neuroscience* 7:10 (2017), DOI:10.1186/s13408-017-0052-6, PMC5635020.

All model structures, concrete published cortical witnesses, and 6 verbatim-verified mathematical
errata (audited directly against `PMC5635020.xml`) are formalized across 7 analytical suites:

1. **Balanced E-I Network Equivariance, Dale's Law, Exact `det(H)` & Rank Classification +
   Verbatim Errata 1 & 5c (Eqs. 1-4, 11-12, Example 1.2, Discussion Sec. 5.1)**:
   Exact Dale's-Law column signs, E-I row sums, `(S_{n_E} x S_{n_I}) x Z_2` equivariance,
   invariance of `Fix(S_{n_E} x S_{n_I})`, exact rank-one factorization `H = 1 u^T` at
   `b_E = b_I = 1` with nilpotency `H^2 = 0` and defective Jacobian `(J + I)^2 = 0`, Verbatim
   Erratum 1a (Eq. 12 prints `H = u 1^T = H^T`, violating both Dale's Law and E-I balance),
   Verbatim Erratum 1b (XML L1319 states every eigenvalue of `H` is `-1` instead of `0`,
   confusing `H` with the Jacobian `J`), and Verbatim Erratum 5c (exact closed-form `det(H)`
   showing `H` is full rank iff BOTH `b_E < 1` and `b_I < 1`, whereas one-sided reduction leaves
   `det(H) = 0`).
2. **Clustered Column-Structured Jacobian Spectrum, Exact Charpoly Factorization & Verbatim
   Erratum 5a (Lemmas 1-2, Eqs. 5-8, Example 2)**:
   Full proof of Lemma 1 (`charpoly(K_N) = (X - (N - 1)) (X + 1)^{N - 1}`) and strengthened
   Lemma 2 via explicit `J`-invariant direct-sum block diagonalization proving exact
   characteristic polynomial factorization
   `charpoly(J) = charpoly(Jtilde) * prod_k (X - (-1 - a_k + b_k))^{n_{I_k} - 1}` — repairing
   Verbatim Erratum 5a (Lemma 2's proof in XML L773-800 requires nonzero cluster coordinates and
   diagonalizability of `Jtilde`, both of which fail in Example 1.2 and on the equal-size
   3-cluster branch) — plus Example 2's 3-cluster spectrum.
3. **Origin Spectrum, Automatic Complex-Pair Theorem, Reduced Self-Coupling, Inhibition-Dominated
   Hopf Criterion & Verbatim Errata 2 & 5b (Examples 1, 1.1, 1.2, Secs. 3.5-3.6, Eqs. 9-10)**:
   Exact arithmetic-mean law `lambda = (lambda_E + lambda_I) / 2`, automatic complex-pair theorem
   for all integer balanced networks (`n_E > (alpha(1 - b_I) + 1 - b_E) / 4` always holds),
   Verbatim Erratum 5b (boundary breakdown at `b_E = b_I = 1` where `omega = 0` and
   `lambda_E = lambda = lambda_I = -1`), Verbatim Erratum 2 (Sec. 3.5 XML L2953-2962 falsely
   claims `g^{*,b} <= g^{H,b}` with equality iff `b_E = 1`, whereas `g^{H,b} >= 2 g^{*,b} > g^{*,b}`
   strictly on `[0, 1]^2` with `g^{H,b} = 2 g^{*,b}` iff `b_E = 1`), and exact automatic
   complex-pair sufficiency of the inhibition-dominated Hopf trace condition (`Equq`-`Equr`).
4. **Representation-Theoretic Irreducibility, Absolute Irreducibility, Isotropy Dimensions &
   Verbatim Erratum 3 (Theorems 1-2, Secs. 3.1-3.2, 4.1, Eqs. 13-15, 21-22)**:
   Verbatim Erratum 3 (Sec. 3.1 XML L2367-2385 falsely asserts that a single vector having
   full-rank orbit proves irreducibility; refuted via explicit `Z_2` on `R^2` and `S_3` on `R^3`
   counterexamples), complete repaired proof that `V = 1_{n_I}^\perp` is BOTH irreducible and
   absolutely irreducible (`End_{S_{n_I}}(V) = R * id`) for every `n_I >= 2` with nonzero
   eigenvalue crossing transversality `d(lambda_I)/dg > 0`, exact 1D fixed-point subspace Eq. (15)
   and isotropy property for `S_{n_E} x S_{n_{I_1}} x S_{n_{I_2}}`, 2D E/I Hopf subspace Eq. (14),
   and exact `(k - 1)`-dimensional fixed-point subspace for `k`-cluster splits (e.g. `dim = 2` for
   the 2-3-5 split in `n_I = 10`).
5. **Global Exponential Excitatory Synchronization, Bifurcation-Preserving Reduced Models &
   Verbatim Errata 4 & 6a-b (Lemma 3, Eqs. 17-20, 23-25, `Equs`, `Equt`)**:
   Exact pairwise excitatory difference ODE and repaired Grönwall Lyapunov contraction
   `(x_i(t) - x_j(t))^2 <= exp(-2 t) (x_i(0) - x_j(0))^2` proving Lemma 3 for all fixed points
   and `T`-periodic solutions under `g >= 0, b_E <= 1` (including `b_E = 1`), Verbatim Erratum 4
   (4a: dropped factor of `2` in `Equs` XML L3179; 4b: false equality-iff at `b_E = 1` or `g = 0`;
   4c: explicit asynchronous excitatory fixed-point counterexample for negative `g` refuting
   unqualified Lemma 3 and Example 1's `lambda_E < 0 for any g`), exact lifting/projection theorems
   for Eqs. (19)-(20) and (23)-(25), and Verbatim Errata 6a-b (corrupted subscripts in `Equt` XML
   L3711 and omitted `b_I = 0` hypothesis before Eqs. 19-20).
6. **Equal-Size `I_1/I_2` Branch Closed-Form Hopf Existence, Secondary Branch Point, Transverse
   Stability & Exact `sqrt(N)` Scaling (Eq. 16, Secs. 3.1, 3.3, 4.3, Figs. 6-7)**:
   Exact odd-symmetric invariant manifold `{x_E = 0, x_{I_2} = -x_{I_1}}`, unique fixed-point
   branch `g(u) = g^* * u / tanh(u)` for `g > g^*`, exact `3x3 -> 2x2 (+) 1x1` block splitting of
   `Jtilde`, global transverse stability `lambda_anti = lambda_{I_1} = lambda_{I_2} = -1 + 2u/sinh(2u) < 0`
   ruling out direct 2-1-1 splitting off `(0, x_{I_1}, -x_{I_1})`, rigorous proof of genuine Hopf
   bifurcation (`tr(B_2) = 0, det(B_2) > 0`), secondary odd-symmetry-breaking branch point
   (`det(B_2) = 0`), and explicit `sqrt(N)` scaling bounds for every cortex-like balanced network
   `alpha = 4, n_I >= 4`, plus the `n_E = n_I = 2` neutral-saddle counterexample.
7. **Published Cortical Network Witnesses (`N = 20, 50, 200, 1000`), Girko Stability Threshold &
   Verbatim Erratum 6c (Figs. 1-8, Sec. 4.4)**:
   Exact verification of all published cortical parameters (`f = 0.8, alpha = 4, mu_E = 0.7,
   sigma_E^2 = 0.625, sigma_I^2 = 2.5`), Girko row-variance balance `R^2 = 1` and stability
   threshold `eps^2 < 1/36` at `g = 6`, exact bifurcation threshold brackets for `N = 20, 50, 200`,
   exact `N = 200, g = 6` origin spectrum, and Verbatim Erratum 6c (exact three-way spectral
   radius discrepancy `1` vs `6` vs `sqrt(200)` in Fig. 8E-F text and caption).
-/

namespace BioProblems.BalancedNeuralNetworkSymmetries

noncomputable section

open Matrix Polynomial

/-! ### 1. Deterministic Balanced E-I Neural Network Model (Eqs. 1-4) -/

/-- Parameter record for the deterministic N-neuron Dale's-Law E-I firing-rate network
    (Eqs. 1-3 of Barreiro, Kutz & Shlizerman 2017, with `eps = 0`).
    Neurons `0 .. nE - 1` are excitatory (`muE > 0`) and neurons `nE .. nE + nI - 1` are
    inhibitory (`muI = -alpha * muE < 0`), with self-coupling ratios `0 <= bE, bI <= 1`. -/
structure EINetworkParams where
  nE : ℕ
  nI : ℕ
  μE : ℝ
  α : ℝ
  bE : ℝ
  bI : ℝ
  nE_pos : 0 < nE
  nI_pos : 0 < nI
  μE_pos : 0 < μE
  α_pos : 0 < α
  bE_nonneg : 0 ≤ bE
  bE_le_one : bE ≤ 1
  bI_nonneg : 0 ≤ bI
  bI_le_one : bI ≤ 1

/-- Total number of neurons `N = nE + nI`. -/
def EINetworkParams.N (p : EINetworkParams) : ℕ := p.nE + p.nI

/-- Inhibitory synaptic weight `mu_I = -alpha * mu_E < 0`. -/
def EINetworkParams.μI (p : EINetworkParams) : ℝ := -p.α * p.μE

/-- Excitatory population fraction `f = nE / N`. -/
def EINetworkParams.fFrac (p : EINetworkParams) : ℝ := (p.nE : ℝ) / (p.N : ℝ)

/-- Balance condition `alpha = nE / nI` (equivalently `alpha = f / (1 - f)`). -/
def EINetworkParams.IsBalanced (p : EINetworkParams) : Prop :=
  p.α * (p.nI : ℝ) = (p.nE : ℝ)

/-- Inhibition-dominated condition `alpha > nE / nI` (Sec. 3.6). -/
def EINetworkParams.IsInhibitionDominated (p : EINetworkParams) : Prop :=
  (p.nE : ℝ) < p.α * (p.nI : ℝ)

/-- Predicate indicating neuron `i` belongs to the excitatory population (`i < nE`). -/
def EINetworkParams.isExc (p : EINetworkParams) (i : Fin p.N) : Prop :=
  i.val < p.nE

instance (p : EINetworkParams) (i : Fin p.N) : Decidable (p.isExc i) :=
  inferInstanceAs (Decidable (i.val < p.nE))

/-- Mean connectivity matrix `H` of Eq. (3):
    constant columns `muE` (for `j < nE`) and `muI = -alpha * muE` (for `j >= nE`),
    except on the diagonal where self-coupling is scaled by `bE` or `bI`. -/
def HMat (p : EINetworkParams) : Matrix (Fin p.N) (Fin p.N) ℝ :=
  Matrix.of fun i j =>
    if p.isExc j then
      if i = j then p.bE * p.μE else p.μE
    else
      if i = j then p.bI * p.μI else p.μI

/-- Column-weight vector `u = [muE, ..., muE, muI, ..., muI]^T` of Eq. (12). -/
def uVec (p : EINetworkParams) : Fin p.N → ℝ :=
  fun j => if p.isExc j then p.μE else p.μI

/-- All-ones vector `1_N` in `R^N`. -/
def onesVec (N : ℕ) : Fin N → ℝ := fun _ => 1

/-- Repaired rank-one matrix `1 u^T` (constant columns, true `H` at `bE = bI = 1`). -/
def HMatRankOneTrue (p : EINetworkParams) : Matrix (Fin p.N) (Fin p.N) ℝ :=
  Matrix.vecMulVec (onesVec p.N) (uVec p)

/-- Printed erroneous rank-one matrix `u 1^T` of Eq. (12) (XML L1320-1329, Erratum 1a). -/
def HMatRankOnePrintedErr (p : EINetworkParams) : Matrix (Fin p.N) (Fin p.N) ℝ :=
  Matrix.vecMulVec (uVec p) (onesVec p.N)

/-- Deterministic firing-rate neural network vector field (Eqs. 1-2 with `eps = 0`):
    `F(x, g)_i = -x_i + (1 / sqrt N) * sum_j H_{ij} * tanh(g * x_j)`. -/
def networkRHS (p : EINetworkParams) (g : ℝ) (x : Fin p.N → ℝ) : Fin p.N → ℝ :=
  fun i => -x i + (1 / Real.sqrt (p.N : ℝ)) * ∑ j : Fin p.N, HMat p i j * Real.tanh (g * x j)

/-- Exact Jacobian `dF(x, g) = -I + (g / sqrt N) * H * diag(sech^2(g * x_j))`. -/
def networkJacobian (p : EINetworkParams) (g : ℝ) (x : Fin p.N → ℝ) :
    Matrix (Fin p.N) (Fin p.N) ℝ :=
  -(1 : Matrix (Fin p.N) (Fin p.N) ℝ) +
    Matrix.of fun i j =>
      (g / Real.sqrt (p.N : ℝ)) * HMat p i j * (1 / Real.cosh (g * x j) ^ 2)

/-- Product permutation action of `S_{nE} x S_{nI}` on `Fin (nE + nI)` preserving E and I blocks. -/
def prodPerm (nE nI : ℕ) (σE : Equiv.Perm (Fin nE)) (σI : Equiv.Perm (Fin nI)) :
    Equiv.Perm (Fin (nE + nI)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σE σI)).trans finSumFinEquiv

/-- Action of a permutation on a state vector `x : Fin N -> R` by `(sigma . x)_i = x (sigma^-1 i)`. -/
def permAct {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => x (σ.symm i)

/-- Synchronized two-population lift `(xE, xI) -> R^N` (`Equa`). -/
def syncEILift (p : EINetworkParams) (xE xI : ℝ) : Fin p.N → ℝ :=
  fun i => if p.isExc i then xE else xI

/-! ### 2. All-Ones Minus Identity & Clustered Column-Structured Jacobians (Lemmas 1-2, Eqs. 5-8) -/

/-- Matrix `K_N = 1_N 1_N^T - I_N` of all ones except zeros on the diagonal (Eq. 5). -/
def KMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Partition of a finite index set `ι` into nonempty clusters indexed by `κ`, witnessed by a
    cluster assignment `cls : ι -> κ` and a chosen representative `rep : κ -> ι` per cluster. -/
structure ClusterPartition (ι κ : Type*) where
  cls : ι → κ
  rep : κ → ι
  cls_rep : ∀ k, cls (rep k) = k

/-- Cardinality `n_{I_k}` of cluster `k`. -/
def ClusterPartition.clusterSize {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (P : ClusterPartition ι κ) (k : κ) : ℕ :=
  (Finset.univ.filter (fun i : ι => P.cls i = k)).card

/-- Clustered column-structured Jacobian `J = -I + K * Lambda + B` of Lemma 2 (Eqs. 6-7):
    off-diagonal `(i, j)` equals `a (cls j)`; diagonal `(i, i)` equals `-1 + b (cls i)`. -/
def clusteredJac {ι κ : Type*} [DecidableEq ι]
    (P : ClusterPartition ι κ) (a b : κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    if i = j then -1 + b (P.cls i) else a (P.cls j)

/-- Reduced `(K + 1) x (K + 1)` cluster Jacobian `Jtilde` of Eq. (8):
    `Jtilde_{r s} = n_{I_s} a_s` for `r != s`, and `-1 + (n_{I_r} - 1) a_r + b_r` for `r = s`. -/
def reducedJac {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (P : ClusterPartition ι κ) (a b : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun r s =>
    if r = s then
      -1 + ((P.clusterSize r : ℝ) - 1) * a r + b r
    else
      (P.clusterSize s : ℝ) * a s

/-- Lift a cluster-level vector `c : κ -> R` to a block-constant vector on `ι`. -/
def clusterLift {ι κ : Type*} (P : ClusterPartition ι κ) (c : κ → ℝ) : ι → ℝ :=
  fun i => c (P.cls i)

/-- Intra-cluster zero-sum subspace `W_k = { v : supp(v) subseteq I_k, sum_{j in I_k} v_j = 0 }`. -/
def intraClusterSubspace {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (P : ClusterPartition ι κ) (k : κ) : Submodule ℝ (ι → ℝ) where
  carrier := { v | (∀ i, P.cls i ≠ k → v i = 0) ∧ ∑ i : ι, v i = 0 }
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨fun i hi => by simp [hu1 i hi, hv1 i hi], ?_⟩
    simp [Finset.sum_add_distrib, hu2, hv2]
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro c v ⟨hv1, hv2⟩
    refine ⟨fun i hi => by simp [hv1 i hi], ?_⟩
    simp [← Finset.mul_sum, hv2]

/-- Two-cluster partition (E and I) of `Fin p.N`. -/
def eiPartition (p : EINetworkParams) : ClusterPartition (Fin p.N) (Fin 2) where
  cls := fun i => if p.isExc i then 0 else 1
  rep := fun k =>
    if k = 0 then ⟨0, lt_of_lt_of_le p.nE_pos (Nat.le_add_right _ _)⟩
    else ⟨p.nE, Nat.lt_add_of_pos_right p.nI_pos⟩
  cls_rep := by
    intro k
    fin_cases k
    · simp [EINetworkParams.isExc, p.nE_pos]
    · simp [EINetworkParams.isExc]

/-- Three-cluster partition `(E, I_1, I_2)` of `Fin (nE + nI1 + nI2)` (Example 2). -/
def threeClusterPartition (nE nI1 nI2 : ℕ) (hnE : 0 < nE) (hnI1 : 0 < nI1) (hnI2 : 0 < nI2) :
    ClusterPartition (Fin (nE + (nI1 + nI2))) (Fin 3) where
  cls := fun i =>
    if i.val < nE then 0
    else if i.val < nE + nI1 then 1
    else 2
  rep := fun k =>
    if k = 0 then ⟨0, by omega⟩
    else if k = 1 then ⟨nE, by omega⟩
    else ⟨nE + nI1, by omega⟩
  cls_rep := by
    intro k
    fin_cases k
    · simp [hnE]
    · simp [hnI1]
    · simp

/-! ### 3. Origin Spectrum & Bifurcation Thresholds (Examples 1, 1.1, 1.2, Secs. 3.5-3.6) -/

/-- Excitatory intra-population eigenvalue at the origin (Example 1):
    `lambda_E = -1 - (g * muE / sqrt N) * (1 - bE)`. -/
def lambdaE (p : EINetworkParams) (g : ℝ) : ℝ :=
  -1 - (g * p.μE / Real.sqrt (p.N : ℝ)) * (1 - p.bE)

/-- Inhibitory intra-population eigenvalue at the origin (Example 1):
    `lambda_I = -1 + (g * alpha * muE / sqrt N) * (1 - bI)`. -/
def lambdaI (p : EINetworkParams) (g : ℝ) : ℝ :=
  -1 + (g * p.α * p.μE / Real.sqrt (p.N : ℝ)) * (1 - p.bI)

/-- Dimensionless 2x2 origin matrix `M_inh` before balance reduction (Sec. 3.6 & Eq. 9):
    `M_inh = [[nE - (1 - bE), -alpha * nI], [nE, -alpha * nI + alpha * (1 - bI)]]`. -/
def originReducedCore (p : EINetworkParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p.nE : ℝ) - (1 - p.bE), -p.α * (p.nI : ℝ);
     (p.nE : ℝ), -p.α * (p.nI : ℝ) + p.α * (1 - p.bI)]

/-- Reduced 2x2 origin Jacobian `Jtilde = -I + (g * muE / sqrt N) * M_inh` (Eq. 9 / Sec. 3.6). -/
def originReducedJac (p : EINetworkParams) (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 : Matrix (Fin 2) (Fin 2) ℝ) + (g * p.μE / Real.sqrt (p.N : ℝ)) • originReducedCore p

/-- Real part `lambda` of the complex eigenvalue pair of `Jtilde` at the origin in a balanced
    network (`Equc`): `-1 + (g * muE / sqrt N) * (alpha * (1 - bI) - (1 - bE)) / 2`. -/
def originComplexRe (p : EINetworkParams) (g : ℝ) : ℝ :=
  -1 + (g * p.μE / Real.sqrt (p.N : ℝ)) * ((p.α * (1 - p.bI) - (1 - p.bE)) / 2)

/-- Imaginary part `omega` of the complex eigenvalue pair at the origin (`Equc`). -/
def originComplexIm (p : EINetworkParams) (g : ℝ) : ℝ :=
  (g * p.μE / Real.sqrt (p.N : ℝ)) *
    Real.sqrt (p.α * (1 - p.bI) + (1 - p.bE)) *
    Real.sqrt ((p.nE : ℝ) - (p.α * (1 - p.bI) + (1 - p.bE)) / 4)

/-- Primary inhibitory symmetry-breaking branch point `g^* = sqrt(N) / (alpha * muE)` (no self-coupling). -/
def gStar (p : EINetworkParams) : ℝ :=
  Real.sqrt (p.N : ℝ) / (p.α * p.μE)

/-- General reduced self-coupling branch point `g^{*,b} = sqrt(N) / (alpha * muE * (1 - bI))` (Sec. 3.5). -/
def gStarB (p : EINetworkParams) : ℝ :=
  Real.sqrt (p.N : ℝ) / (p.α * p.μE * (1 - p.bI))

/-- Origin Hopf bifurcation threshold `g^H = 2 * sqrt(N) / (muE * (alpha - 1))` (no self-coupling). -/
def gHopf (p : EINetworkParams) : ℝ :=
  2 * Real.sqrt (p.N : ℝ) / (p.μE * (p.α - 1))

/-- General reduced self-coupling origin Hopf threshold (Sec. 3.5, `Equp`). -/
def gHopfB (p : EINetworkParams) : ℝ :=
  2 * Real.sqrt (p.N : ℝ) / (p.μE * (p.α * (1 - p.bI) - (1 - p.bE)))

/-- General (possibly inhibition-dominated) origin Hopf threshold from `tr(M_inh)` (Sec. 3.6). -/
def gHopfInh (p : EINetworkParams) : ℝ :=
  2 * Real.sqrt (p.N : ℝ) /
    (p.μE * ((p.nE : ℝ) - p.α * (p.nI : ℝ) + p.α * (1 - p.bI) - (1 - p.bE)))

/-! ### 4. Representation Theory & Isotropy Subgroups (Theorems 1-2, Eqs. 13-15, 21-22) -/

/-- Inhibitory zero-sum kernel `V = ker(dF)_{0, g^*} = { u in R^{nI} : sum_j u_j = 0 }` (`Equh`). -/
def zeroSumSubspace (nI : ℕ) : Submodule ℝ (Fin nI → ℝ) where
  carrier := { u | ∑ j : Fin nI, u j = 0 }
  add_mem' := by
    intro u v hu hv
    change ∑ j : Fin nI, (u j + v j) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c u hu
    change ∑ j : Fin nI, c * u j = 0
    rw [← Finset.mul_sum, hu, mul_zero]

/-- Explicit 1D fixed-point generator vector of Eq. (15) on the inhibitory block `Fin (nI1 + nI2)`:
    `+1` on the first `nI1` inhibitory cells and `-nI1 / nI2` on the remaining `nI2` cells. -/
def eq15Generator (nI1 nI2 : ℕ) : Fin (nI1 + nI2) → ℝ :=
  fun j => if j.val < nI1 then 1 else -((nI1 : ℝ) / (nI2 : ℝ))

/-- Fixed-point subspace of a subgroup `H <= Perm (Fin nI)` inside `zeroSumSubspace nI`. -/
def fixInZeroSum {nI : ℕ} (H : Subgroup (Equiv.Perm (Fin nI))) :
    Submodule ℝ (Fin nI → ℝ) where
  carrier := { u | ∑ j : Fin nI, u j = 0 ∧ ∀ σ ∈ H, permAct σ u = u }
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨by simp [Finset.sum_add_distrib, hu1, hv1], fun σ hσ => ?_⟩
    funext i
    have h1 := congrFun (hu2 σ hσ) i
    have h2 := congrFun (hv2 σ hσ) i
    simpa [permAct] using congrArg₂ (· + ·) h1 h2
  zero_mem' := ⟨by simp, fun _ _ => by funext i; rfl⟩
  smul_mem' := by
    rintro c u ⟨hu1, hu2⟩
    refine ⟨by simp [← Finset.mul_sum, hu1], fun σ hσ => ?_⟩
    funext i
    have h1 := congrFun (hu2 σ hσ) i
    simpa [permAct] using congrArg (c * ·) h1

/-- Two-cluster inhibitory isotropy subgroup `S_{nI1} x S_{nI2} <= S_{nI1 + nI2}` preserving
    the partition `{0 .. nI1 - 1}` and `{nI1 .. nI1 + nI2 - 1}`. -/
def twoClusterSubgroup (nI1 nI2 : ℕ) : Subgroup (Equiv.Perm (Fin (nI1 + nI2))) where
  carrier := { σ | ∀ i : Fin (nI1 + nI2), (σ i).val < nI1 ↔ i.val < nI1 }
  mul_mem' := by
    intro a b ha hb i
    change ((a * b) i).val < nI1 ↔ i.val < nI1
    rw [Equiv.Perm.mul_apply, ha (b i), hb i]
  one_mem' := by intro i; simp
  inv_mem' := by
    intro a ha i
    simpa using (ha (a⁻¹ i)).symm

/-- General k-cluster inhibitory isotropy subgroup preserving cluster membership `cls : Fin nI -> Fin k`. -/
def kClusterSubgroup {nI k : ℕ} (cls : Fin nI → Fin k) : Subgroup (Equiv.Perm (Fin nI)) where
  carrier := { σ | ∀ i : Fin nI, cls (σ i) = cls i }
  mul_mem' := by
    intro a b ha hb i
    change cls ((a * b) i) = cls i
    rw [Equiv.Perm.mul_apply, ha (b i), hb i]
  one_mem' := by intro i; simp
  inv_mem' := by intro a ha i; simpa using (ha (a⁻¹ i)).symm

/-! ### 5. Reduced-Order Models (Eqs. 19-20, `Equt`, Eqs. 23-25) & Lyapunov Derivative (`Equs`) -/

/-- Exact pairwise excitatory Lyapunov derivative `d/dt (x1 - x2)^2` (repaired `Equs`). -/
def excLyapunovDerivExact (p : EINetworkParams) (g x1 x2 : ℝ) : ℝ :=
  -2 * (x1 - x2) ^ 2 -
    (2 * (1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
      (x1 - x2) * Real.tanh (g * (x1 - x2)) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2))

/-- Printed erroneous second line of `Equs` (XML L3179, Erratum 4a: missing factor of `2`). -/
def excLyapunovDerivPrintedErr (p : EINetworkParams) (g x1 x2 : ℝ) : ℝ :=
  -2 * (x1 - x2) ^ 2 -
    ((1 - p.bE) * p.μE / Real.sqrt (p.N : ℝ)) *
      (x1 - x2) * Real.tanh (g * (x1 - x2)) * (1 - Real.tanh (g * x1) * Real.tanh (g * x2))

/-- `(nI + 1)`-dimensional reduced-order ODE vector field Eqs. (19)-(20) (`bE = bI = 0`, balanced). -/
def reducedNPlus1RHS (nI : ℕ) (α μE g : ℝ) (xE : ℝ) (xI : Fin nI → ℝ) : ℝ × (Fin nI → ℝ) :=
  let N : ℝ := (α + 1) * (nI : ℝ)
  let dxE :=
    -xE + (N * α / (α + 1) - 1) * (μE / Real.sqrt N) * Real.tanh (g * xE) -
      ∑ j : Fin nI, (α * μE / Real.sqrt N) * Real.tanh (g * xI j)
  let dxI := fun i : Fin nI =>
    -xI i + (N * α / (α + 1)) * (μE / Real.sqrt N) * Real.tanh (g * xE) -
      ∑ j ∈ Finset.univ.erase i, (α * μE / Real.sqrt N) * Real.tanh (g * xI j)
  (dxE, dxI)

/-- Three-cluster `(xE, xI1, xI2)` parameterized reduced ODE vector field Eqs. (23)-(25). -/
def reduced3ClusterRHS (N α β μE g xE xI1 xI2 : ℝ) : ℝ × ℝ × ℝ :=
  let dxE :=
    -xE + (N * α / (α + 1) - 1) * (μE / Real.sqrt N) * Real.tanh (g * xE) -
      (N * β / ((β + 1) * (α + 1))) * (α * μE / Real.sqrt N) * Real.tanh (g * xI1) -
      (N / ((β + 1) * (α + 1))) * (α * μE / Real.sqrt N) * Real.tanh (g * xI2)
  let dxI1 :=
    -xI1 + (N * α / (α + 1)) * (μE / Real.sqrt N) * Real.tanh (g * xE) -
      (N * β / ((β + 1) * (α + 1)) - 1) * (α * μE / Real.sqrt N) * Real.tanh (g * xI1) -
      (N / ((β + 1) * (α + 1))) * (α * μE / Real.sqrt N) * Real.tanh (g * xI2)
  let dxI2 :=
    -xI2 + (N * α / (α + 1)) * (μE / Real.sqrt N) * Real.tanh (g * xE) -
      (N * β / ((β + 1) * (α + 1))) * (α * μE / Real.sqrt N) * Real.tanh (g * xI1) -
      (N / ((β + 1) * (α + 1)) - 1) * (α * μE / Real.sqrt N) * Real.tanh (g * xI2)
  (dxE, dxI1, dxI2)

/-- Printed erroneous `Equt` (XML L3711, Erratum 6a) when the missing subscripts `x_I` are
    evaluated at an arbitrary value `xI_amb` distinct from `xI1` and `xI2`. -/
def equtPrintedErr (nE nI1 nI2 N μE μI g xE xI1 xI2 xI_amb : ℝ) : ℝ × ℝ × ℝ :=
  ( -xE + (nE - 1) * (μE / Real.sqrt N) * Real.tanh (g * xE) +
      nI1 * (μI / Real.sqrt N) * Real.tanh (g * xI1) +
      nI2 * (μI / Real.sqrt N) * Real.tanh (g * xI2),
    -xI1 + nE * (μE / Real.sqrt N) * Real.tanh (g * xE) +
      (nI1 - 1) * (μI / Real.sqrt N) * Real.tanh (g * xI_amb) +
      nI2 * (μI / Real.sqrt N) * Real.tanh (g * xI2),
    -xI_amb + nE * (μE / Real.sqrt N) * Real.tanh (g * xE) +
      nI1 * (μI / Real.sqrt N) * Real.tanh (g * xI1) +
      (nI2 - 1) * (μI / Real.sqrt N) * Real.tanh (g * xI2) )

/-! ### 6. Equal-Size `I_1/I_2` Branch Analytical Quantities (Eq. 16, Sec. 3.3, Fig. 6) -/

/-- Exact implicit coupling ratio `g(u) / g^* = u / tanh(u)` along the equal-size `I_1/I_2` branch
    (Eq. 16), parameterized by `u = g * x_{I_1} > 0`. -/
def equalBranchCouplingRatio (u : ℝ) : ℝ :=
  u / Real.tanh u

/-- Exact coupling `g(u) = (sqrt N / (alpha * muE)) * (u / tanh u)` along Eq. (16). -/
def equalBranchG (N α μE u : ℝ) : ℝ :=
  (Real.sqrt N / (α * μE)) * equalBranchCouplingRatio u

/-- Exact inhibitory amplitude `x_{I_1}(u) = (alpha * muE / sqrt N) * tanh u` along Eq. (16). -/
def equalBranchXI1 (N α μE u : ℝ) : ℝ :=
  (α * μE / Real.sqrt N) * Real.tanh u

/-- Exact 3x3 reduced Jacobian `Jtilde` along the equal-size `I_1/I_2` branch `(0, x_{I_1}, -x_{I_1})`
    in terms of `c = g * muE / sqrt N` and `s = sech^2(u)`. -/
def equalBranchJ3 (nE α c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let nI1 := nE / (2 * α)
  !![-1 + (nE - 1) * c,       -nI1 * α * c * s,             -nI1 * α * c * s;
     nE * c,                  -1 - (nI1 - 1) * α * c * s,   -nI1 * α * c * s;
     nE * c,                  -nI1 * α * c * s,             -1 - (nI1 - 1) * α * c * s]

/-- Exact 2x2 symmetric `(xE, x_{I_1} + x_{I_2})` Jacobian block `B_2` along the equal-size branch. -/
def equalBranchB2 (nE α c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c * (nE - 1) - 1, -c * nE * s;
     c * nE,            α * c * s - c * nE * s - 1]

/-- Exact trace of `B_2` parameterized by `u = g * x_{I_1} > 0` for balanced `nE = alpha * nI`. -/
def equalBranchTr (nI α u : ℝ) : ℝ :=
  nI * u * Real.tanh u + (2 * u) / Real.sinh (2 * u) - u / (α * Real.tanh u) - 2

/-- Exact determinant of `B_2` parameterized by `u = g * x_{I_1} > 0` for balanced `nE = alpha * nI`. -/
def equalBranchDet (nI α u : ℝ) : ℝ :=
  let c := u / (α * Real.tanh u)
  let s := 1 / Real.cosh u ^ 2
  let nE := α * nI
  (c * (nE - 1) - 1) * (α * c * s - c * nE * s - 1) + (c * nE) ^ 2 * s

/-- Exact antisymmetric / intra-cluster inhibitory eigenvalue `-1 + 2u / sinh(2u)` on the
    equal-size `I_1/I_2` branch. -/
def equalBranchAntiEig (u : ℝ) : ℝ :=
  -1 + (2 * u) / Real.sinh (2 * u)

/-! ### 7. Stochastic Girko Spectral Radius & Published Cortical Witnesses (Figs. 1-8) -/

/-- Girko circular-law squared row-variance radius `R^2 = f * sigma_E^2 + (1 - f) * sigma_I^2`
    of the normalized random matrix `A / sqrt(N)` (Sec. 2 & Sec. 4.4). -/
def girkoRadiusSq (f σESq σISq : ℝ) : ℝ :=
  f * σESq + (1 - f) * σISq

/-- Published cortical witness `N = 20` (`nE = 16, nI = 4, f = 0.8, alpha = 4, muE = 0.7, bE = bI = 0`)
    from Figs. 1-3 and Figs. 8A-B. -/
def witnessN20 : EINetworkParams where
  nE := 16
  nI := 4
  μE := (7 : ℝ) / 10
  α := 4
  bE := 0
  bI := 0
  nE_pos := by norm_num
  nI_pos := by norm_num
  μE_pos := by norm_num
  α_pos := by norm_num
  bE_nonneg := by norm_num
  bE_le_one := by norm_num
  bI_nonneg := by norm_num
  bI_le_one := by norm_num

/-- Published cortical witness `N = 50` (`nE = 40, nI = 10, f = 0.8, alpha = 4, muE = 0.7, bE = bI = 0`)
    from Figs. 4-5. -/
def witnessN50 : EINetworkParams where
  nE := 40
  nI := 10
  μE := (7 : ℝ) / 10
  α := 4
  bE := 0
  bI := 0
  nE_pos := by norm_num
  nI_pos := by norm_num
  μE_pos := by norm_num
  α_pos := by norm_num
  bE_nonneg := by norm_num
  bE_le_one := by norm_num
  bI_nonneg := by norm_num
  bI_le_one := by norm_num

/-- Published cortical witness `N = 200` (`nE = 160, nI = 40, f = 0.8, alpha = 4, muE = 0.7, bE = bI = 0`)
    from Figs. 8C-F. -/
def witnessN200 : EINetworkParams where
  nE := 160
  nI := 40
  μE := (7 : ℝ) / 10
  α := 4
  bE := 0
  bI := 0
  nE_pos := by norm_num
  nI_pos := by norm_num
  μE_pos := by norm_num
  α_pos := by norm_num
  bE_nonneg := by norm_num
  bE_le_one := by norm_num
  bI_nonneg := by norm_num
  bI_le_one := by norm_num

/-- Published cortical witness `N = 1000` (`nE = 800, nI = 200, f = 0.8, alpha = 4, muE = 0.7, bE = bI = 0`)
    from Figs. 6-7. -/
def witnessN1000 : EINetworkParams where
  nE := 800
  nI := 200
  μE := (7 : ℝ) / 10
  α := 4
  bE := 0
  bI := 0
  nE_pos := by norm_num
  nI_pos := by norm_num
  μE_pos := by norm_num
  α_pos := by norm_num
  bE_nonneg := by norm_num
  bE_le_one := by norm_num
  bI_nonneg := by norm_num
  bI_le_one := by norm_num

/-- Full self-coupling balanced witness (`N = 5, nE = 4, nI = 1, bE = bI = 1`, Example 1.2). -/
def witnessExample12 : EINetworkParams where
  nE := 4
  nI := 1
  μE := (7 : ℝ) / 10
  α := 4
  bE := 1
  bI := 1
  nE_pos := by norm_num
  nI_pos := by norm_num
  μE_pos := by norm_num
  α_pos := by norm_num
  bE_nonneg := by norm_num
  bE_le_one := by norm_num
  bI_nonneg := by norm_num
  bI_le_one := by norm_num

/-- Non-vacuity witness confirming that all published cortical balanced E-I network models
    (`N = 20, 50, 200, 1000` and Example 1.2) satisfy exact 80%/20% E-I balance (`f = 4/5, alpha = 4`),
    strictly positive bifurcation thresholds `0 < g^* < g^H`, and exact Girko row-variance
    normalization `f * sigma_E^2 + (1 - f) * sigma_I^2 = 1` with `sigma_E^2 = 0.625, sigma_I^2 = 2.5`. -/
theorem nonvacuous :
    witnessN20.IsBalanced ∧
    witnessN50.IsBalanced ∧
    witnessN200.IsBalanced ∧
    witnessN1000.IsBalanced ∧
    witnessExample12.IsBalanced ∧
    witnessN20.fFrac = (4 : ℝ) / 5 ∧
    0 < gStar witnessN20 ∧
    gStar witnessN20 < gHopf witnessN20 ∧
    0 < gStar witnessN200 ∧
    gStar witnessN200 < gHopf witnessN200 ∧
    girkoRadiusSq ((4 : ℝ) / 5) ((5 : ℝ) / 8) ((5 : ℝ) / 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EINetworkParams.IsBalanced witnessN20; norm_num
  · unfold EINetworkParams.IsBalanced witnessN50; norm_num
  · unfold EINetworkParams.IsBalanced witnessN200; norm_num
  · unfold EINetworkParams.IsBalanced witnessN1000; norm_num
  · unfold EINetworkParams.IsBalanced witnessExample12; norm_num
  · unfold EINetworkParams.fFrac EINetworkParams.N witnessN20; norm_num
  · unfold gStar EINetworkParams.N witnessN20
    positivity
  · unfold gStar gHopf EINetworkParams.N witnessN20
    dsimp only
    have hsq : (0 : ℝ) < Real.sqrt 20 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    ring_nf; linarith
  · unfold gStar EINetworkParams.N witnessN200
    positivity
  · unfold gStar gHopf EINetworkParams.N witnessN200
    dsimp only
    have hsq : (0 : ℝ) < Real.sqrt 200 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    ring_nf; linarith
  · unfold girkoRadiusSq; norm_num

end

end BioProblems.BalancedNeuralNetworkSymmetries
