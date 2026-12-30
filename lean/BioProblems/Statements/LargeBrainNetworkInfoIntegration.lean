import Mathlib

/-!
# Information Integration in Large Brain Networks

Formal specification for Daniel Toker and Friedrich T. Sommer (2019),
*PLoS Computational Biology* 15(2): e1006807
(DOI:10.1371/journal.pcbi.1006807, PMC6382174, PMID:30730907).

Encodes all 17 display equations, inline definitions, and algorithmic specifications
from the paper, together with formal audits of verified published errata:
1. Linear Gaussian autoregressive formulation of geometric integrated information `Phi^G`
   (Eqs. `(1)-(9)`): normal equation `A = Sigma_{X_t X_{t-tau}} Sigma_{X_{t-tau} X_{t-tau}}^{-1}`,
   exact Schur-complement conditional covariance `Sigma_{EE} = Sigma_{X_t X_t} - A Sigma_{X_t X_{t-tau}}^T`,
   exact Gaussian KL-divergence optimality of Eq. `(8)` yielding Eq. `(9)` and the bounds
   `0 <= Phi^G <= I(X_t; X_{t-tau})`, and verbatim audits of two published errata:
   (i) Eq. `(6)` printing `Sigma_{X_{t-tau} X_{t-tau}}` instead of `Sigma_{X_t X_t}`
   (which fails by `Sigma_{00} - Sigma_{11}` outside exact stationarity, breaks the
   `A' = 0` mutual-information upper bound, and yields negative variance `(1 - a^2) s_0 < 0`
   for `|a| > 1`), and (ii) the inline time-index off-by-one after Eq. `(1)`
   (`{tau, ..., m}` has `m - tau + 1` columns vs `{1, ..., m - tau}` having `m - tau`).
2. Exact closed-form global minimizer and spontaneous symmetry-breaking phase transition
   for two-node Gaussian `Phi^G` (Eqs. `(7)-(9)`): general `2 x 2` determinant decomposition
   and exact diagonal-covariance solution resolving the paper's remark that no closed-form
   solution for `(A', Sigma_{E'E'})` is known, with a sharp recurrent feedback threshold
   `|a_12 a_21| sqrt(s_1 s_2) = sqrt(e_1 e_2)` separating the weak/feedforward regime
   (`A' = diag(A)` uniquely optimal) from the strong recurrent regime (`A' = diag(A)`
   strictly suboptimal by `(|a_12 a_21| sqrt(s_1 s_2) - sqrt(e_1 e_2))^2 > 0`).
3. Differential-entropy MIB normalization `K = min_k H(M^k)` (Eq. `(10)`, inline `H(M)`),
   unit/log-base audit (`log_2` bits in Eq. `(9)` vs `ln` nats in `H(M)`), exact scale
   invariance of `Phi^G` vs additive shift `H(c M) = H(M) + d log c`, zero-denominator
   singularity at `|Sigma(M^k)| = (2 pi e)^{-d_k}`, sign-reversal inversion of `Phi^G / K`
   below threshold, unit-rescaling MIB argmin flip with all entropies strictly positive,
   and exact Bell numbers (`B_8 = 4140`, `B_10 = 115975`, `B_12 = 4213597`), bipartition
   counts (`2^19 - 1 = 524287`, `2^29 - 1 = 536870911`), and ECoG windows (`112`).
4. Global efficiency `E(G)` (Eq. `(11)`), exact Newman modularity `Q` (Eq. `(12)`) to
   Shi-Malik normalized cut `Ncut` (Eq. `(16)`) bridge identity
   `Q(A, B) = (vol(A) vol(B) / (2 m^2)) (1 - Ncut(A, B))`, exact Shi-Malik Rayleigh
   quotient identity, power adjacency transform Eq. `(17)` properties and threshold-support
   invariance, and verbatim audits of the Methods spectral-clustering errata:
   (i) "top `k` eigenvalues" vs `k` smallest (Fiedler) Laplacian eigenvalues refuted on
   `K_2 sqcup K_2` (`Ncut = 0, Q = 1/2` vs `Ncut = 2, Q = -1/2`), (ii) negative-correlation
   un-thresholded Laplacian non-PSD witness, and (iii) candidate partition count
   `10 * 199 + 1 = 1991 != 2189 = 11 * 199`.
5. Coupled stochastic Rössler oscillator network (Eqs. `(13)-(15)`), synchronization
   manifold invariance, exact equilibria and phase-space contraction, Master Stability
   Function (MSF) synchronizability criterion `lambda_N / lambda_2 < 4.614 / 0.186 = 769 / 31`
   and disconnected cut-network `lambda_2 = 0` singularity, plus verbatim audits of the
   Methods connectome generator errata: `p_int > 1` for all `n in {1, 2, 3, 4}`, Hebbian
   sigmoid vector `y` slice-length sum `l + 2 != l`, middle-vector endpoint mismatch
   `Z + 1 - Z / w != Z`, and nonpositive tail slice `8 - q <= 0` for `q >= 8`.
-/

namespace BioProblems.LargeBrainNetworkInfoIntegration

/-! ## Section 1: Linear Gaussian regression and `Phi^G` definitions (Eqs. `(1)-(9)`) -/

/-- Normal-equation linear regression matrix `A = Sigma_{X_t X_{t-tau}} Sigma_{X_{t-tau} X_{t-tau}}^{-1}`
    (Eq. `(4)`). -/
def regMatrix {n : ℕ} (S10 S00inv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S10 * S00inv

/-- Exact Schur-complement conditional covariance `Sigma_{X_t | X_{t-tau}} = Sigma_{X_t X_t} - A Sigma_{X_t X_{t-tau}}^T`
    (corrected Eq. `(6)`). -/
def condCovExact {n : ℕ} (S11 S10 S00inv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S11 - regMatrix S10 S00inv * S10.transpose

/-- Verbatim printed Eq. `(6)` conditional covariance expression
    `Sigma_{X_{t-tau} X_{t-tau}} - A Sigma_{X_t X_{t-tau}}^T`, substituting past covariance
    `Sigma_{00}` for present covariance `Sigma_{11}`. -/
def condCovPrintedEq6 {n : ℕ} (S00 S10 S00inv : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  S00 - regMatrix S10 S00inv * S10.transpose

/-- Disconnected-model error covariance `Sigma_{E'E'} = Sigma_{EE} + (A - A') Sigma_{00} (A - A')^T`
    (Eq. `(8)`). -/
def disconnectedErrCov {n : ℕ} (See S00 A A' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  See + (A - A') * S00 * (A - A').transpose

/-- Spectral form of the conditional Gaussian KL divergence
    `(1 / 2) sum_i (log(v_i / e_i) + m_i / v_i - 1)` between full conditional covariance
    spectrum `e_i`, total residual covariance spectrum `m_i`, and disconnected model
    covariance spectrum `v_i` (Eqs. `(2)`, `(8)`, `(9)`). -/
noncomputable def gaussKLSpectral {n : ℕ} (e m v : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (Real.log (v i / e i) + m i / v i - 1)

/-- Spectral geometric integrated information `(1 / 2) log((prod_i m_i) / (prod_i e_i))`
    in nats (Eq. `(9)`). -/
noncomputable def phiGSpectral {n : ℕ} (e m : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((∏ i : Fin n, m i) / (∏ i : Fin n, e i))

/-! ## Section 2: Two-node Gaussian `Phi^G` definitions (Eqs. `(7)-(9)`) -/

/-- Explicit `2 x 2` real matrix constructor. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; c, d]

/-- Adjugate of a `2 x 2` symmetric matrix `[[e1, e12], [e12, e2]]`. -/
def adjSym2 (e1 e2 e12 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 e2 (-e12) (-e12) e1

/-- Exact `2 x 2` determinant `det(Sigma_{E'E'})` for diagonal-covariance two-node recurrent
    Gaussian system with `Sigma_EE = diag(e1, e2)`, `Sigma_00 = diag(s1, s2)`, and
    `A - A' = [[d1, a12], [a21, d2]]`. -/
def twoNodeDiagDet (e1 e2 s1 s2 a12 a21 d1 d2 : ℝ) : ℝ :=
  (disconnectedErrCov (mat2 e1 0 0 e2) (mat2 s1 0 0 s2) (mat2 d1 a12 a21 d2) 0).det

/-- Closed-form weak-coupling optimal determinant `(e1 + s2 a12^2) (e2 + s1 a21^2)` attained
    at `A' = diag(A)` (`d1 = d2 = 0`). -/
def twoNodeWeakOptDet (e1 e2 s1 s2 a12 a21 : ℝ) : ℝ :=
  (e1 + s2 * a12 ^ 2) * (e2 + s1 * a21 ^ 2)

/-- Closed-form strong-recurrent optimal determinant
    `(|a12| sqrt(e2 s2) + |a21| sqrt(e1 s1))^2`. -/
noncomputable def twoNodeStrongOptDet (e1 e2 s1 s2 a12 a21 : ℝ) : ℝ :=
  (|a12| * Real.sqrt (e2 * s2) + |a21| * Real.sqrt (e1 * s1)) ^ 2

/-! ## Section 3: Differential-entropy normalization & combinatorics (Intro, Eqs. `(9)-(10)`) -/

/-- Multivariate Gaussian differential entropy `H(M) = (1/2) ln(|2 pi e Sigma(M)|)` in nats
    for a `d`-dimensional subsystem with covariance determinant `detCov` (inline after Eq. `(10)`). -/
noncomputable def gaussDiffEntropy (d : ℕ) (detCov : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((2 * Real.pi * Real.exp 1) ^ d * detCov)

/-- Geometric integrated information `(1/2) ln(|Sigma_{E'E'}| / |Sigma_{EE}|)` in nats (Eq. `(9)`). -/
noncomputable def phiGNats (detE' detE : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (detE' / detE)

/-- Geometric integrated information `(1/2) log_2(|Sigma_{E'E'}| / |Sigma_{EE}|)` in bits (Eq. `(9)`). -/
noncomputable def phiGBits (detE' detE : ℝ) : ℝ :=
  phiGNats detE' detE / Real.log 2

/-- Normalization factor `K = min(H(M^1), H(M^2))` for a bipartition (Eq. `(10)`). -/
def normFactorK (H1 H2 : ℝ) : ℝ :=
  min H1 H2

/-- Bell triangle row step computing the next row of Bell numbers in `O(n)`. -/
def bellNextRow (prev : List ℕ) : List ℕ :=
  match prev.getLast? with
  | none => [1]
  | some last => prev.scanl (· + ·) last

/-- `n`-th row of the Bell triangle (head is `B_n`, last element is `B_{n+1}`). -/
def bellTriangleRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => bellNextRow (bellTriangleRow n)

/-- `n`-th Bell number `B_n`, counting all set partitions of an `n`-node network (Introduction). -/
def bellNum (n : ℕ) : ℕ :=
  (bellTriangleRow n).headD 1

/-- Number of unordered nontrivial bipartitions `S(n, 2) = 2^(n - 1) - 1` of an `n`-node
    network (Introduction). -/
def bipartitionCount (n : ℕ) : ℕ :=
  2 ^ (n - 1) - 1

/-! ## Section 4: Global efficiency, modularity, normalized cut, and power adjacency (Eqs. `(11)`, `(12)`, `(16)`, `(17)`) -/

/-- Global efficiency `E(G) = (1 / (n (n - 1))) sum_{i != j} (1 / d(i, j))` (Eq. `(11)`),
    parameterized by reciprocal shortest-path distances `invDist i j = 1 / d(i, j)`. -/
noncomputable def globalEfficiency (n : ℕ) (invDist : Fin n → Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else invDist i j

/-- Weighted node degree `k_i = sum_j W_{ij}` (Eq. `(12)`). -/
def nodeDegree {n : ℕ} (W : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, W i j

/-- Total adjacency sum `2 m = sum_{i,j} W_{ij} = sum_i k_i` (Eq. `(12)`). -/
def totalWeight {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, nodeDegree W i

/-- Volume / association `assoc(A, V) = sum_{i in A} k_i` of side `b` of bipartition `S`
    (Eq. `(16)`). -/
def partVol {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ i : Fin n, if S i = b then nodeDegree W i else 0

/-- Cut weight `cut(A, B) = sum_{i in A, j in B} W_{ij}` across bipartition `S` (Eq. `(16)`). -/
def bipartCut {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if S i = true ∧ S j = false then W i j else 0

/-- Newman's modularity `Q = (1 / (2 m)) sum_{ij} (W_{ij} - k_i k_j / (2 m)) delta(S_i, S_j)`
    for a bipartition `S` (Eq. `(12)`). -/
noncomputable def modularityBipart {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool) : ℝ :=
  (1 / totalWeight W) *
    ∑ i : Fin n, ∑ j : Fin n,
      if S i = S j then W i j - nodeDegree W i * nodeDegree W j / totalWeight W else 0

/-- Shi-Malik normalized cut `Ncut(A, B) = cut(A, B) / assoc(A, V) + cut(A, B) / assoc(B, V)`
    (Eq. `(16)`). -/
noncomputable def ncutBipart {n : ℕ} (W : Fin n → Fin n → ℝ) (S : Fin n → Bool) : ℝ :=
  bipartCut W S / partVol W S true + bipartCut W S / partVol W S false

/-- Unnormalized graph Laplacian action `(L x)_i = k_i x_i - sum_j W_{ij} x_j`. -/
def laplacianMulVec {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  nodeDegree W i * x i - ∑ j : Fin n, W i j * x j

/-- Graph Laplacian Dirichlet quadratic form `x^T L x = (1 / 2) sum_{i,j} W_{ij} (x_i - x_j)^2`. -/
noncomputable def laplacianQuad {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2

/-- Disconnected two-edge graph `K_2 sqcup K_2` on 4 vertices (`(0,1)` and `(2,3)`). -/
def graphTwoK2 (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- Power adjacency function `w_{ij} = ((r_{ij} + 1) / 2)^beta` mapping correlations in `[-1, 1]`
    to edge weights in `[0, 1]` (Eq. `(17)`). -/
noncomputable def powerAdj (r beta : ℝ) : ℝ :=
  ((r + 1) / 2) ^ beta

/-! ## Section 5: Coupled Rössler oscillators, MSF, and connectome generator (Eqs. `(13)-(15)`, Methods) -/

/-- `x`-component ODE of `N` Laplacian-coupled stochastic Rössler oscillators (Eq. `(13)`). -/
def rosslerXDot {N : ℕ} (w sigma : ℝ) (g : Fin N → Fin N → ℝ) (x y z : Fin N → ℝ) (i : Fin N) : ℝ :=
  -w * y i - z i - sigma * ∑ h : Fin N, g i h * x h

/-- `y`-component ODE of `N` Laplacian-coupled stochastic Rössler oscillators (Eq. `(14)`). -/
def rosslerYDot {N : ℕ} (w a d : ℝ) (x y eta : Fin N → ℝ) (i : Fin N) : ℝ :=
  w * x i + a * y i + d * eta i

/-- `z`-component ODE of `N` Laplacian-coupled stochastic Rössler oscillators (Eq. `(15)`). -/
def rosslerZDot {N : ℕ} (b c : ℝ) (x z : Fin N → ℝ) (i : Fin N) : ℝ :=
  b + (x i - c) * z i

/-- Master stability function lower coupling constant `alpha_1 = 0.186` for `x`-coupled
    Rössler oscillators (Methods, [62, 63]). -/
noncomputable def msfAlpha1 : ℝ := 186 / 1000

/-- Master stability function upper coupling constant `alpha_2 = 4.614` for `x`-coupled
    Rössler oscillators (Methods, [62, 63]). -/
noncomputable def msfAlpha2 : ℝ := 4614 / 1000

/-- MSF lower bound on coupling strength `0.186 / lambda_2` (Methods). -/
noncomputable def msfLower (lam2 : ℝ) : ℝ := msfAlpha1 / lam2

/-- MSF upper bound on coupling strength `4.614 / lambda_N` (Methods). -/
noncomputable def msfUpper (lamN : ℝ) : ℝ := msfAlpha2 / lamN

/-- Paper's midpoint coupling strength `sigma = (0.186 / lambda_2 + 4.614 / lambda_N) / 2`
    (Methods). -/
noncomputable def msfMidpoint (lam2 lamN : ℝ) : ℝ :=
  (msfLower lam2 + msfUpper lamN) / 2

/-- Verbatim Methods intra-module connection probability formula: `4.5 / n` if `n >= 4`,
    otherwise `4 / n`. -/
noncomputable def connectomePint (n : ℕ) : ℝ :=
  if 4 ≤ n then (9 / 2 : ℝ) / (n : ℝ) else (4 : ℝ) / (n : ℝ)

/-! ## The 5 Formal Statements -/

/-- Statement 1: Linear Gaussian regression, exact Schur-complement conditional covariance,
    exact Gaussian KL-divergence optimality of Eq. `(8)` & Eq. `(9)` yielding `0 <= Phi^G <= I`,
    and verbatim audits of printed Eq. `(6)` (`Sigma_{00}` substituted for `Sigma_{11}`) and
    the inline Eq. `(1)` time-index off-by-one (`m - tau + 1` vs `m - tau`). -/
def StatementLinearGaussianRegressionAndEq6Erratum : Prop :=
  (∀ (n : ℕ) (S00 S00inv S10 S11 See A' : Matrix (Fin n) (Fin n) ℝ),
    S00.IsSymm → S00 * S00inv = 1 → S00inv * S00 = 1 →
    let A := regMatrix S10 S00inv
    S11 - A * S10.transpose - S10 * A.transpose + A * S00 * A.transpose = condCovExact S11 S10 S00inv ∧
    condCovExact S11 S10 S00inv = S11 - A * S00 * A.transpose ∧
    disconnectedErrCov See S00 A A = See ∧
    disconnectedErrCov (condCovExact S11 S10 S00inv) S00 A 0 = S11 ∧
    ((∀ x : Fin n → ℝ, 0 ≤ dotProduct x (S00.mulVec x)) →
      ∀ x : Fin n → ℝ,
        dotProduct x (See.mulVec x) ≤
          dotProduct x ((disconnectedErrCov See S00 A A').mulVec x))) ∧
  (∀ (n : ℕ) (e m v : Fin n → ℝ),
    (∀ i, 0 < e i) → (∀ i, 0 < m i) → (∀ i, 0 < v i) →
    phiGSpectral e m ≤ gaussKLSpectral e m v ∧
    (gaussKLSpectral e m v = phiGSpectral e m ↔ ∀ i, v i = m i) ∧
    ((∀ i, e i ≤ m i) →
      0 ≤ phiGSpectral e m ∧ (phiGSpectral e m = 0 ↔ ∀ i, m i = e i))) ∧
  (∀ (n : ℕ) (S00 S00inv S10 S11 : Matrix (Fin n) (Fin n) ℝ),
    S00.IsSymm → S00 * S00inv = 1 → S00inv * S00 = 1 →
    let A := regMatrix S10 S00inv
    condCovPrintedEq6 S00 S10 S00inv - condCovExact S11 S10 S00inv = S00 - S11 ∧
    (condCovPrintedEq6 S00 S10 S00inv = condCovExact S11 S10 S00inv ↔ S11 = S00) ∧
    disconnectedErrCov (condCovPrintedEq6 S00 S10 S00inv) S00 A 0 = S00) ∧
  (∀ a s0 sE : ℝ, 0 < s0 → 0 < sE →
    let S00 : Matrix (Fin 1) (Fin 1) ℝ := !![s0]
    let S00inv : Matrix (Fin 1) (Fin 1) ℝ := !![s0⁻¹]
    let S10 : Matrix (Fin 1) (Fin 1) ℝ := !![a * s0]
    let S11 : Matrix (Fin 1) (Fin 1) ℝ := !![a ^ 2 * s0 + sE]
    condCovExact S11 S10 S00inv 0 0 = sE ∧
    condCovPrintedEq6 S00 S10 S00inv 0 0 = (1 - a ^ 2) * s0 ∧
    (1 < |a| → condCovPrintedEq6 S00 S10 S00inv 0 0 < 0)) ∧
  (condCovExact (!![(2 : ℝ) ^ 2 * 1 + 1] : Matrix (Fin 1) (Fin 1) ℝ) !![2] !![1] 0 0 = 1 ∧
   condCovPrintedEq6 (!![1] : Matrix (Fin 1) (Fin 1) ℝ) !![2] !![1] 0 0 = -3 ∧
   condCovExact (!![(1 / 2 : ℝ) ^ 2 * 1 + 10] : Matrix (Fin 1) (Fin 1) ℝ) !![1 / 2] !![1] 0 0 = 10 ∧
   condCovPrintedEq6 (!![1] : Matrix (Fin 1) (Fin 1) ℝ) !![1 / 2] !![1] 0 0 = 3 / 4) ∧
  (∀ m tau : ℕ, 1 ≤ tau → tau < m →
    (Finset.Icc 1 (m - tau)).card = m - tau ∧
    (Finset.Icc tau m).card = m - tau + 1 ∧
    (Finset.Icc (tau + 1) m).card = m - tau ∧
    (Finset.Icc tau m).card ≠ (Finset.Icc 1 (m - tau)).card)

/-- Statement 2: Exact closed-form solution and spontaneous symmetry-breaking phase transition
    for two-node Gaussian geometric integrated information `Phi^G` (Eqs. `(7)-(9)`):
    general `2 x 2` determinant decomposition, exact nonnegativity, exact diagonal-covariance
    global minimum across the recurrent feedback threshold `|a12 a21| sqrt(s1 s2) = sqrt(e1 e2)`,
    strict suboptimality gap of naive `A' = diag(A)` in the strong recurrent regime, and
    concrete witness at `e = s = 1, a12 = a21 = 2`. -/
def StatementTwoNodePhiGClosedFormPhaseTransition : Prop :=
  (∀ e1 e2 e12 s1 s2 s12 a11 a12 a21 a22 a'1 a'2 : ℝ,
    let SE := mat2 e1 e12 e12 e2
    let S0 := mat2 s1 s12 s12 s2
    let A := mat2 a11 a12 a21 a22
    let A' := mat2 a'1 0 0 a'2
    let D := A - A'
    (disconnectedErrCov SE S0 A A').det =
      SE.det + (adjSym2 e1 e2 e12 * D * S0 * D.transpose).trace + D.det ^ 2 * S0.det ∧
    (0 < e1 → 0 < SE.det → 0 < s1 → 0 < S0.det →
      SE.det ≤ (disconnectedErrCov SE S0 A A').det ∧
      0 ≤ (1 / 2 : ℝ) * Real.log ((disconnectedErrCov SE S0 A A').det / SE.det))) ∧
  (∀ e1 e2 s1 s2 a12 a21 : ℝ,
    0 < e1 → 0 < e2 → 0 < s1 → 0 < s2 →
    |a12 * a21| * Real.sqrt (s1 * s2) ≤ Real.sqrt (e1 * e2) →
    (∀ d1 d2 : ℝ, twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 ≤ twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2) ∧
    twoNodeDiagDet e1 e2 s1 s2 a12 a21 0 0 = twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 ∧
    (1 / 2 : ℝ) * Real.log (twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 / (e1 * e2)) =
      (1 / 2 : ℝ) * Real.log ((1 + s2 * a12 ^ 2 / e1) * (1 + s1 * a21 ^ 2 / e2))) ∧
  (∀ e1 e2 s1 s2 a12 : ℝ, 0 < e1 → 0 < e2 → 0 < s1 → 0 < s2 →
    (∀ d1 d2 : ℝ,
      e2 * (e1 + s2 * a12 ^ 2) ≤ twoNodeDiagDet e1 e2 s1 s2 a12 0 d1 d2) ∧
    (1 / 2 : ℝ) * Real.log (twoNodeDiagDet e1 e2 s1 s2 a12 0 0 0 / (e1 * e2)) =
      (1 / 2 : ℝ) * Real.log (1 + s2 * a12 ^ 2 / e1) ∧
    (1 / 2 : ℝ) * Real.log (twoNodeDiagDet e1 e2 s1 s2 0 0 0 0 / (e1 * e2)) = 0) ∧
  (∀ e1 e2 s1 s2 a12 a21 : ℝ,
    0 < e1 → 0 < e2 → 0 < s1 → 0 < s2 →
    Real.sqrt (e1 * e2) < |a12 * a21| * Real.sqrt (s1 * s2) →
    (∀ d1 d2 : ℝ,
      twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 ≤ twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2) ∧
    twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 - twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 =
      (|a12 * a21| * Real.sqrt (s1 * s2) - Real.sqrt (e1 * e2)) ^ 2 ∧
    twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 < twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 ∧
    (∃ d1 d2 : ℝ, d1 ≠ 0 ∧ d2 ≠ 0 ∧
      twoNodeDiagDet e1 e2 s1 s2 a12 a21 d1 d2 = twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 ∧
      twoNodeDiagDet e1 e2 s1 s2 a12 a21 (-d1) (-d2) = twoNodeStrongOptDet e1 e2 s1 s2 a12 a21) ∧
    (1 / 2 : ℝ) * Real.log (twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 / (e1 * e2)) =
      Real.log (|a12| * Real.sqrt (s2 / e1) + |a21| * Real.sqrt (s1 / e2))) ∧
  (twoNodeWeakOptDet 1 1 1 1 2 2 = 25 ∧
   twoNodeStrongOptDet 1 1 1 1 2 2 = 16 ∧
   twoNodeDiagDet 1 1 1 1 2 2 (Real.sqrt 3) (Real.sqrt 3) = 16 ∧
   (1 / 2 : ℝ) * Real.log (twoNodeStrongOptDet 1 1 1 1 2 2 / 1) <
     (1 / 2 : ℝ) * Real.log (twoNodeWeakOptDet 1 1 1 1 2 2 / 1))

/-- Statement 3: Differential-entropy normalization `K = min_k H(M^k)` pathologies (Eqs. `(9)-(10)`),
    log-base unit audit (`log_2` bits vs `ln` nats), scale invariance of `Phi^G` vs additive
    scale shift of `H(M)`, zero-denominator singularity, negative-`K` objective inversion,
    positive-entropy unit-rescaling MIB argmin flip, and exact Introduction combinatorial counts. -/
def StatementDifferentialEntropyNormalizationAndCombinatorics : Prop :=
  (∀ (d : ℕ) (c detE detE' detCov : ℝ), 0 < c → 0 < detE → 0 < detE' → 0 < detCov →
    phiGNats (c ^ (2 * d) * detE') (c ^ (2 * d) * detE) = phiGNats detE' detE ∧
    phiGBits (c ^ (2 * d) * detE') (c ^ (2 * d) * detE) = phiGBits detE' detE ∧
    gaussDiffEntropy d (c ^ (2 * d) * detCov) = gaussDiffEntropy d detCov + (d : ℝ) * Real.log c ∧
    (detE < detE' → 0 < phiGNats detE' detE ∧ phiGNats detE' detE < phiGBits detE' detE)) ∧
  (∀ (d : ℕ) (detCov : ℝ), 0 < detCov →
    (gaussDiffEntropy d detCov = 0 ↔ detCov = (2 * Real.pi * Real.exp 1)⁻¹ ^ d) ∧
    (gaussDiffEntropy d detCov < 0 ↔ detCov < (2 * Real.pi * Real.exp 1)⁻¹ ^ d)) ∧
  (gaussDiffEntropy 1 (1 / 25) < 0 ∧
    ∀ phi1 phi2 H1 H2 : ℝ, 0 < phi1 → phi1 < phi2 → normFactorK H1 H2 < 0 →
      phi2 / normFactorK H1 H2 < phi1 / normFactorK H1 H2 ∧
      phi1 / normFactorK H1 H2 < 0) ∧
  (let c2 := Real.sqrt (2 * Real.pi * Real.exp 1)
   let det2 := (2 * Real.pi * Real.exp 1)⁻¹
   0 < gaussDiffEntropy 1 1 ∧ 0 < gaussDiffEntropy 2 det2 ∧
   (3 / 2 : ℝ) / gaussDiffEntropy 1 1 < (2 : ℝ) / gaussDiffEntropy 2 det2 ∧
   0 < gaussDiffEntropy 1 (c2 ^ 2 * 1) ∧ 0 < gaussDiffEntropy 2 (c2 ^ 4 * det2) ∧
   (2 : ℝ) / gaussDiffEntropy 2 (c2 ^ 4 * det2) < (3 / 2 : ℝ) / gaussDiffEntropy 1 (c2 ^ 2 * 1)) ∧
  (bellNum 8 = 4140 ∧ bellNum 10 = 115975 ∧ bellNum 12 = 4213597 ∧
   bipartitionCount 20 = 524287 ∧ bipartitionCount 30 = 536870911 ∧
   (∀ n : ℕ, 13 ≤ n → 2189 < bipartitionCount n) ∧
   125 - 14 + 1 = 112)

/-- Statement 4: Global efficiency `E(G)` (Eq. `(11)`), exact Newman modularity `Q` (Eq. `(12)`)
    to Shi-Malik normalized cut `Ncut` (Eq. `(16)`) bridge identity, exact Shi-Malik Rayleigh
    quotient identity, power adjacency Eq. `(17)` properties, and verbatim audits of Methods
    spectral-clustering errata ("top `k` eigenvalues" refuted on `K_2 sqcup K_2`, negative-correlation
    un-thresholded Laplacian non-PSD witness, and `10 * 199 + 1 = 1991 != 2189 = 11 * 199`). -/
def StatementNetworkEfficiencyModularityNcutAndSpectralAudit : Prop :=
  (∀ (n : ℕ) (invDist : Fin n → Fin n → ℝ), 2 ≤ n →
    (∀ i j, i ≠ j → 0 ≤ invDist i j ∧ invDist i j ≤ 1) →
    0 ≤ globalEfficiency n invDist ∧ globalEfficiency n invDist ≤ 1) ∧
  (∀ n : ℕ, 2 ≤ n →
    globalEfficiency n (fun _ _ => 1) = 1 ∧ globalEfficiency n (fun _ _ => 0) = 0) ∧
  (∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    let invTwoClique : Fin (a + b) → Fin (a + b) → ℝ := fun i j =>
      if (i.val < a ∧ j.val < a) ∨ (a ≤ i.val ∧ a ≤ j.val) then 1 else 0
    globalEfficiency (a + b) invTwoClique =
      ((a : ℝ) * ((a : ℝ) - 1) + (b : ℝ) * ((b : ℝ) - 1)) /
        (((a + b : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) - 1)) ∧
    globalEfficiency (a + b) invTwoClique < 1) ∧
  (∀ (n : ℕ) (d1 d2 : Fin n → Fin n → ℝ), 2 ≤ n →
    (∀ i j, i ≠ j → d1 i j ≤ d2 i j) →
    (∃ i0 j0, i0 ≠ j0 ∧ d1 i0 j0 < d2 i0 j0) →
    globalEfficiency n d1 < globalEfficiency n d2) ∧
  (∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (S : Fin n → Bool),
    (∀ i j, W i j = W j i) → (∀ i j, 0 ≤ W i j) →
    0 < partVol W S true → 0 < partVol W S false →
    modularityBipart W S =
      (2 * partVol W S true * partVol W S false / (totalWeight W) ^ 2) * (1 - ncutBipart W S) ∧
    0 ≤ ncutBipart W S ∧ ncutBipart W S ≤ 2 ∧
    (0 < modularityBipart W S ↔ ncutBipart W S < 1) ∧
    -(1 / 2 : ℝ) ≤ modularityBipart W S ∧ modularityBipart W S ≤ 1 / 2 ∧
    (partVol W S true = partVol W S false →
      modularityBipart W S = (1 / 2 : ℝ) * (1 - ncutBipart W S))) ∧
  (∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (S : Fin n → Bool),
    (∀ i j, W i j = W j i) → (∀ i j, 0 ≤ W i j) →
    0 < partVol W S true → 0 < partVol W S false →
    (∀ x : Fin n → ℝ,
      ∑ i : Fin n, x i * laplacianMulVec W x i = laplacianQuad W x ∧ 0 ≤ laplacianQuad W x) ∧
    (let y : Fin n → ℝ := fun i =>
       if S i then Real.sqrt (partVol W S false / partVol W S true)
       else -Real.sqrt (partVol W S true / partVol W S false)
     (∑ i : Fin n, nodeDegree W i * y i = 0) ∧
     (∑ i : Fin n, nodeDegree W i * (y i) ^ 2 = totalWeight W) ∧
     (laplacianQuad W y / (∑ i : Fin n, nodeDegree W i * (y i) ^ 2) = ncutBipart W S))) ∧
  (let v1 : Fin 4 → ℝ := ![1, 1, 0, 0]
   let v2 : Fin 4 → ℝ := ![0, 0, 1, 1]
   let u1 : Fin 4 → ℝ := ![1, -1, 0, 0]
   let u2 : Fin 4 → ℝ := ![0, 0, 1, -1]
   let Sopt : Fin 4 → Bool := ![true, true, false, false]
   let Sbad : Fin 4 → Bool := ![true, false, true, false]
   (∀ i, laplacianMulVec graphTwoK2 v1 i = 0) ∧
   (∀ i, laplacianMulVec graphTwoK2 v2 i = 0) ∧
   (∀ i, laplacianMulVec graphTwoK2 u1 i = 2 * u1 i) ∧
   (∀ i, laplacianMulVec graphTwoK2 u2 i = 2 * u2 i) ∧
   ncutBipart graphTwoK2 Sopt = 0 ∧ modularityBipart graphTwoK2 Sopt = 1 / 2 ∧
   ncutBipart graphTwoK2 Sbad = 2 ∧ modularityBipart graphTwoK2 Sbad = -(1 / 2 : ℝ)) ∧
  ((∀ r beta : ℝ, -1 ≤ r → r ≤ 1 → 0 < beta →
      0 ≤ powerAdj r beta ∧ powerAdj r beta ≤ 1 ∧
      powerAdj (-1) beta = 0 ∧ powerAdj 1 beta = 1) ∧
   (∀ r1 r2 beta : ℝ, -1 ≤ r1 → r1 < r2 → r2 ≤ 1 → 0 < beta →
      powerAdj r1 beta < powerAdj r2 beta) ∧
   (∀ r1 r2 b1 b2 : ℝ, -1 < r1 → r1 < r2 → r2 ≤ 1 → 0 < b1 → b1 < b2 →
      powerAdj r1 b2 / powerAdj r2 b2 < powerAdj r1 b1 / powerAdj r2 b1) ∧
   (let Wneg : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else -(1 / 2 : ℝ)
    let x : Fin 2 → ℝ := ![1, -1]
    laplacianQuad Wneg x = -2 ∧ laplacianQuad Wneg x < 0 ∧
    ∀ beta : ℝ, 0 < beta → 0 < powerAdj (-(1 / 2 : ℝ)) beta) ∧
   (10 * 199 + 1 = 1991 ∧ 11 * 199 = 2189 ∧ (1991 : ℕ) ≠ 2189))

/-- Statement 5: Coupled stochastic Rössler oscillators (Eqs. `(13)-(15)`), synchronization
    manifold invariance, equilibria & phase-space contraction, Master Stability Function
    (MSF) synchronizability criterion `lambda_N / lambda_2 < 769 / 31` and disconnected cut
    singularity `lambda_2 = 0`, plus verbatim audits of the Methods connectome generator errata
    (`p_int > 1` for `n <= 4`, Hebbian target vector `y` slice-length overflow `l + 2 != l`,
    middle-vector endpoint mismatch, and nonpositive tail slice `8 - q <= 0` for `q >= 8`). -/
def StatementCoupledRosslerMSFAndConnectomeErrata : Prop :=
  (∀ (N : ℕ) (w sigma x0 : ℝ) (g : Fin N → Fin N → ℝ) (y z : Fin N → ℝ) (i : Fin N),
    (∀ k, ∑ h : Fin N, g k h = 0) →
    rosslerXDot w sigma g (fun _ => x0) y z i = -w * y i - z i) ∧
  (∀ w a b c : ℝ, 0 < w → 0 < a → 0 < b → 0 < c → 4 * a * b < c ^ 2 * w ^ 2 →
    (∀ x y z : ℝ,
      (-w * y - z = 0 ∧ w * x + a * y = 0 ∧ b + (x - c) * z = 0) ↔
      (y = -(w / a) * x ∧ z = (w ^ 2 / a) * x ∧ w ^ 2 * x ^ 2 - c * w ^ 2 * x + a * b = 0)) ∧
    (∃ x1 x2 : ℝ, 0 < x1 ∧ x1 < x2 ∧ x2 < c ∧
      x1 + x2 = c ∧ x1 * x2 = a * b / w ^ 2 ∧
      w ^ 2 * x1 ^ 2 - c * w ^ 2 * x1 + a * b = 0 ∧
      w ^ 2 * x2 ^ 2 - c * w ^ 2 * x2 + a * b = 0)) ∧
  (∃ x1 : ℝ, 0 < x1 ∧ x1 < 1 / 100 ∧
    (10 : ℝ) ^ 2 * x1 ^ 2 - 9 * (10 : ℝ) ^ 2 * x1 + (1 / 5 : ℝ) * (1 / 5 : ℝ) = 0 ∧
    (1 / 5 : ℝ) + x1 - 9 < 0) ∧
  (msfAlpha2 / msfAlpha1 = 769 / 31 ∧
   ∀ lam2 lamN : ℝ, 0 < lam2 → lam2 ≤ lamN →
    ((∃ sigma : ℝ, msfLower lam2 < sigma ∧ sigma < msfUpper lamN) ↔ lamN / lam2 < 769 / 31) ∧
    (lamN / lam2 < 769 / 31 →
      msfLower lam2 < msfMidpoint lam2 lamN ∧ msfMidpoint lam2 lamN < msfUpper lamN ∧
      ∀ lam : ℝ, lam2 ≤ lam → lam ≤ lamN →
        msfAlpha1 < msfMidpoint lam2 lamN * lam ∧ msfMidpoint lam2 lamN * lam < msfAlpha2) ∧
    (769 / 31 < lamN / lam2 →
      msfUpper lamN < msfMidpoint lam2 lamN ∧ msfMidpoint lam2 lamN < msfLower lam2)) ∧
  (∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (S : Fin n → Bool),
    (∀ i j, W i j = W j i) → (∀ i j, 0 ≤ W i j) →
    (∃ i, S i = true) → (∃ j, S j = false) → bipartCut W S = 0 →
    ∃ v : Fin n → ℝ, (∃ i j, v i ≠ v j) ∧ (∑ i : Fin n, v i = 0) ∧ laplacianQuad W v = 0) ∧
  ((∀ n : ℕ, 1 ≤ n → n ≤ 4 → 1 < connectomePint n) ∧
   (∀ n : ℕ, 1 ≤ n → (connectomePint n ≤ 1 ↔ 5 ≤ n)) ∧
   (∀ f l : ℝ, f / 4 + (f - f / 4 + 1) + (l - f + 1) = l + 2 ∧
      f / 4 + (f - f / 4 + 1) + (l - f + 1) ≠ l) ∧
   (∀ w Z : ℝ, 1 < w →
      1 + (w - 1) * (Z / w) = Z + 1 - Z / w ∧
      (1 + (w - 1) * (Z / w) = Z ↔ Z = w) ∧
      1 + (w - 1) * ((Z - 1) / (w - 1)) = Z) ∧
   (∀ f q : ℝ, let l := f - q + 7; l - f + 1 = 8 - q ∧ (8 ≤ q → l - f + 1 ≤ 0)))

theorem nonvacuous :
    ∃ (e1 e2 s1 s2 a12 a21 : ℝ),
      0 < e1 ∧ 0 < e2 ∧ 0 < s1 ∧ 0 < s2 ∧
      twoNodeWeakOptDet e1 e2 s1 s2 a12 a21 = 25 ∧
      twoNodeStrongOptDet e1 e2 s1 s2 a12 a21 = 16 ∧
      msfAlpha2 / msfAlpha1 = 769 / 31 ∧
      connectomePint 4 = 9 / 8 ∧
      bipartitionCount 20 = 524287 := by
  refine ⟨1, 1, 1, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold twoNodeWeakOptDet; norm_num
  · unfold twoNodeStrongOptDet; norm_num
  · unfold msfAlpha1 msfAlpha2; norm_num
  · unfold connectomePint; norm_num
  · unfold bipartitionCount; norm_num

end BioProblems.LargeBrainNetworkInfoIntegration
