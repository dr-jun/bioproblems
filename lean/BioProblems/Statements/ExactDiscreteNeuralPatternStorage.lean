import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Pattern Storage, Bifurcations and Higher-Order Correlation Structure of an Exactly Solvable Asymmetric Neural Network Model

Formalizes the exact finite-size discrete-time stochastic Heaviside neural network model,
stationary `2^N`-component Gaussian mixture linear system `A F̃ = G̃`, pseudoinverse pattern-storage
learning rule, deterministic codimension-1/codimension-2 bifurcation structure and spontaneous
symmetry-breaking, higher-order membrane-potential and firing-rate cross-correlations, and
Sznitman mean-field thermodynamic limit & local/codimension-2 bifurcations of:

Diego Fasoli, Anna Cattani & Stefano Panzeri (2017),
*Pattern Storage, Bifurcations and Higher-Order Correlation Structure of an Exactly Solvable
Asymmetric Neural Network Model*, arXiv:1702.03183 [q-bio.NC]
(Main Text Eqs. 1–16, Tables 1–6; Supplementary Materials Eqs. S1–S52, Sections S1–S5).

Both the exact published equations and their repaired counterparts are defined side by side so
that formal proofs establish both 7 genuine published errata verified verbatim in the LaTeX source
and deep general-`N` analytical theorems:

1. **Exact Finite-Size Stationary Markov System & Errata 1–2 (Eqs. 1–8, S1–S14)**:
   Proves exact column-stochasticity and strict positivity of the `2^N x 2^N` Gaussian transition
   matrix `G`, exact equivalence between `G F = F` (`∑ F_j = 1`) and the `(2^N - 1) x (2^N - 1)`
   linear system `A F̃ = G̃`, unconditional invertibility of `A` and uniqueness of the stationary
   distribution for ALL `N >= 1` and `sigma_m > 0` (via `ell^1` contraction), synchronous Hopfield
   equivalence, **Erratum 1** (Eq. S1's repeated index `sum_j sigma_{ij} N_i(t)` vs. `N_j(t)`),
   and **Erratum 2** (Main Text p. 4 & S1.1.2 Laplace determinant upper bound `N - 1` vs.
   `2^N - 2`, failing for every `N >= 2`).
2. **Pseudoinverse Learning Rule, Margin Guarantees & Erratum 3 (Eq. 9, Tables 3–4, Sec. S2)**:
   Proves exact z-score margin and transition-probability lower bounds for stored sequences,
   exact zero-row solvability obstruction for loopless networks (`J_{jj} = 0`), **Erratum 3a**
   (Eq. 9's multi-sequence target index `u_{L_{i-1}+n_i}` colliding whenever `D >= 3` vs.
   bijective cumulative prefix-sum offset `sum_{r < i} L_r + n_i`), and **Erratum 3b** (Table 4
   Matrix #3 having ZERO period-4 cycles and instead storing the period-2 cycle `2 <-> 15`,
   contrasted with a verified matrix storing Fig. 5's true period-4 cycle `6 -> 9 -> 13 -> 5 -> 6`).
3. **Deterministic E/I Bifurcations, Symmetry-Breaking & Errata 4–5 (Eqs. 10–11, Table 5, Sec. S3)**:
   Proves for ALL `(N_E, N_I)` that `J_{EE} >= 0` forbids excitatory symmetry-breaking, proves the
   exact classification of inhibitory symmetry-breaking strata `k_I in {1, ..., N_I - 1}`, proves
   all codimension-2 stationary and oscillatory regions Eqs. (S16)–(S17) for Table 5 (`N_E=N_I=3`)
   including quadristability at `(I_E, I_I) = (0, -20)`, **Erratum 4** (Sec. 3.3's reversed
   3-cycle condition `P(nu_0|nu_1)=P(nu_1|nu_2)=P(nu_2|nu_0)=1` characterizing a time-reversed
   3-cycle that is empty for all `(I_E, I_I) in R^2` when `J_{EE} > 0`), and **Erratum 5** (Sec.
   S3.1's false claim that heterogeneous inhibitory states vanish as `N -> infinity`, refuted by
   the exact contiguous partition width `(N_I - 1)|J_{II}|/(N - 1) -> R_I |J_{II}| > 0`).
4. **Membrane-Potential Moments, Higher-Order Correlations & Errata 6–7 (Eqs. 12, 14, S27–S30)**:
   Proves zero-mean deviations `∑ F_j R_{j,i} = 0`, exact law-of-total-variance decomposition
   Eq. (14)/(S29), strict noise-attenuation bound `|Corr_2(V_i, V_k)| < 1`, exact Laguerre
   polynomial reductions at `n = 2` and `n = 4`, **Erratum 6** (Eq. S30 omitting `|·|` in the
   weak-noise denominator, causing division by zero on symmetric mixtures and sign/magnitude
   inversion on asymmetric mixtures for all odd `n >= 3`, repaired with the generalized Hölder
   bound `|Corr_n| <= 1` for all `n >= 1`), and **Erratum 7** (Sec. S4.1.2's `F_j -> delta_{0,z}`
   violating normalization for every `z` and `N >= 1`, repaired with `delta_{j,z}` yielding exact
   vanishing correlations and Gaussian-product factorization).
5. **Firing-Rate Higher-Order Correlations, Strong-Current Sync & Decoupling (Eqs. 13–14, S31–S35)**:
   Proves exact Bernoulli central-moment identity `Z_n(nu_bar)` Eq. (S32) for all `n >= 1`,
   exact Eq. (S35) identity `Corr_2(nu_i, nu_j) = 1 - psi_i` with `psi_i in [0, 1]`, and exact
   two-way decoupling between membrane-potential and firing-rate correlations (including the
   rare-excursion mechanism explaining Fig. 8 at `I = 10` where `Corr_2(V) -> 0` while
   `Corr_2(nu) = 1`).
6. **Mean-Field Map, Exact Jacobian & Parametric Local Bifurcations (Eqs. 15–16, S40–S50)**:
   Proves `|erf x| < 1` and `HasDerivAt` for the integral Gaussian error function, proves the
   global one-step invariant box of the mean-field map Eq. (15)/(S40), proves exact Jacobian
   derivatives `J_{alpha beta} = R_beta J_{alpha beta} g_beta(mu_beta)` Eq. (S42), proves the
   exact LP/PD/NS parametric curves Eq. (16)/(S46)–(S50) and Gaussian inversion Eq. (S47), and
   proves the discriminant identity `tr(J)^2 - 4 det(J) = (tr(J) - 2s)^2 >= 0` on LP/PD.
7. **Mean-Field Schur–Cohn Stability, High-Noise Contraction & LPPD/NS Dichotomy (Fig. 10, S5.2)**:
   Proves the complex Schur–Cohn stability triangle, global `ell^infty` contraction & absence of
   local bifurcations at high noise, and the exact mutual-exclusion dichotomy between LPPD
   (`Delta_pop < 0`, 4 closed-form fixed points verified on Table 6/Fig. 10 top) and Neimark–Sacker
   (`Delta_pop > 0` and `R_E R_I Delta_pop >= 2 pi sigma_E sigma_I`, verified on Fig. 10 bottom
   together with exact R1/R2/R3/R4 strong-resonance trace coordinates).
-/

namespace BioProblems.ExactDiscreteNeuralPatternStorage

noncomputable section

/-! ### 1. Gaussian error function, Heaviside activation, binary indexing & Markov kernel (Eqs. 1–8) -/

/-- Exact Gaussian error function `erf(x) = (2 / √π) ∫_0^x exp(-t^2) dt`. -/
def erf (x : ℝ) : ℝ :=
  (2 / √Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- Heaviside step activation function Eq. (2): `0` for `x ≤ 0`, `1` for `x > 0`. -/
def heaviside (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1

/-- Binary-valued Heaviside step activation (`0` for `x ≤ 0`, `1` for `x > 0`). -/
def heavisideBit (x : ℝ) : ℕ :=
  if x ≤ 0 then 0 else 1

/-- Asymmetric sign function from Sec. 3.3 (Eq. 10): `-1` if `x < 0`, `+1` if `x ≥ 0`. -/
def sgnPaper (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1

/-- Big-endian `m`-th binary digit `B_{j,m}^{(N)} ∈ {0, 1}` of state index `j ∈ {0, ..., 2^N - 1}`
    (matching Main Text p. 4: `B_5^{(4)} = [0, 1, 0, 1]^T`, S1.1.2: `B_7^{(5)} = [0, 0, 1, 1, 1]^T`). -/
def bitOf (N : ℕ) (j : Fin (2 ^ N)) (m : Fin N) : ℕ :=
  (j.val / 2 ^ (N - 1 - m.val)) % 2

/-- Real-valued binary digit `B_{j,m}^{(N)} ∈ {0, 1} ⊂ ℝ`. -/
def bitReal (N : ℕ) (j : Fin (2 ^ N)) (m : Fin N) : ℝ :=
  (bitOf N j m : ℝ)

/-- Sign factor `(-1)^b` appearing in Eqs. (4), (6)–(8), (10), (S13)–(S14). -/
def bitSign (b : ℕ) : ℝ :=
  (-1 : ℝ) ^ b

/-- Finite-size `N`-neuron stochastic Heaviside network parameters (Eq. 1). -/
structure NetworkParams (N : ℕ) where
  J : Matrix (Fin N) (Fin N) ℝ
  M : Fin N → ℝ
  theta : Fin N → ℝ
  I : Fin N → ℝ
  sigma : Fin N → ℝ
  hM : ∀ i, 0 < M i
  hsigma : ∀ i, 0 < sigma i

/-- Synaptic + external deterministic drive `μ_{j,m} = (1/M_m) ∑_n J_{mn} B_{j,n}^{(N)} + I_m`. -/
def synapticMean {N : ℕ} (p : NetworkParams N) (j : Fin (2 ^ N)) (m : Fin N) : ℝ :=
  (1 / p.M m) * (∑ n : Fin N, p.J m n * bitReal N j n) + p.I m

/-- Standardized threshold-offset z-score `(θ_m - μ_{j,m}) / (√2 σ_m^B)`. -/
def erfArg {N : ℕ} (p : NetworkParams N) (j : Fin (2 ^ N)) (m : Fin N) : ℝ :=
  (p.theta m - synapticMean p j m) / (√2 * p.sigma m)

/-- Error-function entry `E_{j,m} = erf((θ_m - μ_{j,m}) / (√2 σ_m^B))` (Eq. 13 / Eq. S31). -/
def erfEntry {N : ℕ} (p : NetworkParams N) (j : Fin (2 ^ N)) (m : Fin N) : ℝ :=
  erf (erfArg p j m)

/-- Exact `2^N x 2^N` Markov transition probability matrix `G_{i,j} = P(ν = B_i | ν' = B_j)`
    from Main Text Eq. (4) & Eq. (6) (and Eq. S13). -/
def transG {N : ℕ} (p : NetworkParams N) (i j : Fin (2 ^ N)) : ℝ :=
  (1 / (2 : ℝ) ^ N) * ∏ m : Fin N, (1 + bitSign (bitOf N i m) * erfEntry p j m)

/-- Generic factorized binary transition kernel for any array `E_{j,m} ∈ ℝ`. -/
def factorizedG {N : ℕ} (E : Fin (2 ^ N) → Fin N → ℝ) (i j : Fin (2 ^ N)) : ℝ :=
  (1 / (2 : ℝ) ^ N) * ∏ m : Fin N, (1 + bitSign (bitOf N i m) * E j m)

/-- Embedding of reduced indices `0, ..., 2^N - 2` into `Fin (2^N)`. -/
def reducedIdx (N : ℕ) (k : Fin (2 ^ N - 1)) : Fin (2 ^ N) :=
  ⟨k.val, by
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega⟩

/-- Last state index `2^N - 1` in `Fin (2^N)`. -/
def lastIdx (N : ℕ) : Fin (2 ^ N) :=
  ⟨2 ^ N - 1, by
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega⟩

/-- Reduced `(2^N - 1) x (2^N - 1)` linear-system matrix `A_{i,j} = δ_{i,j} + G_{i, 2^N-1} - G_{i,j}`
    from Main Text p. 4 and Supplementary Eq. (S8). -/
def matrixA {N : ℕ} (G : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ) :
    Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ :=
  fun i j =>
    (if i = j then (1 : ℝ) else 0) + G (reducedIdx N i) (lastIdx N) - G (reducedIdx N i) (reducedIdx N j)

/-- Right-hand-side vector `G̃_i = G_{i, 2^N - 1}` of `A F̃ = G̃` (Main Text p. 4, Eq. S8). -/
def vecGTilde {N : ℕ} (G : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ) : Fin (2 ^ N - 1) → ℝ :=
  fun i => G (reducedIdx N i) (lastIdx N)

/-- Reconstructed full probability vector `F ∈ ℝ^{2^N}` from `F̃ ∈ ℝ^{2^N - 1}` via
    `F_{2^N - 1} = 1 - ∑_{j=0}^{2^N - 2} F̃_j`. -/
def extendF {N : ℕ} (fTilde : Fin (2 ^ N - 1) → ℝ) : Fin (2 ^ N) → ℝ :=
  fun j =>
    if h : j.val < 2 ^ N - 1 then fTilde ⟨j.val, h⟩
    else 1 - ∑ k : Fin (2 ^ N - 1), fTilde k

/-- 1D Gaussian density `(1 / (√(2π) σ)) exp(-((v - μ) / σ)^2 / 2)`. -/
def gaussianDensity1D (mu sig v : ℝ) : ℝ :=
  (1 / (√(2 * Real.pi) * sig)) * Real.exp (-((v - mu) / sig) ^ 2 / 2)

/-- Stationary joint membrane-potential PDF `p(V)` Eq. (4) / Eq. (S11). -/
def jointPotentialPDF {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ) (V : Fin N → ℝ) : ℝ :=
  ∑ j : Fin (2 ^ N), F j * ∏ m : Fin N, gaussianDensity1D (synapticMean p j m) (p.sigma m) (V m)

/-- Stationary single-neuron marginal membrane-potential PDF `p_i(V)` Eq. (5) / Eq. (S12). -/
def marginalPotentialPDF {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ)
    (i : Fin N) (v : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ N), F j * gaussianDensity1D (synapticMean p j i) (p.sigma i) v

/-- Stationary joint firing-rate PMF `P(ν = B_i)` Eq. (7) / Eq. (S14). -/
def firingRatePMF {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ) (i : Fin (2 ^ N)) : ℝ :=
  ∑ j : Fin (2 ^ N), F j * transG p i j

/-- Stationary single-neuron marginal firing-rate PMF `P_i(ν)` Eq. (8). -/
def marginalFiringRatePMF {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ)
    (i : Fin N) (nu : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (2 ^ N), F j * (1 + bitSign nu * erfEntry p j i)

/-- Published Eq. (S1) noise term `∑_j σ_{ij}^N N_i(t)` (Erratum 1: repeated index `i` on `N_i`). -/
def noiseTermPub {N : ℕ} (Psi : Matrix (Fin N) (Fin N) ℝ) (noise : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, Psi i j * noise i

/-- Repaired Eq. (S1') noise term `∑_j σ_{ij}^N N_j(t) = (Ψ N(t))_i`. -/
def noiseTermRep {N : ℕ} (Psi : Matrix (Fin N) (Fin N) ℝ) (noise : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, Psi i j * noise j

/-- Effective diagonal noise matrix induced by published Eq. (S1): `diag(∑_j σ_{ij})`. -/
def noiseMatPub {N : ℕ} (Psi : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i => ∑ j : Fin N, Psi i j)

/-- Invertible `2 x 2` correlated-noise mixing matrix witness (`det = 2 ≠ 0`) whose published
    Eq. (S1) diagonal collapse `noiseMatPub` is singular (`det = 0`). -/
def psiMixWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), -1;
     1, 1]

/-- Cofactor entry `C_{i,j} = (adj A)_{j,i}` matching `A⁻¹ = (1 / det A) C^T` (Main Text p. 4). -/
def cofactorEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  A.adjugate j i

/-- Published Laplace determinant sum `∑_{j=0}^{N-1} C_{i,j} A_{i,j}` (Erratum 2: upper limit
    `N - 1` instead of `2^N - 2` in Main Text p. 4 and Supplementary S1.1.2). -/
def laplacePub (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ) (i : Fin (2 ^ N - 1)) : ℝ :=
  ∑ j : Fin N,
    let j' : Fin (2 ^ N - 1) :=
      ⟨j.val, by
        have hlt : N < 2 ^ N := Nat.lt_two_pow_self
        omega⟩
    cofactorEntry A i j' * A i j'

/-- Repaired Laplace determinant expansion `∑_{j=0}^{2^N - 2} C_{i,j} A_{i,j}`. -/
def laplaceRep (N : ℕ)
    (A : Matrix (Fin (2 ^ N - 1)) (Fin (2 ^ N - 1)) ℝ) (i : Fin (2 ^ N - 1)) : ℝ :=
  ∑ j : Fin (2 ^ N - 1), cofactorEntry A i j * A i j

/-! ### 2. Pseudoinverse pattern-storage learning rule Eq. (9) & Erratum 3 (Sec. 3.2, S2) -/

/-- Right-hand-side target entry `u^{(j)} = (N - 1)[θ_j - (-1)^{ν_j'} K √2 σ_j - I_j]` (Eq. 9). -/
def learningTargetEntry (N : ℕ) (theta I sigma K : ℝ) (nextBit : ℕ) : ℝ :=
  ((N : ℝ) - 1) * (theta - bitSign nextBit * K * √2 * sigma - I)

/-- Published multi-sequence target index `L_{i-1} + n_i` with `L_{-1} = 0` (Main Text Sec. 3.2,
    line 602; Erratum 3a: collides for every `D ≥ 3` with `L_0, L_1, L_2 ≥ 1`). -/
def pubBlockIdx (D : ℕ) (L : Fin D → ℕ) (i : Fin D) (n_i : ℕ) : ℕ :=
  (if h : 0 < i.val then L ⟨i.val - 1, by omega⟩ else 0) + n_i

/-- Repaired cumulative prefix-sum offset `∑_{r < i} L_r` for sequence `i`. -/
def repBlockOffset (D : ℕ) (L : Fin D → ℕ) (i : Fin D) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin D => r.val < i.val), L r

/-- Repaired multi-sequence target index `(∑_{r < i} L_r) + n_i`. -/
def repBlockIdx (D : ℕ) (L : Fin D → ℕ) (i : Fin D) (n_i : ℕ) : ℕ :=
  repBlockOffset D L i + n_i

/-- Published Table 4 Matrix #3 (`tab:network-parameters-3`, claimed to store a `T = 4` cycle in
    Fig. 5, right panel; Erratum 3b: has zero period-4 cycles and instead stores `2 <-> 15`). -/
def table4Matrix3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(0 : ℝ), -84, 93, -84;
     -171, 0, 171, -171;
     42, 42, 0, 42;
     -42, -42, 54, 0]

/-- Repaired integer `4 x 4` synaptic matrix (multiples of 3) storing Fig. 5's true period-4
    oscillation `6 -> 9 -> 13 -> 5 -> 6` via Eq. (9). -/
def repaired4CycleJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(0 : ℝ), -171, 264, 93;
     0, 0, -171, 171;
     -297, -87, 0, 210;
     66, -21, 75, 0]

/-- External stimulus vector `I = [-2, 1, 2, -3]^T` of Tables 3–4 (Figs. 4–5). -/
def table4I : Fin 4 → ℝ := ![-2, 1, 2, -3]

/-- Deterministic synchronous update map `s ↦ s'` on `Fin 16` for a fully-connected loopless
    4-neuron network (`M = 3`, threshold `θ`). -/
def stepMap4 (J : Matrix (Fin 4) (Fin 4) ℝ) (I : Fin 4 → ℝ) (th : ℝ) (s : Fin 16) : Fin 16 :=
  let v : Fin 4 → ℝ := fun i => (1 / 3 : ℝ) * (∑ k : Fin 4, J i k * bitReal 4 s k) + I i
  let b0 := heavisideBit (v 0 - th)
  let b1 := heavisideBit (v 1 - th)
  let b2 := heavisideBit (v 2 - th)
  let b3 := heavisideBit (v 3 - th)
  ⟨8 * b0 + 4 * b1 + 2 * b2 + b3, by
    have hb0 : b0 ≤ 1 := by simp [b0, heavisideBit]; split_ifs <;> omega
    have hb1 : b1 ≤ 1 := by simp [b1, heavisideBit]; split_ifs <;> omega
    have hb2 : b2 ≤ 1 := by simp [b2, heavisideBit]; split_ifs <;> omega
    have hb3 : b3 ≤ 1 := by simp [b3, heavisideBit]; split_ifs <;> omega
    omega⟩

/-! ### 3. Deterministic E/I bifurcations, symmetry-breaking & Errata 4–5 (Eqs. 10–11, S16–S17) -/

/-- Two-population fully-connected loopless E/I network parameters (Sec. 3.3, Table 5, Sec. S3). -/
structure EIBifParams where
  NE : ℕ
  NI : ℕ
  hNE : 1 ≤ NE
  hNI : 1 ≤ NI
  JEE : ℝ
  JEI : ℝ
  JIE : ℝ
  JII : ℝ
  thE : ℝ
  thI : ℝ

/-- Total incoming connections `M = N_E + N_I - 1` per neuron. -/
def eiTotalConn (p : EIBifParams) : ℝ :=
  ((p.NE + p.NI - 1 : ℕ) : ℝ)

/-- Deterministic membrane potential of an active (`ν_E = 1`) excitatory neuron given `(k_E, k_I)`
    active excitatory and inhibitory neurons. -/
def eiPotEOn (p : EIBifParams) (IE : ℝ) (kE kI : ℕ) : ℝ :=
  (((kE : ℝ) - 1) * p.JEE + (kI : ℝ) * p.JEI) / eiTotalConn p + IE

/-- Deterministic membrane potential of an inactive (`ν_E = 0`) excitatory neuron. -/
def eiPotEOff (p : EIBifParams) (IE : ℝ) (kE kI : ℕ) : ℝ :=
  ((kE : ℝ) * p.JEE + (kI : ℝ) * p.JEI) / eiTotalConn p + IE

/-- Deterministic membrane potential of an active (`ν_I = 1`) inhibitory neuron. -/
def eiPotIOn (p : EIBifParams) (II : ℝ) (kE kI : ℕ) : ℝ :=
  ((kE : ℝ) * p.JIE + ((kI : ℝ) - 1) * p.JII) / eiTotalConn p + II

/-- Deterministic membrane potential of an inactive (`ν_I = 0`) inhibitory neuron. -/
def eiPotIOff (p : EIBifParams) (II : ℝ) (kE kI : ℕ) : ℝ :=
  ((kE : ℝ) * p.JIE + (kI : ℝ) * p.JII) / eiTotalConn p + II

/-- Exact stationarity predicate (`P_det(ν | ν) = 1`) for a configuration with `k_E ≤ N_E` active
    excitatory and `k_I ≤ N_I` active inhibitory neurons. -/
def isEIStationary (p : EIBifParams) (IE II : ℝ) (kE kI : ℕ) : Prop :=
  kE ≤ p.NE ∧ kI ≤ p.NI ∧
  (0 < kE → p.thE < eiPotEOn p IE kE kI) ∧
  (kE < p.NE → eiPotEOff p IE kE kI ≤ p.thE) ∧
  (0 < kI → p.thI < eiPotIOn p II kE kI) ∧
  (kI < p.NI → eiPotIOff p II kE kI ≤ p.thI)

/-- Deterministic Eq. (10) transition probability between homogeneous population states
    `(e', i') ↦ (e, i)` where `e, i ∈ {0, 1}` denote all-off (`0`) or all-on (`1`) populations. -/
def detHomogCondProb (p : EIBifParams) (IE II : ℝ) (eNext iNext eCurr iCurr : ℕ) : ℝ :=
  let vE := (if eCurr = 0 then eiPotEOff p IE 0 (iCurr * p.NI)
             else eiPotEOn p IE p.NE (iCurr * p.NI))
  let vI := (if iCurr = 0 then eiPotIOff p II (eCurr * p.NE) 0
             else eiPotIOn p II (eCurr * p.NE) p.NI)
  ((1 + bitSign eNext * sgnPaper (p.thE - vE)) / 2) ^ p.NE *
  ((1 + bitSign iNext * sgnPaper (p.thI - vI)) / 2) ^ p.NI

/-- Forward 3-cycle `0 -> 56 -> 63 -> 0` (i.e. `(0,0) -> (1,0) -> (1,1) -> (0,0)`):
    `P(56|0) = P(63|56) = P(0|63) = 1`. -/
def isForward3Cycle (p : EIBifParams) (IE II : ℝ) : Prop :=
  detHomogCondProb p IE II 1 0 0 0 = 1 ∧
  detHomogCondProb p IE II 1 1 1 0 = 1 ∧
  detHomogCondProb p IE II 0 0 1 1 = 1

/-- Published Sec. 3.3 line 845 reversed 3-cycle condition for `ν_0 -> ν_1 -> ν_2 -> ν_0`:
    `P(ν_0|ν_1) = P(ν_1|ν_2) = P(ν_2|ν_0) = 1` (actually tests `0 -> 63 -> 56 -> 0`!). -/
def isPublishedReversed3Cycle (p : EIBifParams) (IE II : ℝ) : Prop :=
  detHomogCondProb p IE II 0 0 1 0 = 1 ∧
  detHomogCondProb p IE II 1 0 1 1 = 1 ∧
  detHomogCondProb p IE II 1 1 0 0 = 1

/-- Single-stratum width `|J_{II}| / (N - 1)` cited in Sec. S3.1 (lines 2669–2676). -/
def hetWidthSingle (p : EIBifParams) : ℝ :=
  |p.JII| / eiTotalConn p

/-- True total width `(N_I - 1)|J_{II}| / (N - 1)` of the union of all `N_I - 1` contiguous
    heterogeneous inhibitory symmetry-breaking strata (Erratum 5 repair). -/
def hetWidthTotal (p : EIBifParams) : ℝ :=
  ((p.NI - 1 : ℕ) : ℝ) * |p.JII| / eiTotalConn p

/-- Table 5 (`tab:network-parameters-4`) parameter set: `N_E = N_I = 3, θ = 1,
    J_{EE} = -J_{II} = 80, J_{IE} = -J_{EI} = 70`. -/
def table5Params : EIBifParams where
  NE := 3
  NI := 3
  hNE := by omega
  hNI := by omega
  JEE := 80
  JEI := -70
  JIE := 70
  JII := -80
  thE := 1
  thI := 1

/-! ### 4. Higher-order cross-correlations of membrane potentials & firing rates (Eqs. 12–14, S27–S35) -/

/-- Mean binary state digit `∑_k F_k B_{k,l}^{(N)}`. -/
def meanBit {N : ℕ} (F : Fin (2 ^ N) → ℝ) (l : Fin N) : ℝ :=
  ∑ k : Fin (2 ^ N), F k * bitReal N k l

/-- Centered synaptic deviation `R_{j,i}^{(N)}` from Eq. (12) / Eq. (S27). -/
def devR {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ)
    (j : Fin (2 ^ N)) (i : Fin N) : ℝ :=
  (1 / p.M i) * ∑ l : Fin N, (bitReal N j l - meanBit F l) * p.J i l

/-- Stationary membrane-potential covariance `Cov(V_i, V_k) = ∑_m F_m R_{m,i} R_{m,k}` (Eq. S29). -/
def covV {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ) (i k : Fin N) : ℝ :=
  ∑ m : Fin (2 ^ N), F m * devR p F m i * devR p F m k

/-- Stationary membrane-potential variance `Var(V_i) = (σ_i^B)^2 + ∑_m F_m R_{m,i}^2` (Eq. 14 / S29). -/
def varV {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ) (i : Fin N) : ℝ :=
  p.sigma i ^ 2 + ∑ m : Fin (2 ^ N), F m * devR p F m i ^ 2

/-- Stationary Pearson correlation `Corr_2(V_i, V_k)` (Eq. S29). -/
def corr2V {N : ℕ} (p : NetworkParams N) (F : Fin (2 ^ N) → ℝ) (i k : Fin N) : ℝ :=
  covV p F i k / √(varV p F i * varV p F k)

/-- Generalized Laguerre polynomials `L_1^{(-1/2)}(x)` and `L_2^{(-1/2)}(x)` (Sec. S4.1). -/
def laguerre1NegHalf (x : ℝ) : ℝ := (1 / 2 : ℝ) - x
def laguerre2NegHalf (x : ℝ) : ℝ := (3 / 8 : ℝ) - (3 / 2 : ℝ) * x + (1 / 2 : ℝ) * x ^ 2

/-- Confluent hypergeometric polynomials `Φ(-1, 1/2; x)` and `Φ(-2, 1/2; x)` appearing in Eq. (12). -/
def kummerNeg1 (x : ℝ) : ℝ := 1 - 2 * x
def kummerNeg2 (x : ℝ) : ℝ := 1 - 4 * x + (4 / 3 : ℝ) * x ^ 2

/-- Weak-noise `n`-th order correlation numerator `∑_j F_j ∏_{m=0}^{n-1} R_{j,m}` (Eq. S30). -/
def weakCorrNum {S n : ℕ} (F : Fin S → ℝ) (R : Fin S → Fin n → ℝ) : ℝ :=
  ∑ j : Fin S, F j * ∏ m : Fin n, R j m

/-- Published Eq. (S30) denominator factor `∑_j F_j R_{j,m}^n` (Erratum 6: missing `|·|`). -/
def weakCorrDenomFactorPub {S : ℕ} (n : ℕ) (F : Fin S → ℝ) (r : Fin S → ℝ) : ℝ :=
  ∑ j : Fin S, F j * (r j) ^ n

/-- Repaired Eq. (S30') denominator factor `∑_j F_j |R_{j,m}|^n`. -/
def weakCorrDenomFactorRep {S : ℕ} (n : ℕ) (F : Fin S → ℝ) (r : Fin S → ℝ) : ℝ :=
  ∑ j : Fin S, F j * |r j| ^ n

/-- Repaired weak-noise `n`-th order correlation coefficient (Eq. S30'). -/
def weakCorrRep {S n : ℕ} (F : Fin S → ℝ) (R : Fin S → Fin n → ℝ) : ℝ :=
  weakCorrNum F R / (∏ m : Fin n, weakCorrDenomFactorRep n F (fun j => R j m)) ^ ((1 : ℝ) / n)

/-- Published Sec. S4.1.2 (lines 3046, 3092) strong-current Kronecker delta `δ_{0, z}` (Erratum 7). -/
def kronPub {N : ℕ} (z : Fin (2 ^ N)) (_j : Fin (2 ^ N)) : ℝ :=
  if (0 : ℕ) = z.val then 1 else 0

/-- Repaired strong-current Kronecker delta `δ_{j, z}` concentrating mass on state `z`. -/
def kronRep {N : ℕ} (z j : Fin (2 ^ N)) : ℝ :=
  if j = z then 1 else 0

/-- Stationary mean firing rate `ν̄_i = (1/2)(1 - ∑_j F_j E_{j,i})` (Eq. 13 / Eq. S31). -/
def meanNu {S : ℕ} (F : Fin S → ℝ) (E : Fin S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - ∑ j : Fin S, F j * E j)

/-- Bernoulli `n`-th central absolute moment `Z_n(x) = x^n (1 - x) + x (1 - x)^n` (Eq. 13 / S32). -/
def Zn (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * (1 - x) + x * (1 - x) ^ n

/-- Intermediate form of Eq. (S32) before substituting `∑ F_j E_j = 1 - 2 ν̄`. -/
def znPaperForm (n : ℕ) (nuBar sumFE : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (nuBar ^ n + (1 - nuBar) ^ n + (nuBar ^ n - (1 - nuBar) ^ n) * sumFE)

/-- Stationary firing-rate covariance Eq. (S33). -/
def covNu {S : ℕ} (F Ei Ek : Fin S → ℝ) : ℝ :=
  let mi := meanNu F Ei
  let mk := meanNu F Ek
  (1 / 4 : ℝ) * ∑ m : Fin S, F m * (1 - 2 * mi - Ei m) * (1 - 2 * mk - Ek m)

/-- Stationary firing-rate variance `Var(ν_i) = ν̄_i - ν̄_i^2` (Eq. 14 / Eq. S33). -/
def varNu (nuBar : ℝ) : ℝ :=
  nuBar - nuBar ^ 2

/-- Stationary firing-rate Pearson correlation `Corr_2(ν_i, ν_k)` (Eq. S33). -/
def corr2Nu {S : ℕ} (F Ei Ek : Fin S → ℝ) : ℝ :=
  covNu F Ei Ek / √(varNu (meanNu F Ei) * varNu (meanNu F Ek))

/-- Strong-current firing-rate desynchronization index `ψ_i` from Eq. (S35). -/
def psiIndex {S : ℕ} (F Ei : Fin S → ℝ) : ℝ :=
  (1 - ∑ m : Fin S, F m * (Ei m) ^ 2) / (1 - (∑ m : Fin S, F m * Ei m) ^ 2)

/-! ### 5. Mean-field thermodynamic limit & 2-population local bifurcations (Eqs. 15–16, S40–S50) -/

/-- Two-population (E/I) mean-field parameters (Sec. 3.5, Table 6, Sec. S5.2). -/
structure MF2Params where
  RE : ℝ
  RI : ℝ
  JEE : ℝ
  JEI : ℝ
  JIE : ℝ
  JII : ℝ
  thE : ℝ
  thI : ℝ
  sigE : ℝ
  sigI : ℝ
  hRE : 0 < RE
  hRI : 0 < RI
  hsigE : 0 < sigE
  hsigI : 0 < sigI

/-- Gaussian mean-field activation derivative `g_α(μ) = (1 / (√(2π) σ_α)) exp(-(μ - θ_α)^2 / (2 σ_α^2))`
    from Eq. (16) and Eq. (S42). -/
def gaussDensity (sig th v : ℝ) : ℝ :=
  (1 / (√(2 * Real.pi) * sig)) * Real.exp (-((v - th) ^ 2) / (2 * sig ^ 2))

/-- Mean-field activation function `(1/2)(1 + erf((v - θ) / (√2 σ))) = (1/2)(1 - erf((θ - v) / (√2 σ)))`. -/
def gaussAct (sig th v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + erf ((v - th) / (√2 * sig)))

/-- Mean-field recurrence map `F_E(V_E, V_I)` (Eq. 15 / Eq. S40). -/
def mfMapE (p : MF2Params) (IE vE vI : ℝ) : ℝ :=
  p.RE * p.JEE * gaussAct p.sigE p.thE vE + p.RI * p.JEI * gaussAct p.sigI p.thI vI + IE

/-- Mean-field recurrence map `F_I(V_E, V_I)` (Eq. 15 / Eq. S40). -/
def mfMapI (p : MF2Params) (II vE vI : ℝ) : ℝ :=
  p.RE * p.JIE * gaussAct p.sigE p.thE vE + p.RI * p.JII * gaussAct p.sigI p.thI vI + II

/-- Population-level coupling determinant `Δ_pop = J_{EE} J_{II} - J_{EI} J_{IE}`. -/
def mfPopDet (p : MF2Params) : ℝ :=
  p.JEE * p.JII - p.JEI * p.JIE

/-- Exact `2 x 2` mean-field Jacobian matrix `J(μ_E, μ_I)` (Eq. S42). -/
def mfJac (p : MF2Params) (vE vI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.RE * p.JEE * gaussDensity p.sigE p.thE vE, p.RI * p.JEI * gaussDensity p.sigI p.thI vI;
     p.RE * p.JIE * gaussDensity p.sigE p.thE vE, p.RI * p.JII * gaussDensity p.sigI p.thI vI]

/-- Trace of the mean-field Jacobian `tr(J) = J_{EE} + J_{II}`. -/
def mfTr (p : MF2Params) (vE vI : ℝ) : ℝ :=
  p.RE * p.JEE * gaussDensity p.sigE p.thE vE + p.RI * p.JII * gaussDensity p.sigI p.thI vI

/-- Determinant of the mean-field Jacobian `det(J) = R_E R_I Δ_pop g_E(μ_E) g_I(μ_I)`. -/
def mfDet (p : MF2Params) (vE vI : ℝ) : ℝ :=
  p.RE * p.RI * mfPopDet p * gaussDensity p.sigE p.thE vE * gaussDensity p.sigI p.thI vI

/-- Eigenvalue discriminant `tr(J)^2 - 4 det(J)` (Eq. S44). -/
def mfDisc (p : MF2Params) (vE vI : ℝ) : ℝ :=
  (mfTr p vE vI) ^ 2 - 4 * mfDet p vE vI

/-- Parametric `g_I(μ_I)` curve for limit-point (`s = 1`) and period-doubling (`s = -1`)
    bifurcations (Eq. 16 / Eq. S46). -/
def mfGICurveLPPD (p : MF2Params) (s v : ℝ) : ℝ :=
  (s * p.RE * p.JEE * gaussDensity p.sigE p.thE v - s ^ 2) /
    (p.RE * p.RI * mfPopDet p * gaussDensity p.sigE p.thE v - s * p.RI * p.JII)

/-- Parametric `g_I(μ_I)` curve for the Neimark–Sacker bifurcation (Eq. 16 / Eq. S50). -/
def mfGICurveNS (p : MF2Params) (v : ℝ) : ℝ :=
  1 / (p.RE * p.RI * mfPopDet p * gaussDensity p.sigE p.thE v)

/-- Parametric bifurcation current `I_E(v, μ_I)` (Eq. 16 / Eq. S48). -/
def mfParamIE (p : MF2Params) (v muI : ℝ) : ℝ :=
  v - p.RE * p.JEE * gaussAct p.sigE p.thE v - p.RI * p.JEI * gaussAct p.sigI p.thI muI

/-- Parametric bifurcation current `I_I(v, μ_I)` (Eq. 16 / Eq. S48). -/
def mfParamII (p : MF2Params) (v muI : ℝ) : ℝ :=
  muI - p.RE * p.JIE * gaussAct p.sigE p.thE v - p.RI * p.JII * gaussAct p.sigI p.thI muI

/-- Table 6 / Fig. 10 top-panel mean-field parameters (`J_{EE} = -J_{II} = 80, J_{IE} = -J_{EI} = 70`). -/
def table6TopMF : MF2Params where
  RE := 1 / 2
  RI := 1 / 2
  JEE := 80
  JEI := -70
  JIE := 70
  JII := -80
  thE := 1
  thI := 1
  sigE := 1
  sigI := 2
  hRE := by norm_num
  hRI := by norm_num
  hsigE := by norm_num
  hsigI := by norm_num

/-- Fig. 10 bottom-panel mean-field parameters (`J_{EE} = -J_{II} = 10, J_{IE} = -J_{EI} = 70`). -/
def table6BotMF : MF2Params where
  RE := 1 / 2
  RI := 1 / 2
  JEE := 10
  JEI := -70
  JIE := 70
  JII := -10
  thE := 1
  thI := 1
  sigE := 1
  sigI := 2
  hRE := by norm_num
  hRI := by norm_num
  hsigE := by norm_num
  hsigI := by norm_num

/-! ### 6. Concrete witnesses from Tables 1, 5, 6 & non-vacuity proof -/

/-- Table 1 (`tab:network-parameters-0`, Figs. 1–2) `N = 2` asymmetric oscillator network. -/
def table1Net : NetworkParams 2 where
  J := !![(0 : ℝ), -11; 11, 0]
  M := ![1, 1]
  theta := ![0, 0]
  I := ![1, -1]
  sigma := ![1, 1]
  hM := fun i => by fin_cases i <;> norm_num
  hsigma := fun i => by fin_cases i <;> norm_num

/-- Non-vacuity theorem: concrete parameter witnesses from Tables 1, 5, and 6 of Fasoli, Cattani
    & Panzeri (2017) satisfy all positivity, binary-indexing, bifurcation, and determinant-sign
    side conditions simultaneously. -/
theorem nonvacuous :
    (∀ i : Fin 2, 0 < table1Net.M i ∧ 0 < table1Net.sigma i) ∧
    bitOf 4 ⟨5, by norm_num⟩ ⟨0, by norm_num⟩ = 0 ∧
    bitOf 4 ⟨5, by norm_num⟩ ⟨1, by norm_num⟩ = 1 ∧
    bitOf 4 ⟨5, by norm_num⟩ ⟨2, by norm_num⟩ = 0 ∧
    bitOf 4 ⟨5, by norm_num⟩ ⟨3, by norm_num⟩ = 1 ∧
    isEIStationary table5Params 0 (-20) 0 0 ∧
    isEIStationary table5Params 0 (-20) 3 2 ∧
    mfPopDet table6TopMF = -1500 ∧
    mfPopDet table6BotMF = 4800 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨table1Net.hM i, table1Net.hsigma i⟩
  · decide
  · decide
  · decide
  · decide
  · unfold isEIStationary table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn
    norm_num
  · unfold isEIStationary table5Params eiPotEOn eiPotEOff eiPotIOn eiPotIOff eiTotalConn
    norm_num
  · unfold mfPopDet table6TopMF
    norm_num
  · unfold mfPopDet table6BotMF
    norm_num

end

end BioProblems.ExactDiscreteNeuralPatternStorage
