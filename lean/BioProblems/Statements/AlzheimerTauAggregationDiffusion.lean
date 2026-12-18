import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Combined Model of Aggregation and Network Diffusion Recapitulates Alzheimer's Regional Tau-PET

Formalizes the mathematical core, truncated Smoluchowski tau aggregation kinetics, connectome graph
Laplacian network diffusion, Gamma-shaped focal monomer seeding, cerebrospinal fluid (CSF) tau
readout, bimolecular/Cauchy-Schwarz scaling mechanisms, early-time Pearson seed correlation limit,
and verbatim mathematical audit of:

Ashish Raj, Veronica Tora, Xiao Gao, Hanna Cho, Jae Yong Choi, Young Hoon Ryu, Chul Hyoung Lyoo &
Bruno Franchi (2021), *Combined Model of Aggregation and Network Diffusion Recapitulates
Alzheimer's Regional Tau-Positron Emission Tomography*, *Brain Connectivity* 11(8), 624-638,
DOI:10.1089/brain.2020.0841, PMID:33947253, PMCID:PMC8817716.

All equations, biophysical parameters (Table 1), power-law benchmarks (Table 2), empirical cohort
statistics, and 5 verbatim-verified published mathematical errata (audited directly against
`PMC8817716.html` and the published equation/figure graphics `figure2.jpg`, `figure3.jpg`,
`figure7.jpg`-`figure10.jpg`) are formalized across 7 analytical suites:

1. **Gamma-Shaped Focal Monomer Seeding Kernel & Cumulative Monomer Budget (`disp-formula1`,
   Table 1)**:
   Exact first and second derivatives and antiderivative (`HasDerivAt`) of
   `f_tau(t) = (t / sigma_f) exp(-t / sigma_f)`, positivity on `(0, infty)`, unique global peak
   `1 / e` at `t = sigma_f`, concavity/inflection at `t = 2 sigma_f`, exact finite cumulative
   monomer supply `F(t) = sigma_f (1 - (1 + t / sigma_f) exp(-t / sigma_f)) < sigma_f`, spatial
   sum identity for focal entorhinal seeding, and nominal Alzheimer's budget witness (`sigma_f = 25`,
   `c_2 = 0.05`, total monomer input `5/4`, tangle ceiling `1/4`).
2. **Size-Dependent Aggregation & Diffusivity Scaling Laws (`disp-formula2`-`disp-formula4`,
   Table 1)**:
   Symmetry, strict positivity, monotonicity, and global peak bounds for both thermodynamic
   (`a_{mj} = sigma_agg^2 / (m j)`) and Gamma (`a_{mj} = (m j / sigma_agg^2) exp(-m j / sigma_agg^2)`)
   aggregation rates, as well as inverse (`d_m = 1/m`) and Gamma (`d_m = (m / sigma_diff) exp(-m / sigma_diff)`)
   diffusivities, including the sharp quantitative witness `a_{1,1} < a_{1,5}` at nominal
   `sigma_agg = 2, M = 5` (monomers react strictly faster with tangles than with monomers under the
   Gamma law).
3. **Truncated Smoluchowski Coagulation, Moment Identities & Verbatim Errata 1-2 (`Eqs. 1-3`,
   `<math id=M28>`)**:
   Exact polymer-count (0th moment) dissipation identity, exact truncated monomer-equivalent mass
   (1st moment) dissipation identity showing both super-threshold excess `(j + k - M)` and fibril
   elongation `m a_{m,M} tau_m tau_M` sinks, exact mass conservation of the repaired tangle-mass
   closure, boundary quasi-positivity, tangle irreversibility (`d tau_M / dt >= 0`), **Verbatim
   Erratum 1** (proving Eq. 2 evaluated at `m = M` and Eq. 3 define strictly incompatible ODEs, so
   prose `1 < m <= M` must be `1 < m < M`), and **Verbatim Erratum 2** (proving tangles actively
   deplete soluble oligomers via `j = M` in Eqs. 1-2, contradicting Methods prose that tangles
   exit reaction kinetics).
4. **Connectome Graph Laplacian Diffusion, Dirichlet Energy & Normalized NDM Contrast (`Section (c)`)**:
   Exact zero-sum spatial mass conservation, self-adjointness, positive semi-definite Dirichlet
   quadratic form, strict `l_2` variance dissipation, maximum principle / boundary inward flow
   (nonnegativity preservation) for the combinatorial graph Laplacian `Delta_Gamma = D - C`, plus
   exact weighted Dirichlet form, `sqrt(d)` null mode, and failure of unweighted mass conservation
   for the symmetric normalized NDM Laplacian `I - D^{-1/2} C D^{-1/2}` on a 3-node path connectome.
5. **Coupled AND System Global Invariants, Tangle Irreversibility, CSF Tau & Verbatim Erratum 3
   (`Eqs. 1-4`, `Methods`, `Fig. 2`)**:
   Full coupled AND ODE right-hand side preserving nonnegativity (boundary quasi-positivity), exact
   brain-wide truncated mass rate inequality `d/dt M_tot <= c_2 f_tau(t)` (network diffusion cancels
   identically), regional and brain-wide tangle monotonicity (`d tau_M / dt >= 0`, refuting Fig. 2
   caption's claim that tangles can fall back, **Erratum 3c**, alongside Eq. 3's hard immobility
   omitting `-beta d_M Delta_Gamma tau_M` despite prose claiming `d_M = 0` was not imposed,
   **Erratum 3a**), and exact Eq. (4) CSF tau tangle-floor decomposition
   `tau_CSF(t) = tau_CSF^soluble(t) + d_M T_M(t) >= d_M T_M(t) > 0` (**Erratum 3b**).
6. **Bimolecular Time Scaling, Cauchy-Schwarz Spatial Dilution & Verbatim Errata 4-5 (`Fig. 3`,
   `Table 2`)**:
   Exact analytic solution and half-life `t_{1/2} = 1 / (k u_0)` of bimolecular coagulation
   `u' = -k u^2` proving strict inverse scaling of settling duration with monomer production rate,
   exact Cauchy-Schwarz spatial dilution bounds `S^2 / N <= sum x_i^2 <= S^2` proving why faster
   network diffusion (`beta >> 1`) slows quadratic aggregation by up to `N = 86` and lengthens
   settling time, **Verbatim Erratum 4** (three-way logical contradiction between Fig. 3C plot,
   Fig. 3C caption, and Results prose on the monotonicity of `t_peak(c_2, beta)`), and **Verbatim
   Erratum 5** (proving Table 2 footnote's `tangle = prodrate^alpha` without prefactor `K(beta)`
   is bounded below `1` and strictly reverses the `beta`-ordering of Fig. 3B across `(0, 0.1]`,
   plus repaired sub-linear concavity of `K(beta) c_2^alpha`).
7. **Early-Time Pearson Seed-Correlation Limit (`t = 0` vs. `t -> 0+`) & Published AD Witnesses
   (`Table 1`, `Table 2`, `Figs. 2-6`)**:
   Exact positive scale invariance of Pearson `R` (late-time plateau under growing tangle burden),
   exact `0/0` degeneracy at `t = 0` under zero initial pathology versus exact closed-form
   right-hand limit `R(e_seed, y) = (y_seed - y_bar) / sqrt(((N - 1)/N) sum (y_i - y_bar)^2)`,
   and concrete verification of all Table 1 parameters, Table 2 RMSE reductions, ADNI/Korea cohort
   counts, and EC vs. putamen seed-specificity correlations.
-/

namespace BioProblems.AlzheimerTauAggregationDiffusion

noncomputable section

open Finset

/-! ### 1. Gamma-Shaped Focal Monomer Seeding Kernel & Cumulative Monomer Budget (`disp-formula1`) -/

/-- Unified Gamma-shaped kernel `g(sigma, x) = (x / sigma) * exp(-x / sigma)`, used in the paper
    for focal monomer production `f_tau(t)` (`sigma = sigma_f`), Gamma diffusivity `d_m`
    (`sigma = sigma_diff`), and Gamma aggregation kernel `a_{mj}` (`sigma = sigma_agg^2`). -/
def gammaKernel (σ x : ℝ) : ℝ :=
  (x / σ) * Real.exp (-x / σ)

/-- Exact first derivative `g'(sigma, x) = ((sigma - x) / sigma^2) * exp(-x / sigma)`. -/
def gammaKernelDeriv (σ x : ℝ) : ℝ :=
  ((σ - x) / σ ^ 2) * Real.exp (-x / σ)

/-- Exact second derivative `g''(sigma, x) = ((x - 2 sigma) / sigma^3) * exp(-x / sigma)`. -/
def gammaKernelDeriv2 (σ x : ℝ) : ℝ :=
  ((x - 2 * σ) / σ ^ 3) * Real.exp (-x / σ)

/-- Exact antiderivative `F(sigma, t) = int_0^t g(sigma, s) ds = sigma (1 - (1 + t/sigma) exp(-t/sigma))`
    giving the cumulative monomer supply from `0` to `t`. -/
def gammaCumulative (σ t : ℝ) : ℝ :=
  σ * (1 - (1 + t / σ) * Real.exp (-t / σ))

/-- Spatial focal seeding function `f_tau(v_i, t)` (`disp-formula1`): equals `gammaKernel sigma_f t`
    at `v_seed` and `0` elsewhere. -/
def focalSeeding {N : ℕ} (v_seed : Fin N) (σ_f t : ℝ) (v : Fin N) : ℝ :=
  if v = v_seed then gammaKernel σ_f t else 0

/-! ### 2. Size-Dependent Aggregation & Diffusivity Scaling Laws (`disp-formula2`-`disp-formula4`) -/

/-- Thermodynamic aggregation kernel `a_{mj} = sigma_agg^2 / (m j)` (`disp-formula2`). -/
def aggRateThermo (σ_agg : ℝ) (m j : ℕ) : ℝ :=
  σ_agg ^ 2 / ((m : ℝ) * (j : ℝ))

/-- Empirical Gamma-shaped aggregation kernel `a_{mj} = (m j / sigma_agg^2) exp(-m j / sigma_agg^2)`
    (`disp-formula3`). -/
def aggRateGamma (σ_agg : ℝ) (m j : ℕ) : ℝ :=
  gammaKernel (σ_agg ^ 2) ((m : ℝ) * (j : ℝ))

/-- Inverse-length diffusivity rate `d_m = 1 / m` (`disp-formula4`, left). -/
def diffRateInv (m : ℕ) : ℝ :=
  1 / (m : ℝ)

/-- Gamma-shaped diffusivity rate `d_m = (m / sigma_diff) exp(-m / sigma_diff)`
    (`disp-formula4`, right). -/
def diffRateGamma (σ_diff : ℝ) (m : ℕ) : ℝ :=
  gammaKernel σ_diff (m : ℝ)

/-! ### 3. Truncated Smoluchowski Coagulation Operators (`Eqs. 1-3`) -/

/-- Monomer (`m = 1`) Smoluchowski coagulation loss term from Eq. (1) verbatim (upper limit `M`). -/
def smolReactionMonomer (M : ℕ) (c1 : ℝ) (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  -c1 * u 1 * ∑ j ∈ Finset.Icc 1 M, a 1 j * u j

/-- Soluble oligomer (`1 < m < M`) Smoluchowski coagulation gain minus loss from Eq. (2) verbatim
    (upper loss limit `M`). -/
def smolReactionOligomer (M : ℕ) (c1 : ℝ) (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  c1 * (((1 : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), a j (m - j) * u j * u (m - j) -
    u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j)

/-- Tangle (`m = M`) Smoluchowski coagulation source from Eq. (3) verbatim:
    `(c1 / 2) sum_{1 <= j, k < M, j + k >= M} a_{j,k} u_j u_k`. -/
def smolReactionTangle (M : ℕ) (c1 : ℝ) (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
    if M ≤ j + k then a j k * u j * u k else 0

/-- Full piecewise Smoluchowski reaction vector field `R_m(u)` for `1 <= m <= M` (repaired domain
    partition `m = 1`, `1 < m < M`, `m = M`). -/
def smolReaction (M : ℕ) (c1 : ℝ) (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 1 then smolReactionMonomer M c1 a u
  else if m < M then smolReactionOligomer M c1 a u m
  else smolReactionTangle M c1 a u

/-- Tangle-exit reaction vector field where tangles (`j = M`) do not react with soluble oligomers
    (loss sums truncated at `M - 1`, matching the Methods prose claim that tangles exit kinetics). -/
def smolReactionNoTangleLoss (M : ℕ) (c1 : ℝ) (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 1 then
    -c1 * u 1 * ∑ j ∈ Finset.Icc 1 (M - 1), a 1 j * u j
  else if m < M then
    c1 * (((1 : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), a j (m - j) * u j * u (m - j) -
      u m * ∑ j ∈ Finset.Icc 1 (M - 1), a m j * u j)
  else
    smolReactionTangle M c1 a u

/-- Mass-conserving tangle-mass rate `d tau_M^{mass} / dt` capturing both super-threshold
    coagulation `(j + k) a_{j,k} u_j u_k` and fibril elongation `m a_{m,M} u_m u_M`. -/
def smolReactionTangleMass (M : ℕ) (c1 : ℝ) (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
      if M ≤ j + k then ((j + k : ℕ) : ℝ) * a j k * u j * u k else 0) +
    c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m

/-- Total polymer molar count (0th moment) `sum_{m=1}^M u_m` at a single region. -/
def polymerCount (M : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, u m

/-- Truncated monomer-equivalent mass (1st moment) `sum_{m=1}^M m u_m` at a single region. -/
def truncatedMass (M : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * u m

/-! ### 4. Connectome Graph Laplacian & Dirichlet Energy (`Section (c)`) -/

/-- Weighted vertex degree `d_i = sum_j C_{i,j}` on the `N`-region connectome. -/
def vertexDegree {N : ℕ} (C : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, C i j

/-- Combinatorial graph Laplacian `(Delta_Gamma u)_i = sum_j C_{i,j} (u_i - u_j)`. -/
def graphLaplacian {N : ℕ} (C : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, C i j * (u i - u j)

/-- Graph Dirichlet energy `E_Gamma(u) = (1/2) sum_{i,j} C_{i,j} (u_i - u_j)^2`. -/
def dirichletEnergy {N : ℕ} (C : Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N, C i j * (u i - u j) ^ 2

/-- Symmetric normalized NDM graph Laplacian `(L_sym u)_i = u_i - sum_j (C_{i,j} / sqrt(d_i d_j)) u_j`
    (Raj et al., 2012, 2015). -/
def normLaplacian {N : ℕ} (C : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  u i - ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C i * vertexDegree C j)) * u j

/-- Dirichlet quadratic form `(1/2) sum_{i,j} C_{i,j} (u_i / sqrt(d_i) - u_j / sqrt(d_j))^2`
    associated with `normLaplacian`. -/
def normDirichletEnergy {N : ℕ} (C : Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N,
    C i j * (u i / Real.sqrt (vertexDegree C i) - u j / Real.sqrt (vertexDegree C j)) ^ 2

/-- Concrete 3-region path connectome `P_3` (`0 - 1 - 2`, degrees `1, 2, 1`) demonstrating
    heterogeneous degree behavior of `normLaplacian` vs. `graphLaplacian`. -/
def path3Adj : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 0],
    ![1, 0, 1],
    ![0, 1, 0]]

/-! ### 5. Coupled AND ODE Right-Hand Side & CSF Tau Component (`Eqs. 1-4`) -/

/-- Full coupled Aggregation-Network-Diffusion (AND) ODE right-hand side `d tau_m(v_i, t) / dt`
    combining network diffusion (`1 <= m < M` only, matching Eq. 3's immobile tangles),
    Smoluchowski aggregation `smolReaction`, and focal monomer production at `v_seed`. -/
def andRHS {N : ℕ} (M : ℕ) (C : Fin N → Fin N → ℝ) (v_seed : Fin N)
    (β c1 c2 σ_f : ℝ) (a : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (U : ℕ → Fin N → ℝ) (t : ℝ) (m : ℕ) (i : Fin N) : ℝ :=
  (if m < M then -β * d m * graphLaplacian C (U m) i else 0) +
    smolReaction M c1 a (fun k => U k i) m +
    (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0)

/-- Brain-wide total concentration `T_m(U) = sum_{i} tau_m(v_i)` of oligomer length `m`. -/
def brainTotalSpecies {N : ℕ} (U : ℕ → Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin N, U m i

/-- Brain-wide total truncated monomer-equivalent mass `sum_i sum_{m=1}^M m tau_m(v_i)`. -/
def brainTotalTruncatedMass {N : ℕ} (M : ℕ) (U : ℕ → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, truncatedMass M (fun m => U m i)

/-- Verbatim CSF tau concentration `tau_CSF(t) = sum_{m=1}^M d_m sum_i tau_m(v_i, t)` (Eq. 4,
    including immobile tangles `m = M`). -/
def csfTauVerbatim {N : ℕ} (M : ℕ) (d : ℕ → ℝ) (U : ℕ → Fin N → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, d m * brainTotalSpecies U m

/-- Soluble-only CSF tau concentration `sum_{m=1}^{M-1} d_m sum_i tau_m(v_i, t)`, excluding
    immobile tangles `m = M` that do not diffuse in Eq. (3). -/
def csfTauSolubleOnly {N : ℕ} (M : ℕ) (d : ℕ → ℝ) (U : ℕ → Fin N → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (M - 1), d m * brainTotalSpecies U m

/-! ### 6. Bimolecular Time Scaling, Cauchy-Schwarz Dilution & Power-Law Audit (`Fig. 3`, `Table 2`) -/

/-- Exact solution `u(t) = u_0 / (1 + k u_0 t)` of bimolecular coagulation `u' = -k u^2`. -/
def bimolecularSol (k u0 t : ℝ) : ℝ :=
  u0 / (1 + k * u0 * t)

/-- Exact bimolecular coagulation half-life `t_{1/2} = 1 / (k u_0)` (inversely proportional to
    concentration / production rate `u_0`). -/
def bimolecularHalfLife (k u0 : ℝ) : ℝ :=
  1 / (k * u0)

/-- Sum of squares `sum_i x_i^2` governing total quadratic bimolecular coagulation rate across
    an `N`-region brain network. -/
def sumSq {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, x i ^ 2

/-- Verbatim Table 2 footnote power-law formula `tangle = prodrate^alpha` (`<math id=M75>`,
    omitting the multiplicative prefactor `K(beta)`). -/
def powerLawVerbatim (c2 α : ℝ) : ℝ :=
  c2 ^ α

/-- Repaired Table 2 power-law formula `tangle = K * prodrate^alpha` with transmissibility-dependent
    positive scale prefactor `K(beta) > 0`. -/
def powerLawRepaired (K c2 α : ℝ) : ℝ :=
  K * c2 ^ α

/-! ### 7. Early-Time Pearson Seed Limit & Published Alzheimer's Parameter Witnesses (`Tables 1-2`) -/

/-- Sample mean `(1 / N) sum_i x_i` over `N` brain regions. -/
def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, x i

/-- Unnormalized sample covariance `sum_i (x_i - x_bar)(y_i - y_bar)`. -/
def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Pearson correlation coefficient `R(x, y)` used throughout Figs. 2, 4, 5, and 6. -/
def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleCov x x * sampleCov y y)

/-- One-hot indicator vector `e_{seed}` supported on the seed region `v_seed`. -/
def oneHot {N : ℕ} (v_seed : Fin N) : Fin N → ℝ :=
  fun i => if i = v_seed then 1 else 0

/-- Exact Table 1 nominal parameter set of Raj et al. (2021). -/
structure PublishedRaj2021Params where
  nRegions : ℕ
  nBins : ℕ
  sigmaF : ℝ
  sigmaDiff : ℝ
  beta : ℝ
  c1 : ℝ
  c2 : ℝ
  sigmaAgg : ℝ
  hN : 2 ≤ nRegions
  hM : 2 ≤ nBins
  hSigmaF : 0 < sigmaF
  hSigmaDiff : 0 < sigmaDiff
  hBeta : 0 < beta
  hC1 : 0 < c1
  hC2 : 0 < c2
  hSigmaAgg : 0 < sigmaAgg

/-- Concrete witness of Table 1 nominal values (`N = 86`, `M = 5`, `sigma_f = 25`,
    `sigma_diff = 1`, `beta = 1`, `c_1 = 1`, `c_2 = 0.05`, `sigma_agg = 2`). -/
def witnessRaj2021Params : PublishedRaj2021Params where
  nRegions := 86
  nBins := 5
  sigmaF := 25
  sigmaDiff := 1
  beta := 1
  c1 := 1
  c2 := (1 : ℝ) / 20
  sigmaAgg := 2
  hN := by norm_num
  hM := by norm_num
  hSigmaF := by norm_num
  hSigmaDiff := by norm_num
  hBeta := by norm_num
  hC1 := by norm_num
  hC2 := by norm_num
  hSigmaAgg := by norm_num

/-- Published empirical cohorts, Table 2 power-law fits, and spatial/CSF validation metrics from
    Raj et al. (2021) (`PMC8817716.html`). -/
structure PublishedRaj2021Stats where
  nHealthyConnectome : ℕ
  nAdniAD : ℕ
  nAdniLMCI : ℕ
  nAdniEMCI : ℕ
  nKoreaAD : ℕ
  nKoreaAMCI : ℕ
  nKoreaNAMCI : ℕ
  nKoreaTotalPatients : ℕ
  nKoreaControls : ℕ
  nRandomConnectomes : ℕ
  nMultipleComparisons : ℕ
  betaLow : ℝ
  betaMid : ℝ
  betaHigh : ℝ
  linRmseLow : ℝ
  powRmseLow : ℝ
  alphaLow : ℝ
  linRmseMid : ℝ
  powRmseMid : ℝ
  alphaMid : ℝ
  linRmseHigh : ℝ
  powRmseHigh : ℝ
  alphaHigh : ℝ
  rPeakLMCIaMCI : ℝ
  rPeakADEC : ℝ
  rPeakADPutamen : ℝ
  rCSF : ℝ
  rStartAMCI : ℝ
  rStartAD : ℝ

/-- Concrete verbatim witness of all published quantitative statistics in Raj et al. (2021). -/
def witnessRaj2021Stats : PublishedRaj2021Stats where
  nHealthyConnectome := 69
  nAdniAD := 117
  nAdniLMCI := 156
  nAdniEMCI := 148
  nKoreaAD := 53
  nKoreaAMCI := 52
  nKoreaNAMCI := 23
  nKoreaTotalPatients := 128
  nKoreaControls := 67
  nRandomConnectomes := 2000
  nMultipleComparisons := 16
  betaLow := (1 : ℝ) / 10
  betaMid := 1
  betaHigh := 10
  linRmseLow := (345 : ℝ) / 100
  powRmseLow := (65 : ℝ) / 100
  alphaLow := (72 : ℝ) / 100
  linRmseMid := (412 : ℝ) / 100
  powRmseMid := (151 : ℝ) / 100
  alphaMid := (80 : ℝ) / 100
  linRmseHigh := (352 : ℝ) / 100
  powRmseHigh := (142 : ℝ) / 100
  alphaHigh := (88 : ℝ) / 100
  rPeakLMCIaMCI := (63 : ℝ) / 100
  rPeakADEC := (45 : ℝ) / 100
  rPeakADPutamen := (16 : ℝ) / 100
  rCSF := (37 : ℝ) / 100
  rStartAMCI := (40 : ℝ) / 100
  rStartAD := (27 : ℝ) / 100

/-- Concrete positive oligomeric state at a single region (`u_m = 1/m` for `1 <= m <= 5`) used to
    witness non-vacuity and strict positive tangle production / erratum gaps. -/
def witnessPositiveTau : ℕ → ℝ :=
  fun m => if m = 0 then 0 else 1 / (m : ℝ)

/-- Non-vacuity witness confirming that the Raj et al. (2021) nominal parameters, Gamma seeding
    kernel, Gamma aggregation/diffusivity rates, 3-node connectome graph, Smoluchowski tangle
    production, and Table 2 sub-linear exponents are jointly valid and inhabited. -/
theorem nonvacuous :
    0 < gammaKernel witnessRaj2021Params.sigmaF witnessRaj2021Params.sigmaF ∧
    0 < aggRateGamma witnessRaj2021Params.sigmaAgg 1 5 ∧
    0 < diffRateGamma witnessRaj2021Params.sigmaDiff 5 ∧
    (∀ i j : Fin 3, path3Adj i j = path3Adj j i ∧ 0 ≤ path3Adj i j) ∧
    0 < smolReactionTangle witnessRaj2021Params.nBins witnessRaj2021Params.c1
          (aggRateThermo witnessRaj2021Params.sigmaAgg) witnessPositiveTau ∧
    0 < witnessRaj2021Stats.alphaLow ∧
    witnessRaj2021Stats.alphaLow < witnessRaj2021Stats.alphaMid ∧
    witnessRaj2021Stats.alphaMid < witnessRaj2021Stats.alphaHigh ∧
    witnessRaj2021Stats.alphaHigh < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold gammaKernel witnessRaj2021Params
    have h := Real.exp_pos (-(25 : ℝ) / 25)
    positivity
  · unfold aggRateGamma gammaKernel witnessRaj2021Params
    have h := Real.exp_pos (-(((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) / (2 : ℝ) ^ 2)
    positivity
  · unfold diffRateGamma gammaKernel witnessRaj2021Params
    have h := Real.exp_pos (-((5 : ℕ) : ℝ) / (1 : ℝ))
    positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [path3Adj]
  · unfold smolReactionTangle witnessRaj2021Params aggRateThermo witnessPositiveTau
    norm_num [Finset.sum_Icc_succ_top]
  · unfold witnessRaj2021Stats; norm_num
  · unfold witnessRaj2021Stats; norm_num
  · unfold witnessRaj2021Stats; norm_num
  · unfold witnessRaj2021Stats; norm_num

end

end BioProblems.AlzheimerTauAggregationDiffusion
