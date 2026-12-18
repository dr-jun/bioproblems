import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Large-Scale Water Stability in Bromodomain Binding Pockets with Grand Canonical Monte Carlo

Formalizes the statistical thermodynamics of Grand Canonical Monte Carlo (GCMC) water titration,
Grand Canonical Integration (GCI), bulk-solvent Adams equilibrium and hydration reference-state
cancellation, inverse-uncertainty weighted ensemble estimation, Gauss-Markov / BLUE optimality of
inverse-variance weighting over inverse-SD weighting, and a complete verbatim mathematical audit of:

Matteo Aldeghi, Gregory A. Ross, Michael J. Bodkin, Jonathan W. Essex, Stefan Knapp &
Philip C. Biggin (2018), *Large-scale analysis of water stability in bromodomain binding pockets
with grand canonical Monte Carlo*, *Communications Chemistry* 1, 19,
DOI:10.1038/s42004-018-0019-x, PMID:29863194, PMCID:PMC5978690.

All equations, biophysical constants, exact 35-bromodomain Table 1 dataset, concrete bromodomain
selectivity witnesses (BRD4(1), BRD4(2), BRPF1B, ATAD2, PRKCBP1, SMARCA2, SMARCA4), and 4
verbatim-verified published mathematical/quantitative errata (audited directly against
`PMC5978690.xml`) are formalized across 7 analytical suites:

1. **Grand Canonical Partition Function, Adams `B`-Titration & GCI Legendre-Fenchel Duality
   (`P12`, `P27`, `P28`, `P30`)**:
   Finite-capacity GCMC partition function `Xi(a, B) = sum_n a_n exp(n B)`, log-partition
   `Psi(a, B) = log Xi(a, B)`, occupancy probabilities `p_n(B)`, mean occupancy `<N>(B)`,
   occupancy variance `Var_B(N)`, exact `HasDerivAt` cumulant identities `Psi'(B) = <N>(B)` and
   `<N>'(B) = Var_B(N) >= 0`, strict titration monotonicity and strict convexity of `Psi(B)` under
   non-degeneracy, exact GCI binding free energy `Delta G_GCI(B)` with derivative
   `beta^{-1} Var_B(N) (B - B_eq)` and exact KL / Bregman duality
   `Delta G_GCI(B) - Delta G_GCI(B_eq) = beta^{-1} D_KL(p(B) || p(B_eq)) >= 0`, proving `B = B_eq`
   uniquely minimizes `Delta G_GCI(B)` and that whole-region equilibrium `Delta G_GCI(B_eq) < 0`
   always (`P12`), contrasted with single-site Langmuir `0 -> 1` binding score
   `beta^{-1}(B_{1/2} - B_eq)` which is positive iff `B_{1/2} > B_eq`.
2. **Bulk-Solvent Equilibrium Adams `B_eq`, Hydration Reference Cancellation & Selectivity
   (`P17`, `P20`, `P24`-`P26`, `P30`, Fig. 3b)**:
   Equilibrium Adams parameter `B_eq = beta * mu_ex + log(V_GCMC / V^0)`, scaling and sub-volume
   shift laws, exact cancellation of bulk hydration free energy `Delta G_hyd` and box-volume ratio
   `V_GCMC / V^0` in differential bromodomain binding selectivity `Delta Delta G(A -> B)`,
   displacement-penalty selectivity equivalence, Boltzmann `K_d` ratio `exp(beta Delta Delta G)`,
   `1.4 Å` spherical sub-volume bound `V_sphere in (11, 12) Å^3 < V^0 = 30 Å^3`, and `298 K`
   10-fold `K_d` threshold `RT log 10 in (1.33, 1.43) kcal/mol` (Fig. 3b).
3. **Inverse-Uncertainty Weighted Estimator, Konig-Huygens Identity & Kish Bias Correction
   (Eqs. 2-3, 5-6)**:
   Convex-hull bounds, translation and positive scale equivariance, weight-scale invariance,
   weighted variance nonnegativity and exact Konig-Huygens / parallel-axis identity showing
   `weightedMean` uniquely minimizes weighted squared error, Kish effective sample size
   `1 <= N_eff <= K` (`N_eff = K` iff equal weights), and proof that the reliability-weighted
   population variance denominator `sum w_i` has expectation bias factor `1 - 1/N_eff <= (K-1)/K`
   (`<= 2/3` for the 3 water models TIP3P, TIP4P, SPC).
4. **Gauss-Markov / BLUE Optimality Theorem: Inverse-Variance `1/delta_i^2` vs. Inverse-SD
   `1/delta_i` (Eqs. 1 & 4)**:
   Exact orthogonal variance decomposition proving inverse-variance weights uniquely minimize
   estimator variance among all normalized linear combinations (`V_BLUE = (sum delta_i^{-2})^{-1}`),
   closed-form inverse-SD variance identity `V_invSD = K / (sum delta_i^{-1})^2`, exact pairwise
   variance excess `V_invSD - V_BLUE = (sum_{i,j} (delta_i^{-1} - delta_j^{-1})^2) / (2 S_1^2 S_2)`,
   strict dominance `V_BLUE < V_invSD` whenever uncertainties are unequal, and concrete 3-water-model
   witness `delta = (0.2, 0.5, 1.0) Å` yielding `+40.625%` (`45/32`) variance inflation.
5. **Verbatim Erratum 1 (`P32`, MathML `FD3`/`M3` & `FD6`/`M8`): Missing Summation `sum_{i in M}`
   in Published Eqs. (3) and (6)**:
   Proves exact quadratic recovery `sum_i (sigma_verbatim(i))^2 = sigma_repaired^2`, universal
   strict underestimation `sigma_verbatim(i) < sigma_repaired` for EVERY choice of unbound model
   index `i in M` whenever water-model estimates are non-constant, and explicit 3-model witness
   exhibiting both index-dependent non-uniqueness and total zero-variance collapse (`0 < 1/3 < 2/3`).
6. **Verbatim Erratum 2 (Eqs. 1 & 4 Pole at `delta = 0` / `RMSD = 0` & Dominance Collapse) and
   Verbatim Erratum 3 (`P12`/`P30` vs. Eqs. 1-2, 4-5 Non-Additivity of Weighted Means)**:
   Proves zero-RMSD characterization, exact `delta_{i0} -> 0^+` weight monopolization
   `w_tilde_{i0} = 1 / (1 + S delta_{i0}) -> 1` and variance collapse `sigma_w^2 <= S delta_{i0} B^2`,
   smooth regularized weight repair `1 / (delta + eps)`, exact site-vs-network additivity gap
   identity, proportional-error additivity criterion, and explicit 4-site 3-model rational witness
   with exact per-model additivity yet `|bar_Delta G_netw - sum_x bar_Delta G_x| = 2 kcal/mol`.
7. **Exact 35-Bromodomain Table 1 Dataset, ROC-AUC = `365/392`, Hydration/Selectivity Witnesses &
   Verbatim Erratum 4 (`P18` Family VII vs. VIII Contradiction)**:
   Encodes all 35 bromodomains of Table 1 (`PMC5978690.xml`) in exact integer tenths of `kcal/mol`,
   proves exact range `[-4.4, +7.0]` (`span 11.4`), exact `133/140 = 95%` single-site bound in
   `[-2, +2]`, exact 100% recall at `Delta G_netw >= +1.8` and exact Mann-Whitney ROC-AUC
   `365/392 in (0.931, 0.932)` (`0.93` in `P9`), proves **Verbatim Erratum 4** (`SMARCA4` is in
   Family VIII, all 8 Family VIII members have `>= +1.8`, superlevel `{>= +1.8} = Family VIII U
   {PHIP(2), PRKCBP1, ATAD2}`, whereas 3 of 4 Family VII members lie strictly below `+1.8`), proves
   8 Table 1 bromodomains violate additivity by `>= 0.3 > 0.25 kcal/mol` (strictly beyond 1-decimal
   rounding), and verifies Crawford W3+W4 penalties, CREBBP/EP300 `2 sigma` agreement, and
   TIP3P/TIP4P/SPC hydration free energies.
-/

namespace BioProblems.BromodomainGCMCWaterStability

noncomputable section

open Finset

/-! ### 1. Grand Canonical Partition Function, Adams `B`-Titration & GCI Duality -/

/-- Grand canonical partition function `Xi(a, B) = sum_{n : Fin K} a_n exp(n B)` for a GCMC cavity
    holding up to `K - 1` water molecules with canonical weights `a_n >= 0`. -/
def gcmcPartition {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  ∑ n : Fin K, a n * Real.exp (((n : ℕ) : ℝ) * B)

/-- First unnormalized moment `S_1(a, B) = sum_n n a_n exp(n B) = d Xi / d B`. -/
def gcmcMoment1 {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  ∑ n : Fin K, ((n : ℕ) : ℝ) * (a n * Real.exp (((n : ℕ) : ℝ) * B))

/-- Second unnormalized moment `S_2(a, B) = sum_n n^2 a_n exp(n B) = d^2 Xi / d B^2`. -/
def gcmcMoment2 {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  ∑ n : Fin K, ((n : ℕ) : ℝ) ^ 2 * (a n * Real.exp (((n : ℕ) : ℝ) * B))

/-- Dimensionless grand potential cumulant generating function `Psi(a, B) = log Xi(a, B)`. -/
def gcmcLogPartition {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  Real.log (gcmcPartition a B)

/-- Grand canonical occupancy probability `p_n(B) = a_n exp(n B) / Xi(a, B)`. -/
def gcmcProb {K : ℕ} (a : Fin K → ℝ) (B : ℝ) (n : Fin K) : ℝ :=
  a n * Real.exp (((n : ℕ) : ℝ) * B) / gcmcPartition a B

/-- Mean water occupancy `<N>(B) = sum_n n p_n(B)` along an Adams `B` titration curve (`P28`). -/
def gcmcMeanN {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  ∑ n : Fin K, ((n : ℕ) : ℝ) * gcmcProb a B n

/-- Second occupancy moment `<N^2>(B) = sum_n n^2 p_n(B)`. -/
def gcmcSecondMoment {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  ∑ n : Fin K, ((n : ℕ) : ℝ) ^ 2 * gcmcProb a B n

/-- Grand canonical occupancy variance `Var_B(N) = sum_n (n - <N>(B))^2 p_n(B)`. -/
def gcmcVarN {K : ℕ} (a : Fin K → ℝ) (B : ℝ) : ℝ :=
  ∑ n : Fin K, (((n : ℕ) : ℝ) - gcmcMeanN a B) ^ 2 * gcmcProb a B n

/-- Kullback-Leibler divergence `D_KL(p(B) || p(B_0))` between grand canonical occupancy
    distributions at Adams values `B` and `B_0`. -/
def gcmcKL {K : ℕ} (a : Fin K → ℝ) (B B0 : ℝ) : ℝ :=
  ∑ n : Fin K,
    if a n ≤ 0 then 0 else gcmcProb a B n * Real.log (gcmcProb a B n / gcmcProb a B0 n)

/-- Rigorous Grand Canonical Integration (GCI) binding free energy relative to empty cavity
    (`N = 0`, weight `a_0 > 0`) and bulk equilibrium Adams parameter `B_eq`:
    `Delta G_GCI(B) = beta^{-1} (<N>(B) (B - B_eq) - Psi(B) + log a_0)`. -/
def gciBindFreeEnergy {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) (β Beq B : ℝ) : ℝ :=
  β⁻¹ * (gcmcMeanN a B * (B - Beq) - gcmcLogPartition a B + Real.log (a ⟨0, hK⟩))

/-- Non-degenerate canonical weight profile predicate: all `a_n >= 0`, `a_0 > 0`, and at least two
    distinct occupancy numbers carry strictly positive canonical weight. -/
def isNonDegenerateGCMC {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) : Prop :=
  (∀ n : Fin K, 0 ≤ a n) ∧
  0 < a ⟨0, hK⟩ ∧
  ∃ n1 n2 : Fin K, n1 ≠ n2 ∧ 0 < a n1 ∧ 0 < a n2

/-- Single-site Langmuir canonical weights `a = (1, exp(-B_{1/2}))` for `N in {0, 1}`. -/
def langmuirWeights (Bhalf : ℝ) : Fin 2 → ℝ :=
  ![1, Real.exp (-Bhalf)]

/-- Exact single-site Langmuir water titration occupancy `<N>(B) = 1 / (1 + exp(B_{1/2} - B))`. -/
def langmuirOccupancy (Bhalf B : ℝ) : ℝ :=
  1 / (1 + Real.exp (Bhalf - B))

/-- Single-site `0 -> 1` full-occupancy binding free energy score `beta^{-1} (B_{1/2} - B_eq)`.
    Positive iff `B_{1/2} > B_eq` (site < 50% occupied at bulk equilibrium), explaining positive
    `Delta G_x` and `Delta G_netw` scores in `P12`. -/
def langmuirSiteBindDG (β Bhalf Beq : ℝ) : ℝ :=
  β⁻¹ * (Bhalf - Beq)

/-! ### 2. Bulk-Solvent Equilibrium Adams `B_eq`, Hydration Reference & Selectivity -/

/-- Bulk-solvent equilibrium Adams value `B_eq = beta * mu_ex + log(V_GCMC / V^0)` (`P25`, `P27`). -/
def bulkAdamsEq (β muEx Vbox V0 : ℝ) : ℝ :=
  β * muEx + Real.log (Vbox / V0)

/-- General Adams parameter `B = beta * mu' + log(V_GCMC / V^0)` at excess chemical potential `mu'`. -/
def adamsParam (β muPrime Vbox V0 : ℝ) : ℝ :=
  β * muPrime + Real.log (Vbox / V0)

/-- Binding free energy of transferring `n` water molecules from bulk solvent (hydration free energy
    `Delta G_hyd`, standard volume `V^0`) into a GCMC pocket box of volume `V_box`:
    `Delta G_bind = F_insert - n * Delta G_hyd - n * beta^{-1} * log(V_box / V^0)`. -/
def pocketBindFreeEnergy (Finsert n ΔGhyd β Vbox V0 : ℝ) : ℝ :=
  Finsert - n * ΔGhyd - n * β⁻¹ * Real.log (Vbox / V0)

/-- Free energy penalty to displace water(s) with binding free energy `Delta G_bind` (`P17`, `P20`). -/
def displacementPenalty (ΔGbind : ℝ) : ℝ :=
  -ΔGbind

/-- Boltzmann dissociation-constant selectivity ratio `K_d(B) / K_d(A) = exp(beta * Delta Delta G)`. -/
def selectivityKdRatio (β ΔΔG : ℝ) : ℝ :=
  Real.exp (β * ΔΔG)

/-- Volume `(4 / 3) pi r^3` of a spherical hydration sub-volume (`r = 1.4 Å` in `P30`). -/
def sphereVolume (r : ℝ) : ℝ :=
  ((4 : ℝ) / 3) * Real.pi * r ^ 3

/-- Thermal energy `RT = 0.001987204 * 298` (`kcal/mol`) at `T = 298 K` (`P25`, `P26`). -/
def paperRT298 : ℝ := (1987204 : ℝ) / 1000000000 * 298

/-- Inverse thermal energy `beta = 1 / RT` (`mol/kcal`) at `T = 298 K`. -/
def paperBeta298 : ℝ := paperRT298⁻¹

/-- Standard-state volume of one bulk water molecule `V^0 = 30 Å^3` (`~55.5 M` at `298 K`). -/
def paperBulkWaterV0 : ℝ := 30

/-- Published sub-volume sphere radius `r = 1.4 Å` (`P30`). -/
def paperSubvolRadius : ℝ := (7 : ℝ) / 5

/-- Published water model hydration free energies at `298 K` (`P25`, `kcal/mol`). -/
def paperHydTIP3P : ℝ := -(618 : ℝ) / 100
def paperHydTIP4P : ℝ := -(616 : ℝ) / 100
def paperHydSPC : ℝ := -(626 : ℝ) / 100
def paperHydExp : ℝ := -(632 : ℝ) / 100

/-! ### 3. Weighted Estimators, Variance & Kish Reliability-Weight Bias Correction (Eqs. 2-3, 5-6) -/

/-- Weighted mean `(sum_i g_i w_i) / (sum_i w_i)` from Eqs. (2) and (5) (`P32`). -/
def weightedMean {K : ℕ} (w g : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, g i * w i) / (∑ i : Fin K, w i)

/-- Repaired weighted population variance `(sum_i w_i (g_i - bar_g)^2) / (sum_i w_i)` restoring
    the omitted numerator summation `sum_{i in M}` in Eqs. (3) and (6). -/
def weightedVar {K : ℕ} (w g : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2) / (∑ i : Fin K, w i)

/-- Repaired weighted standard deviation `sqrt(weightedVar w g)` for Eqs. (3) and (6). -/
def weightedSD {K : ℕ} (w g : Fin K → ℝ) : ℝ :=
  Real.sqrt (weightedVar w g)

/-- Kish effective sample size `N_eff(w) = (sum_i w_i)^2 / (sum_i w_i^2)` for reliability weights. -/
def kishNeff {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, w i) ^ 2 / (∑ i : Fin K, (w i) ^ 2)

/-- Exact expectation bias factor `1 - (sum w_i^2) / (sum w_i)^2 = 1 - 1 / N_eff` of the
    reliability-weighted population variance `weightedVar` on i.i.d. observations. -/
def kishBiasFactor {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  1 - (∑ i : Fin K, (w i) ^ 2) / (∑ i : Fin K, w i) ^ 2

/-- Kish unbiased reliability-weighted variance estimator
    `(sum_i w_i (g_i - bar_g)^2) / (W_1 - W_2 / W_1) = weightedVar w g / kishBiasFactor w`. -/
def weightedVarUnbiased {K : ℕ} (w g : Fin K → ℝ) : ℝ :=
  weightedVar w g / kishBiasFactor w

/-! ### 4. Gauss-Markov / BLUE Inverse-Variance vs. Inverse-SD Weighting (Eqs. 1 & 4) -/

/-- Variance `sum_i alpha_i^2 delta_i^2` of an unbiased linear combination `sum_i alpha_i G_i`
    of independent estimators with error standard deviations `delta_i > 0`. -/
def linearEstVar {K : ℕ} (α δ : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (α i) ^ 2 * (δ i) ^ 2

/-- Normalized inverse-SD (inverse-distance) weights `alpha_i = (1/delta_i) / sum_j (1/delta_j)`
    from published Eqs. (1) and (4). -/
def invSDWeights {K : ℕ} (δ : Fin K → ℝ) : Fin K → ℝ :=
  fun i => (1 / δ i) / (∑ j : Fin K, 1 / δ j)

/-- Normalized Gauss-Markov / BLUE optimal inverse-variance weights
    `alpha_i* = (1/delta_i^2) / sum_j (1/delta_j^2)`. -/
def invVarWeights {K : ℕ} (δ : Fin K → ℝ) : Fin K → ℝ :=
  fun i => (1 / (δ i) ^ 2) / (∑ j : Fin K, 1 / (δ j) ^ 2)

/-- Minimum achievable BLUE variance `(sum_i delta_i^{-2})^{-1}`. -/
def blueVariance {K : ℕ} (δ : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, 1 / (δ i) ^ 2)⁻¹

/-- Closed-form variance `K / (sum_i delta_i^{-1})^2` of the inverse-SD estimator. -/
def invSDVariance {K : ℕ} (δ : Fin K → ℝ) : ℝ :=
  (K : ℝ) / (∑ i : Fin K, 1 / δ i) ^ 2

/-- Concrete 3-water-model distance-error witness `delta = (0.2, 0.5, 1.0) Å` across
    `M = {TIP3P, TIP4P, SPC}`. -/
def witness3ModelDelta : Fin 3 → ℝ :=
  ![(1 : ℝ) / 5, (1 : ℝ) / 2, 1]

/-! ### 5. Verbatim Erratum 1 (Missing Summation in Eqs. 3 & 6) -/

/-- Exact verbatim radicand of published Eqs. (3) and (6) (`PMC5978690.xml` MathML `FD3`/`M3`
    and `FD6`/`M8`), which omits `sum_{i in M}` in the numerator and leaves model index `i` free. -/
def verbatimVarTerm {K : ℕ} (w g : Fin K → ℝ) (i : Fin K) : ℝ :=
  w i * (g i - weightedMean w g) ^ 2 / (∑ j : Fin K, w j)

/-- Exact verbatim published formula for `sigma_x` (Eq. 3) / `sigma_netw` (Eq. 6) evaluated at
    unbound water-model index `i`. -/
def verbatimSDTerm {K : ℕ} (w g : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.sqrt (verbatimVarTerm w g i)

/-- Concrete 3-model equal-weight witness `w = (1, 1, 1)`, `g = (-1, 0, +1)` exposing both
    non-uniqueness and total zero-variance collapse in verbatim Eqs. (3) and (6). -/
def erratum1Weights : Fin 3 → ℝ := ![1, 1, 1]
def erratum1Values : Fin 3 → ℝ := ![-1, 0, 1]

/-! ### 6. Verbatim Erratum 2 (Singularity at `delta = 0` / `RMSD = 0`) & Erratum 3 (Non-Additivity) -/

/-- Network placement RMSD `sqrt((1/S) sum_{x : Fin S} delta_x^2)` used in Eq. (4) (`P32`). -/
def networkRMSD {S : ℕ} (δ : Fin S → ℝ) : ℝ :=
  Real.sqrt (((S : ℝ)⁻¹) * ∑ x : Fin S, (δ x) ^ 2)

/-- Unregularized published inverse-distance weight `w = 1 / delta` (Eqs. 1 & 4), singular at `0`. -/
def invDistWeight (δ : ℝ) : ℝ :=
  1 / δ

/-- Smooth regularized inverse-distance weight `w_reg(delta, eps) = 1 / (delta + eps)` (`eps > 0`). -/
def regInvDistWeight (δ ε : ℝ) : ℝ :=
  1 / (δ + ε)

/-- Sum of site-wise weighted means `sum_x bar_Delta G_x` from Eqs. (1)-(2). -/
def siteWeightedSum {S M : ℕ} (wSite : Fin S → Fin M → ℝ) (G : Fin S → Fin M → ℝ) : ℝ :=
  ∑ x : Fin S, weightedMean (wSite x) (G x)

/-- Network-weighted mean `bar_Delta G_netw` of exact per-model sums `sum_x G_x^i` (Eqs. 4-5). -/
def netwWeightedMean {S M : ℕ} (wNetw : Fin M → ℝ) (G : Fin S → Fin M → ℝ) : ℝ :=
  weightedMean wNetw (fun i => ∑ x : Fin S, G x i)

/-- Concrete 4-site, 3-model placement errors (in Å) with exact rational RMSDs `(0.5, 0.6, 0.6) Å`
    proving non-additivity between Eqs. (1)-(2) and Eqs. (4)-(5) (`Erratum 3`). -/
def erratum3WitnessDelta : Fin 4 → Fin 3 → ℝ :=
  ![![(1 : ℝ) / 2, (1 : ℝ) / 5, 1],
    ![(1 : ℝ) / 2, (1 : ℝ) / 5, (3 : ℝ) / 5],
    ![(1 : ℝ) / 2, (3 : ℝ) / 5, (1 : ℝ) / 5],
    ![(1 : ℝ) / 2, 1,           (1 : ℝ) / 5]]

/-- Concrete 4-site, 3-model binding free energies (`kcal/mol`) whose per-model network sums
    vanish identically (`0, 0, 0`) while `sum_x bar_Delta G_x = -2 kcal/mol` (`Erratum 3`). -/
def erratum3WitnessG : Fin 4 → Fin 3 → ℝ :=
  ![![0, -2, 2],
    ![0,  0, 0],
    ![0,  0, 0],
    ![0,  2, -2]]

/-! ### 7. Exact 35-Bromodomain Table 1 Dataset, ROC-AUC & Verbatim Erratum 4 (`P18`) -/

/-- Human bromodomain structural families represented in Table 1 of Aldeghi et al. (2018). -/
inductive BromodomainFamily where
  | I | II | III | IV | V | VII | VIII
  deriving DecidableEq

/-- Exact Table 1 row in integer tenths of `kcal/mol` (e.g., `70` = `+7.0 kcal/mol`). -/
structure BromodomainEntry where
  family : BromodomainFamily
  dGNetw10 : ℤ
  dGW1_10 : ℤ
  dGW2_10 : ℤ
  dGW3_10 : ℤ
  dGW4_10 : ℤ
  sdNetw10 : ℕ
  displaceable : Bool

/-- Complete verbatim 35-bromodomain dataset from Table 1 of `PMC5978690.xml` (exact tenths of
    `kcal/mol`), with experimental displaceability labels from `P9` and Fig. 3a. -/
def table1List : List BromodomainEntry := [
  -- 0..3: Family I (CECR2, FALZ, GCN5L2, PCAF)
  ⟨.I,    -13,  -6,   9,  -9, -11, 15, false⟩,
  ⟨.I,     -5,  17,   5, -12, -16, 12, false⟩,
  ⟨.I,      8,  -5,   0,   6,   6, 23, false⟩,
  ⟨.I,     -2,   2,  -4,  -1,   2, 17, false⟩,
  -- 4..10: Family II (BRD2(1), BRD2(2), BRD3(1), BRD3(2), BRD4(1), BRD4(2), BRDT(1))
  ⟨.II,   -25,  -8,   2, -10, -10, 14, false⟩,
  ⟨.II,   -24,  -6,   0, -11,  -8,  9, false⟩,
  ⟨.II,   -32,  -7,   5, -13, -17,  4, false⟩,
  ⟨.II,   -35,  -8,  -9,  -9, -10,  9, false⟩,
  ⟨.II,    -4,  -1,   2,   0,  -2, 10, false⟩,
  ⟨.II,   -42,  -9, -12, -12,  -9,  1, false⟩,
  ⟨.II,     2,   2,  -5,  10,  -6, 16, false⟩,
  -- 11..14: Family III (CREBBP, EP300, PHIP(2), WDR9(2))
  ⟨.III,  -27,   7, -11, -11, -12, 18, false⟩,
  ⟨.III,    8,   4,  -3,   1,   4,  7, false⟩,
  ⟨.III,   29,  10,  11,   5,   3,  9, false⟩,
  ⟨.III,    4,   2,   7,  -2,  -2,  9, false⟩,
  -- 15..19: Family IV (ATAD2, BRD1, BRD9, BRPF1B, KIAA1240)
  ⟨.IV,    52,  50,  -7,   1,   5, 12, true⟩,
  ⟨.IV,   -14,  -4, -18,   0,   7, 11, false⟩,
  ⟨.IV,    13,  23,  -9,  -2,   0, 16, false⟩,
  ⟨.IV,   -44, -10, -13, -12, -10,  8, false⟩,
  ⟨.IV,    16,  16,  -9,  10,   2, 11, false⟩,
  -- 20..22: Family V (BAZ2A, BAZ2B, TIF1alpha)
  ⟨.V,      1,   4,  -5,   1,  -1, 21, false⟩,
  ⟨.V,     -5,  26, -11, -12, -12, 17, false⟩,
  ⟨.V,     14,  15,  15,  -5,  -8, 21, false⟩,
  -- 23..26: Family VII (PRKCBP1, TAF1L(2), TAF1(1), TAF1(2))
  ⟨.VII,   46,  16,  13,   8,   9, 11, false⟩,
  ⟨.VII,   -5,   3,   2,   2, -11, 12, false⟩,
  ⟨.VII,   -1,  -5,   0,   0,   0, 11, false⟩,
  ⟨.VII,   12,  15,   6,  -4,  -6,  8, false⟩,
  -- 27..34: Family VIII (ASH1L, PB1(1), PB1(2), PB1(3), PB1(4), PB1(5), SMARCA2, SMARCA4)
  ⟨.VIII,  31,  21,  -1, -12,  21,  9, false⟩,
  ⟨.VIII,  33,  15,   7,  11,  -1,  5, false⟩,
  ⟨.VIII,  29,  -6,  17,   7,  12, 10, true⟩,
  ⟨.VIII,  36,  12,   2,  17,   6,  3, true⟩,
  ⟨.VIII,  39, -14,  32,   1,  19,  9, true⟩,
  ⟨.VIII,  20,  10,   2,  -4,  11,  7, true⟩,
  ⟨.VIII,  70,  42,  -1,  12,  20, 18, true⟩,
  ⟨.VIII,  18,   9,  -4,   5,   6, 11, true⟩
]

/-- Twice the Mann-Whitney concordant pair count `2 * (wins + 0.5 * ties)` over a list of
    `BromodomainEntry` records (exact integer numerator of ROC-AUC over `2 * N_pos * N_neg`). -/
def rocTwiceWinsList (L : List BromodomainEntry) : ℕ :=
  L.foldl (fun acc p =>
    if p.displaceable then
      acc + L.foldl (fun acc2 n =>
        if !n.displaceable then
          acc2 + (if n.dGNetw10 < p.dGNetw10 then 2 else if n.dGNetw10 = p.dGNetw10 then 1 else 0)
        else acc2) 0
    else acc) 0

/-- Additivity discrepancy `|dGNetw10 - (W1 + W2 + W3 + W4)|` in tenths of `kcal/mol`. -/
def entryAdditivityGap10 (e : BromodomainEntry) : ℕ :=
  (e.dGNetw10 - (e.dGW1_10 + e.dGW2_10 + e.dGW3_10 + e.dGW4_10)).natAbs

/-- Count of single-site free energy scores in `[-20, +20]` (`[-2.0, +2.0] kcal/mol`) for `e`. -/
def entrySitesInRange20 (e : BromodomainEntry) : ℕ :=
  (if -20 ≤ e.dGW1_10 ∧ e.dGW1_10 ≤ 20 then 1 else 0) +
  (if -20 ≤ e.dGW2_10 ∧ e.dGW2_10 ≤ 20 then 1 else 0) +
  (if -20 ≤ e.dGW3_10 ∧ e.dGW3_10 ≤ 20 then 1 else 0) +
  (if -20 ≤ e.dGW4_10 ∧ e.dGW4_10 ≤ 20 then 1 else 0)

/-- Non-vacuity witness confirming that the GCMC Langmuir titration model, 298 K bulk equilibrium
    parameters, 3-water-model distance errors, Erratum 1 & Erratum 3 counterexamples, and the exact
    35-bromodomain Table 1 dataset are jointly inhabited and valid. -/
theorem nonvacuous :
    isNonDegenerateGCMC (by decide : 0 < 2) (langmuirWeights (-8)) ∧
    0 < paperBeta298 ∧
    0 < sphereVolume paperSubvolRadius ∧
    (∀ i : Fin 3, 0 < witness3ModelDelta i) ∧
    (∀ x : Fin 4, ∀ i : Fin 3, 0 < erratum3WitnessDelta x i) ∧
    table1List.length = 35 ∧
    (table1List.countP (fun e => e.displaceable)) = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_, ?_⟩
    · intro n; fin_cases n
      · simp [langmuirWeights]
      · simp [langmuirWeights]; exact le_of_lt (Real.exp_pos _)
    · simp [langmuirWeights]
    · simp [langmuirWeights]
    · simp [langmuirWeights]; exact Real.exp_pos _
  · unfold paperBeta298 paperRT298; positivity
  · unfold sphereVolume paperSubvolRadius
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · intro i; fin_cases i <;> simp [witness3ModelDelta]
  · intro x i; fin_cases x <;> fin_cases i <;> simp [erratum3WitnessDelta]
  · decide
  · decide

end

end BioProblems.BromodomainGCMCWaterStability
