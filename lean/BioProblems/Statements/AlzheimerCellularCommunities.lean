import Mathlib

/-!
# Cellular Communities in Brain Ageing and Alzheimer's Disease (BEYOND)

Source: Green GS, Fujita M, Yang H-S, Taga M, Cain A, McCabe C, Comandante-Lou N, White CC,
Schmidtner AK, Zeng L, Sigalov A, Wang Y, Regev A, Klein H-U, Menon V, Bennett DA, Habib N,
De Jager PL (2024), *Cellular communities reveal trajectories of brain ageing and Alzheimer's
disease*, Nature 633:803–813 (`PMC11877878`, DOI `10.1038/s41586-024-07871-6`).

We formalize three core mathematical pillars from the paper's Methods (along with two genuine
published equation errata identified in `PMC11877878` display equations `FD1` and `FD2`):

1. **Subpopulation Proportion Simplex, Printed `FD1` Erratum, and Square-Root Variance-Stabilizing
   Transform** (Methods, *Computation of subpopulation proportions*, `FD1`; *Statistical analysis
   associating subpopulations to AD-related traits*, `M2`):
   - Corrected within-class proportion `[P]_{ds} = n_{ds} / ∑_{k ∈ C(s)} n_{dk}` (matching
     `BEYOND_DLPFC` `3.create.proportion.matrix.R`) lies on the probability simplex `Δ^{m-1}` and
     is invariant to library-depth rescaling.
   - The square-root regression transform `√[P]_{ds}` maps `Δ^{m-1}` onto the positive orthant of
     the unit sphere `S^{m-1}_+`, expands rare glial proportions (`√p ≥ p`), and stabilizes
     binomial/multinomial delta-method variance to `(1 - p) / (4N) ≤ 1 / (4N)` uniformly as
     `p → 0⁺`.
   - **Erratum 1 (`FD1` index typo in `PMC11877878`)**: The printed denominator
     `∑_{k ∈ C(s)} n_{ds}` sums `n_{ds}` instead of `n_{dk}`, collapsing identically to `1 / |C(s)|`
     for every positive count `n_{ds} > 0` (witnessed on the 16-subpopulation microglia class).

2. **snRNA + Bulk RNA-seq Meta-Analysis Weighted `z`-Statistic: Linear Convex-Combination Bounds,
   Inverse-Variance Optimality, Stouffer Unit-Variance Calibration, and Printed `FD2` Erratum**
   (Methods, *Statistical analysis associating subpopulations to AD-related traits*, `FD2`, citing
   Willer, Li & Abecasis 2010 METAL; discovery `n_sn = 437`, replication `n_bulk = 673`, total
   `N = 1,110`):
   - Linear sample-size average `z_lin = (n_sn * t_sn + n_bulk * t_bulk) / (n_sn + n_bulk)` lies
     strictly within `[min t_sn t_bulk, max t_sn t_bulk]`, is the unique minimum-variance
     inverse-variance-weighted (IVW) estimator for unbiased effect sizes with `Var = c / n_i`, yet
     suffers strict null-variance deflation `1/2 ≤ Var₀(z_lin) < 1` when applied to unit-variance
     `t`-statistics (`Var₀ = 321949 / 616050 ≈ 0.5226` for ROSMAP `437` vs `673`).
   - Corrected METAL/Stouffer statistic
     `z_Stouffer = (√n_sn * t_sn + √n_bulk * t_bulk) / √(n_sn + n_bulk)` (implemented in
     `2.trait.associations.R`) has exact unit null variance `Var₀ = 1`, amplifies concordant
     signals (`z_Stouffer > t > 0`), and achieves the Cauchy–Schwarz maximum SNR among all
     unit-variance combinations.
   - **Erratum 2 (`FD2` malformed split radical in `PMC11877878`)**: The printed denominator
     `√(n_sn +) √n_bulk` splits the radical; reading it as `√n_sn + √n_bulk` shrinks `z_Stouffer`
     by `√(n_sn + n_bulk) / (√n_sn + √n_bulk) < 1` and deflates null variance into `[1/2, 1)`.

3. **BEYOND Adaptive RBF Dynamics Similarity Kernel and Markov Affinity Transition Stochasticity**
   (Methods, *BEYOND analysis — Step 4: constructing cellular communities*, `M13`–`M20`; *Markov
   affinity-based graph imputation of Visium spots*, MAGIC with `knn = 5, t = 3`):
   - Diagonal trajectory weights `W` (`1/t₁` on prAD and `1/t₂` on ABA) sum to `2` regardless of
     `t₁, t₂ > 0`, inducing a symmetric non-negative zero-diagonal Mahalanobis quadratic form `M`.
   - Adaptive RBF kernel `K_{sk} = exp(-M_{sk} / (σ_s σ_k))` is symmetric, bounded in `(0, 1]`
     with unit diagonal, and **exactly scale-invariant** under `M ↦ c·M, σ ↦ √c·σ` (`c > 0`),
     justifying `W ← W / min(W)` in `BEYOND_DLPFC`; clipping entries `< 10⁻⁴` to `0` preserves
     symmetry, unit diagonal, and row sums `≥ 1`.
   - Row-normalized Markov affinity transition operator `T = D⁻¹ A` and every diffusion power `T^t`
     (including MAGIC's `t = 3`) are row-stochastic, reversible with detailed balance against the
     degree-normalized stationary distribution `π_s = d_s / ∑_j d_j`, and range-preserving
     (convex-contracting) on imputed gene expression profiles.
-/

namespace BioProblems.Statements.AlzheimerCellularCommunities

/-! ### Section 1: Subpopulation Proportions, Printed `FD1`, and Square-Root Transform -/

/-- Corrected within-cell-class subpopulation proportion `[P]_{ds} = n_{ds} / ∑_{k ∈ C(s)} n_{dk}`
(Methods, *Computation of subpopulation proportions*; implemented in `3.create.proportion.matrix.R`). -/
noncomputable def subpopProportion {m : ℕ} (n : Fin m → ℝ) (s : Fin m) : ℝ :=
  n s / ∑ k : Fin m, n k

/-- Literally printed `FD1` in `PMC11877878` Methods (*Computation of subpopulation proportions*),
where the denominator sums `n_{ds}` instead of `n_{dk}` over `k ∈ C(s)`. -/
noncomputable def printedFD1Proportion {m : ℕ} (n : Fin m → ℝ) (s : Fin m) : ℝ :=
  n s / ∑ _k : Fin m, n s

/-- Square-root variance-stabilizing proportion `√[P]_{ds}` used for AD trait regression (`M2`)
and CelMod bulk deconvolution. -/
noncomputable def sqrtProportion {m : ℕ} (n : Fin m → ℝ) (s : Fin m) : ℝ :=
  Real.sqrt (subpopProportion n s)

/-- Binomial/multinomial sampling variance `p (1 - p) / N` of an empirical proportion `p̂`. -/
noncomputable def binomialVar (N p : ℝ) : ℝ :=
  p * (1 - p) / N

/-- First-order delta-method variance `(d/dp √p)² · p(1 - p)/N` of the square-root transform. -/
noncomputable def sqrtDeltaVar (N p : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt p)) ^ 2 * binomialVar N p

/-! ### Section 2: snRNA + Bulk RNA-seq Meta-Analysis Weighted `z`-Statistic -/

/-- Sample-size linear convex average `(n_sn * t_sn + n_bulk * t_bulk) / (n_sn + n_bulk)`
(plain-text stripped form of `FD2`; inverse-variance weighted estimator for effect sizes with
`Var = c / n_i`). -/
noncomputable def metaZLinear (nSn nBulk tSn tBulk : ℝ) : ℝ :=
  (nSn * tSn + nBulk * tBulk) / (nSn + nBulk)

/-- Corrected METAL / Stouffer sample-size-weighted `z`-statistic
`(√n_sn * t_sn + √n_bulk * t_bulk) / √(n_sn + n_bulk)` (Willer et al. 2010 Ref. 56;
`2.trait.associations.R` line 137). -/
noncomputable def metaZStouffer (nSn nBulk tSn tBulk : ℝ) : ℝ :=
  (Real.sqrt nSn * tSn + Real.sqrt nBulk * tBulk) / Real.sqrt (nSn + nBulk)

/-- Convex `√n`-weighted combination obtained by reading the malformed split radical denominator
`√(n_sn +) √n_bulk` in `PMC11877878` `FD2` as `√n_sn + √n_bulk`. -/
noncomputable def metaZSplitRadical (nSn nBulk tSn tBulk : ℝ) : ℝ :=
  (Real.sqrt nSn * tSn + Real.sqrt nBulk * tBulk) / (Real.sqrt nSn + Real.sqrt nBulk)

/-- Null variance of `metaZLinear` under independent `N(0, 1)` test statistics `t_sn, t_bulk`. -/
noncomputable def linearNullVar (nSn nBulk : ℝ) : ℝ :=
  (nSn / (nSn + nBulk)) ^ 2 + (nBulk / (nSn + nBulk)) ^ 2

/-- Null variance of `metaZStouffer` under independent `N(0, 1)` test statistics `t_sn, t_bulk`. -/
noncomputable def stoufferNullVar (nSn nBulk : ℝ) : ℝ :=
  (Real.sqrt nSn / Real.sqrt (nSn + nBulk)) ^ 2 + (Real.sqrt nBulk / Real.sqrt (nSn + nBulk)) ^ 2

/-- Null variance of `metaZSplitRadical` under independent `N(0, 1)` test statistics `t_sn, t_bulk`. -/
noncomputable def splitRadicalNullVar (nSn nBulk : ℝ) : ℝ :=
  (Real.sqrt nSn / (Real.sqrt nSn + Real.sqrt nBulk)) ^ 2 +
    (Real.sqrt nBulk / (Real.sqrt nSn + Real.sqrt nBulk)) ^ 2

/-- Variance of an unbiased linear combination `w * β̂_sn + (1 - w) * β̂_bulk` of independent
effect-size estimators with variances `c / n_sn` and `c / n_bulk`. -/
noncomputable def ivwEffectVar (c nSn nBulk w : ℝ) : ℝ :=
  w ^ 2 * (c / nSn) + (1 - w) ^ 2 * (c / nBulk)

/-! ### Section 3: BEYOND Adaptive RBF Kernel & Markov Affinity Transition Operator -/

/-- Diagonal weight vector of `W` in BEYOND Step 4: `1/t₁` on the first `t₁` (prAD) pseudotime
grid points and `1/t₂` on the remaining `t₂` (ABA) grid points. -/
noncomputable def trajDiagWeight (t1 t2 : ℕ) (j : Fin (t1 + t2)) : ℝ :=
  if j.val < t1 then 1 / (t1 : ℝ) else 1 / (t2 : ℝ)

/-- Weighted trajectory Mahalanobis quadratic form `M_{sk} = (x_s - x_k)^⊤ W (x_s - x_k)`
(BEYOND Step 4, `M13`). -/
noncomputable def weightedTrajDistSq {m t1 t2 : ℕ}
    (x : Fin m → Fin (t1 + t2) → ℝ) (s k : Fin m) : ℝ :=
  ∑ j : Fin (t1 + t2), trajDiagWeight t1 t2 j * (x s j - x k j) ^ 2

/-- Adaptive RBF dynamics similarity kernel `K_{sk} = exp(-M_{sk} / (σ_s σ_k))`
(BEYOND Step 4, `M18`). -/
noncomputable def adaptiveRBFKernel {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (sig : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun s k => Real.exp (-(M s k / (sig s * sig k)))

/-- Threshold-clipped dynamics adjacency matrix `A_dyn`, zeroing entries strictly below `eps`
(`eps = 10⁻⁴` in BEYOND Step 4, `M18`–`M19`). -/
noncomputable def clippedRBFAdjacency {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (sig : Fin m → ℝ) (eps : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun s k =>
    if adaptiveRBFKernel M sig s k < eps then 0 else adaptiveRBFKernel M sig s k

/-- Row degree `d_s = ∑_k A_{sk}` of an affinity matrix `A`. -/
noncomputable def rowSum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (s : Fin m) : ℝ :=
  ∑ k : Fin m, A s k

/-- Row-normalized Markov affinity transition operator `T_{sk} = A_{sk} / ∑_j A_{sj}`
(used in BEYOND/Palantir Markov chains and MAGIC Visium spot imputation with `t = 3`). -/
noncomputable def markovTransition {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun s k => A s k / rowSum A s

/-- Degree-normalized reversible stationary distribution `π_s = d_s / ∑_j d_j`. -/
noncomputable def stationaryDist {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (s : Fin m) : ℝ :=
  rowSum A s / ∑ j : Fin m, rowSum A j

/-! ### Formal Verification Targets -/

/-- Target 1: Subpopulation proportion simplex geometry, unit-sphere square-root variance
stabilization, and formal proof + 16-subpopulation microglia counterexample of the published `FD1`
denominator index erratum in `PMC11877878`. -/
def TargetSubpopSimplexAndSqrtStabilization : Prop :=
  (∀ (m : ℕ) (n : Fin m → ℝ),
    (∀ k, 0 ≤ n k) → 0 < ∑ k : Fin m, n k →
    (∀ s, 0 ≤ subpopProportion n s ∧ subpopProportion n s ≤ 1) ∧
    (∑ s : Fin m, subpopProportion n s = 1) ∧
    (∀ c : ℝ, 0 < c → ∀ s, subpopProportion (fun k => c * n k) s = subpopProportion n s) ∧
    (∀ s, 0 ≤ sqrtProportion n s ∧ sqrtProportion n s ≤ 1) ∧
    (∀ s, subpopProportion n s ≤ sqrtProportion n s) ∧
    (∑ s : Fin m, (sqrtProportion n s) ^ 2 = 1)) ∧
  (∀ (N p : ℝ), 0 < N → 0 < p → p ≤ 1 →
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt p)) p ∧
    sqrtDeltaVar N p = (1 - p) / (4 * N) ∧
    0 ≤ sqrtDeltaVar N p ∧
    sqrtDeltaVar N p ≤ 1 / (4 * N)) ∧
  (∀ (m : ℕ) (n : Fin m → ℝ) (s : Fin m),
    0 < m → 0 < n s → printedFD1Proportion n s = 1 / (m : ℝ)) ∧
  (∃ (n : Fin 16 → ℝ),
    (∀ k, 0 ≤ n k) ∧
    (∑ k : Fin 16, n k = 200) ∧
    subpopProportion n 0 = 1 / 4 ∧
    printedFD1Proportion n 0 = 1 / 16 ∧
    printedFD1Proportion n 0 ≠ subpopProportion n 0)

/-- Target 2: Complete variance-vs-inverse-variance analysis of the snRNA + bulk RNA-seq
meta-analysis `z`-statistic: linear convex bounds and IVW optimality for `Var ∝ 1/n` effect sizes,
strict null-variance deflation for unit-variance `t`-statistics, Stouffer/METAL unit-variance
calibration and Cauchy–Schwarz SNR optimality, and formal characterization + ROSMAP (`n_sn = 437`,
`n_bulk = 673`) counterexample of the malformed `FD2` split-radical denominator. -/
def TargetMetaAnalysisZAndVariance : Prop :=
  (∀ (nSn nBulk : ℝ), 0 < nSn → 0 < nBulk →
    (∀ tSn tBulk : ℝ,
      min tSn tBulk ≤ metaZLinear nSn nBulk tSn tBulk ∧
      metaZLinear nSn nBulk tSn tBulk ≤ max tSn tBulk) ∧
    (∀ t : ℝ, metaZLinear nSn nBulk t t = t) ∧
    (1 / 2 ≤ linearNullVar nSn nBulk ∧ linearNullVar nSn nBulk < 1) ∧
    (linearNullVar nSn nBulk = 1 / 2 ↔ nSn = nBulk) ∧
    (∀ (c w : ℝ), 0 < c →
      c / (nSn + nBulk) ≤ ivwEffectVar c nSn nBulk w ∧
      ivwEffectVar c nSn nBulk (nSn / (nSn + nBulk)) = c / (nSn + nBulk))) ∧
  (∀ (nSn nBulk : ℝ), 0 < nSn → 0 < nBulk →
    stoufferNullVar nSn nBulk = 1 ∧
    (∀ t : ℝ, 0 < t → t < metaZStouffer nSn nBulk t t) ∧
    (∀ tSn tBulk : ℝ,
      |metaZStouffer nSn nBulk tSn tBulk| ≤ Real.sqrt (tSn ^ 2 + tBulk ^ 2)) ∧
    (∀ w1 w2 : ℝ, w1 ^ 2 + w2 ^ 2 = 1 →
      w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk ≤ Real.sqrt (nSn + nBulk))) ∧
  (∀ (nSn nBulk : ℝ), 0 < nSn → 0 < nBulk →
    (∀ tSn tBulk : ℝ,
      metaZSplitRadical nSn nBulk tSn tBulk =
        (Real.sqrt (nSn + nBulk) / (Real.sqrt nSn + Real.sqrt nBulk)) *
          metaZStouffer nSn nBulk tSn tBulk) ∧
    (1 / 2 ≤ splitRadicalNullVar nSn nBulk ∧ splitRadicalNullVar nSn nBulk < 1)) ∧
  (linearNullVar 437 673 = 321949 / 616050 ∧
    stoufferNullVar 437 673 = 1 ∧
    metaZLinear 437 673 3 3 = 3 ∧
    metaZSplitRadical 437 673 3 3 = 3 ∧
    3 < metaZStouffer 437 673 3 3)

/-- Target 3: BEYOND trajectory weight balance, adaptive RBF similarity kernel symmetry, bounds,
scale invariance, and clipping preservation, together with Markov affinity transition stochasticity
across all diffusion powers `T^t` (including MAGIC `t = 3`), detailed-balance reversibility, and
range-preserving gene-expression imputation. -/
def TargetAdaptiveRBFAndMarkovStochasticity : Prop :=
  (∀ (t1 t2 : ℕ), 0 < t1 → 0 < t2 →
    (∑ j : Fin (t1 + t2), trajDiagWeight t1 t2 j = 2) ∧
    (∀ (m : ℕ) (x : Fin m → Fin (t1 + t2) → ℝ),
      (∀ s k, 0 ≤ weightedTrajDistSq x s k) ∧
      (∀ s k, weightedTrajDistSq x s k = weightedTrajDistSq x k s) ∧
      (∀ s, weightedTrajDistSq x s s = 0))) ∧
  (∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ) (sig : Fin m → ℝ),
    (∀ s k, 0 ≤ M s k) → (∀ s k, M s k = M k s) → (∀ s, M s s = 0) → (∀ s, 0 < sig s) →
    (∀ s k, 0 < adaptiveRBFKernel M sig s k ∧ adaptiveRBFKernel M sig s k ≤ 1) ∧
    (∀ s k, adaptiveRBFKernel M sig s k = adaptiveRBFKernel M sig k s) ∧
    (∀ s, adaptiveRBFKernel M sig s s = 1) ∧
    (∀ s k, adaptiveRBFKernel M sig s k = 1 ↔ M s k = 0) ∧
    (∀ c : ℝ, 0 < c →
      adaptiveRBFKernel (c • M) (fun s => Real.sqrt c * sig s) = adaptiveRBFKernel M sig) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      let A := clippedRBFAdjacency M sig eps
      (∀ s k, 0 ≤ A s k ∧ A s k ≤ 1) ∧
      (∀ s k, A s k = A k s) ∧
      (∀ s, A s s = 1) ∧
      (∀ s, 1 ≤ rowSum A s))) ∧
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    0 < m → (∀ s k, 0 ≤ A s k) → (∀ s k, A s k = A k s) → (∀ s, 0 < rowSum A s) →
    let T := markovTransition A
    (∀ t : ℕ, (∀ s k, 0 ≤ (T ^ t) s k) ∧ (∀ s, ∑ k : Fin m, (T ^ t) s k = 1)) ∧
    (∀ s, 0 < stationaryDist A s) ∧
    (∑ s : Fin m, stationaryDist A s = 1) ∧
    (∀ s k, stationaryDist A s * T s k = stationaryDist A k * T k s) ∧
    (∀ (t : ℕ) (k : Fin m), ∑ s : Fin m, stationaryDist A s * (T ^ t) s k = stationaryDist A k) ∧
    (∀ (t : ℕ) (y : Fin m → ℝ) (lo hi : ℝ),
      (∀ k, lo ≤ y k ∧ y k ≤ hi) →
      (∀ s, lo ≤ Matrix.mulVec (T ^ t) y s ∧ Matrix.mulVec (T ^ t) y s ≤ hi)))

/-! ### Non-Vacuity Witness -/

/-- Concrete microglia count profile (`16` subpopulations, `200` total nuclei: `50` in `Mic.13`
and `10` in each of the remaining `15` subpopulations, matching the paper's empirical mean of
`~198` microglial nuclei per donor). -/
noncomputable def witnessMicCounts : Fin 16 → ℝ :=
  fun i => if i.val = 0 then 50 else 10

/-- Non-vacuity witness instantiating the paper's empirical parameters: 16-subpopulation microglia
count profile (`200` nuclei), ROSMAP discovery (`437`) + replication (`673`) cohort meta-analysis
null variances, and asymmetric two-trajectory BEYOND diagonal weights (`t₁ = 2, t₂ = 3`). -/
theorem nonvacuous :
    subpopProportion witnessMicCounts 0 = 1 / 4 ∧
    sqrtProportion witnessMicCounts 0 = 1 / 2 ∧
    printedFD1Proportion witnessMicCounts 0 = 1 / 16 ∧
    sqrtDeltaVar 200 (1 / 4) = 3 / 3200 ∧
    linearNullVar 437 673 = 321949 / 616050 ∧
    stoufferNullVar 437 673 = 1 ∧
    ∑ j : Fin (2 + 3), trajDiagWeight 2 3 j = 2 := by
  have hsum : ∑ k : Fin 16, witnessMicCounts k = 200 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
    have h0 : witnessMicCounts 0 = 50 := by simp [witnessMicCounts]
    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 16), witnessMicCounts k = 150 := by
      have hEq : ∀ k ∈ Finset.univ.erase (0 : Fin 16), witnessMicCounts k = 10 := by
        intro k hk
        have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hv : k.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [witnessMicCounts, hv]
      rw [Finset.sum_congr rfl hEq, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      norm_num
    linarith
  have hprop : subpopProportion witnessMicCounts 0 = 1 / 4 := by
    unfold subpopProportion
    rw [hsum]
    have h0 : witnessMicCounts 0 = 50 := by simp [witnessMicCounts]
    rw [h0]
    norm_num
  refine ⟨hprop, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sqrtProportion
    rw [hprop]
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · unfold printedFD1Proportion
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h0 : witnessMicCounts 0 = 50 := by simp [witnessMicCounts]
    rw [h0]
    norm_num
  · unfold sqrtDeltaVar binomialVar
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · unfold linearNullVar
    norm_num
  · unfold stoufferNullVar
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 437),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 673),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 437 + 673)]
    norm_num
  · rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin 2, trajDiagWeight 2 3 (Fin.castAdd 3 i) = 1 := by
      have hEq : ∀ i : Fin 2, trajDiagWeight 2 3 (Fin.castAdd 3 i) = 1 / 2 := by
        intro i
        unfold trajDiagWeight
        have hi : (Fin.castAdd 3 i).val < 2 := i.isLt
        rw [if_pos hi]
        norm_num
      rw [Finset.sum_congr rfl (fun i _ => hEq i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      norm_num
    have h2 : ∑ i : Fin 3, trajDiagWeight 2 3 (Fin.natAdd 2 i) = 1 := by
      have hEq : ∀ i : Fin 3, trajDiagWeight 2 3 (Fin.natAdd 2 i) = 1 / 3 := by
        intro i
        unfold trajDiagWeight
        have hi : ¬ (Fin.natAdd 2 i).val < 2 := by
          change ¬ (2 + i.val < 2)
          omega
        rw [if_neg hi]
        norm_num
      rw [Finset.sum_congr rfl (fun i _ => hEq i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      norm_num
    linarith

end BioProblems.Statements.AlzheimerCellularCommunities
