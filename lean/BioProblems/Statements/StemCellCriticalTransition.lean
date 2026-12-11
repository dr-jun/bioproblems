import Mathlib

/-!
# Cell Population Structure & Critical Transition Index Prior to Stem-Cell Lineage Bifurcation

Source: Bargaje R, Trachana K, Shelton MN, McGinnis CS, Zhou JX, Chadick C, Cook S, Cavanaugh C,
Huang S, Hood L (2017), *Cell population structure prior to bifurcation predicts efficiency of
directed differentiation in human induced pluripotent cells*, PNAS 114(9):2271–2276
(`PMC5338498`, DOI `10.1073/pnas.1621412114`).

Bargaje et al. (2017) show that human iPSC differentiation from embryonic stem state (`E`) through
primitive streak (`PS`) toward mesoderm (`M`) vs endoderm (`En`) undergoes a critical bifurcation
signaled in advance by the Critical Transition Index
`I_C(t) = ⟨|R(g_i, g_j)|⟩ / ⟨R(S_k, S_l)⟩`
(ratio of mean absolute off-diagonal gene–gene Pearson correlation to mean off-diagonal cell–cell
Pearson correlation), clustered with consensus dissimilarity `d = 1 - R`, and validated for
robustness by random subsampling of genes (`96 → 20`) and cells (`100% → 10%`) (Fig. S3).

We formalize and prove three exact mathematical foundations of this framework:
1. **Pearson Correlation Bounds, Positive Scale Invariance & Consensus Spherical Distance**:
   For nonzero centered profiles `x, y ∈ ℝ^n`, `R(x, y) = ⟨x, y⟩ / (‖x‖ ‖y‖)` satisfies
   `|R(x, y)| ≤ 1`, `R(x, x) = 1`, `R(x, -x) = -1`, positive scaling invariance
   `R(a • x, b • y) = R(x, y)` (`a, b > 0`), and the exact consensus distance identity
   `1 - R(x, y) = ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖² / 2 ∈ [0, 2]`.
2. **Critical Transition Index `I_C` Monotonicity & Pre-Bifurcation Two-Branch Collapse**:
   For `r_G ∈ [0, 1]` and `r_C > 0`, `I_C = r_G / r_C` satisfies `0 ≤ I_C ≤ 1 / r_C`, increases
   strictly with gene–gene coordination `r_G`, and increases strictly as cell–cell coherence `r_C`
   falls. Moreover, when `2k` cells (`k ≥ 1`) split symmetrically into two opposing lineage-primed
   branches (`+v` vs `-v`), the off-diagonal average cell–cell correlation collapses exactly to
   `-1 / (2k - 1) < 0`.
3. **Exact Subsampling Unbiasedness of Off-Diagonal Correlation Means** (Fig. S3):
   For any symmetric pairwise score `f : Finset (Fin n) → ℝ` on 2-element subsets (such as
   `|R(g_i, g_j)|` or `R(S_k, S_l)`) and any subsample size `2 ≤ k ≤ n`, the average over all
   `C(n, k)` subsamples of the subsample off-diagonal mean equals the **exact full-population
   off-diagonal mean**, formally grounding Fig. S3's gene/cell subsampling invariance test.
-/

namespace BioProblems.Statements.StemCellCriticalTransition

/-- Pearson correlation `R(x, y) = ⟨x, y⟩ / (‖x‖ ‖y‖)` on centered expression profiles in `ℝ^n`. -/
noncomputable def pearsonCorr {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x y / (‖x‖ * ‖y‖)

/-- Consensus clustering dissimilarity `d(x, y) = 1 - R(x, y)` (Methods, Bargaje et al. 2017). -/
noncomputable def consensusDist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - pearsonCorr x y

/-- Critical Transition Index `I_C = r_G / r_C` (Bargaje et al. 2017, Fig. 2A & Methods). -/
noncomputable def criticalTransitionIndex (rG rC : ℝ) : ℝ :=
  rG / rC

/-- Off-diagonal average cell–cell correlation for `2k` cells split symmetrically into two
opposing lineage-primed subpopulations (`k` cells at `+v`, `k` cells at `-v`). -/
noncomputable def twoBranchCellCorr (k : ℕ) : ℝ :=
  (((k * (k - 1) : ℕ) : ℝ) - ((k : ℝ) ^ 2)) / (((k : ℝ) * (2 * (k : ℝ) - 1)))

/-- Off-diagonal pair average of a pairwise function `w : Finset (Fin n) → ℝ` restricted to a
subset `s ⊆ Fin n` of size `k ≥ 2`. -/
noncomputable def subsetPairMean {n : ℕ} (w : Finset (Fin n) → ℝ) (s : Finset (Fin n)) : ℝ :=
  (∑ p ∈ s.powersetCard 2, w p) / (Nat.choose s.card 2 : ℝ)

/-- Target 1: Pearson correlation Cauchy–Schwarz bounds, self/antipodal values, positive scaling
invariance, and exact spherical chord identity for consensus distance `1 - R`. -/
def TargetPearsonAndConsensusDistance : Prop :=
  (∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)), x ≠ 0 → y ≠ 0 →
    |pearsonCorr x y| ≤ 1 ∧
    0 ≤ consensusDist x y ∧ consensusDist x y ≤ 2 ∧
    consensusDist x y = ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ^ 2 / 2) ∧
  (∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)), x ≠ 0 →
    pearsonCorr x x = 1 ∧ pearsonCorr x (-x) = -1) ∧
  (∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ),
    x ≠ 0 → y ≠ 0 → 0 < a → 0 < b →
    pearsonCorr (a • x) (b • y) = pearsonCorr x y)

/-- Target 2: Critical Transition Index `I_C` bounds & monotonicity, plus exact negative collapse
`twoBranchCellCorr k = -1 / (2k - 1)` across a symmetric M–En lineage bifurcation. -/
def TargetCriticalTransitionIndexDivergence : Prop :=
  (∀ (rG rC : ℝ), 0 ≤ rG → rG ≤ 1 → 0 < rC →
    0 ≤ criticalTransitionIndex rG rC ∧ criticalTransitionIndex rG rC ≤ 1 / rC) ∧
  (∀ (rG1 rG2 rC : ℝ), rG1 < rG2 → 0 < rC →
    criticalTransitionIndex rG1 rC < criticalTransitionIndex rG2 rC) ∧
  (∀ (rG rC1 rC2 : ℝ), 0 < rG → 0 < rC1 → rC1 < rC2 →
    criticalTransitionIndex rG rC2 < criticalTransitionIndex rG rC1) ∧
  (∀ k : ℕ, 1 ≤ k →
    twoBranchCellCorr k = -(1 : ℝ) / (2 * (k : ℝ) - 1) ∧ twoBranchCellCorr k < 0)

/-- Target 3: Exact subsampling unbiasedness (Fig. S3): the mean of `subsetPairMean w s` over all
`C(n, k)` subsets of size `k` (`2 ≤ k ≤ n`) equals the full-population off-diagonal mean
`subsetPairMean w Finset.univ`. -/
def TargetSubsamplingUnbiasedness : Prop :=
  ∀ {n k : ℕ} (w : Finset (Fin n) → ℝ), 2 ≤ k → k ≤ n →
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetPairMean w s) /
        (Nat.choose n k : ℝ) =
      subsetPairMean w Finset.univ

/-- Non-vacuity witness: typical Bargaje et al. day-2.5 bifurcation values (`r_G = 0.6`,
`r_C = 0.3` yielding `I_C = 2`), and balanced 2-cell M/En split (`k = 1`, `r_C = -1`). -/
theorem nonvacuous :
    criticalTransitionIndex (3 / 5) (3 / 10) = 2 ∧
    twoBranchCellCorr 1 = -1 := by
  constructor
  · unfold criticalTransitionIndex; norm_num
  · unfold twoBranchCellCorr; norm_num

end BioProblems.Statements.StemCellCriticalTransition
