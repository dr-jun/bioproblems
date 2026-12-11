import Mathlib

/-!
# CD19 CAR-T Clonal Kinetics and TCRB Repertoire Diversity

Source: Sheih A, Voillet V, Hanafi L-A, DeBerg HA, Yajima M, Hawkins R, Gersuk V, Riddell SR,
Maloney DG, Wohlfahrt ME, Pande D, Enstrom MR, Kiem H-P, Adair JE, Gottardo R, Linsley PS,
Turtle CJ (2020), *Clonal kinetics and single-cell transcriptional profiling of CAR-T cells in
patients undergoing CD19 CAR-T immunotherapy*, Nature Communications 11:219
(`PMC6954177`, PMID `31924795`, DOI `10.1038/s41467-019-13880-1`).

We formalize the core quantitative TCRB repertoire diversity and clonal kinetics equations from
Results (*Clonal diversity of CAR-T cells decreases after infusion*, Figs. 1c–d; *CAR-T cells
display different clonal kinetics after infusion*, Figs. 2–3; Table 1) and Methods (*CAR-T cell
isolation, enumeration, and immunophenotyping*; *TCRB sequencing*):

1. **TCRB Repertoire Shannon Entropy Bounds & Extreme Characterizations** (Results Fig. 1c;
   Methods *TCRB sequencing*):
   For a repertoire of `M ≥ 1` distinct CD8+ CAR-T TCRB clonotypes with relative frequencies
   `p : Fin M → ℝ` (`p i ≥ 0`, `∑ i, p i = 1`), the Shannon entropy
   `H(p) = -∑ i, p i * log (p i)` satisfies `0 ≤ H(p) ≤ log M`, attains its unique maximum
   `log M` iff `p` is uniform (`p i = 1 / M`, maximally polyclonal infusion product), and vanishes
   iff `p` is monoclonal (`p k = 1` for a single clonotype `k`).
2. **Normalized Clonality Bounds & Strict Increase Under Clonal Dominance** (Results Figs. 1c–d,
   ALL-2 46.0% and NHL-2 16.8% dominant TCRB clonotypes; Methods *TCRB sequencing*):
   For `M ≥ 2`, the normalized TCRB clonality `C(p) = 1 - H(p) / log M` lies in `[0, 1]`, vanishes
   iff `p` is uniform, equals `1` iff `p` is monoclonal, strictly increases under any pairwise
   clonal-dominance mass transfer `δ ∈ (0, p b]` from a smaller/equal clone `b` to a larger/equal
   clone `a`, and strictly increases with exact positive derivative
   `dC/dq = log(((M - 1) * q) / (1 - q)) / log M > 0` along the dominant-clone repertoire family
   `p₀ = q ∈ [1/M, 1]`, `pᵢ = (1 - q)/(M - 1)` (`i ≠ 0`).
3. **Two-Clone Differential Exponential Expansion Ratio & Relative-vs-Absolute Identifiability**
   (Results Fig. 3a–c, Fig. 7, Table 1; Methods *CAR-T cell isolation, enumeration, and
   immunophenotyping* & *TCRB sequencing*):
   For two CAR-T clones with Day 0 absolute blood counts `N₁₀, N₂₀ > 0` (calculated from infused
   dose and `BloodVol = Weight * AvgBloodVol`, `65 ml/kg` women, `75 ml/kg` men) and net in vivo
   rates `r₁, r₂`, the expansion ratio `R(t) = N₁(t) / N₂(t)` obeys `R(t) = (N₁₀/N₂₀) exp((r₁-r₂)t)`,
   log-linearity, ODE `R'(t) = (r₁-r₂) R(t)`, strict monotonicity and unique positive rank-reversal
   time `t* = log(N₂₀/N₁₀)/(r₁-r₂)` when `N₁₀ < N₂₀` and `r₁ > r₂`, logistic relative-frequency
   ODE `f₁'(t) = (r₁-r₂) f₁(t)(1 - f₁(t))`, and exact invariance under common rate shifts
   `rᵢ ↦ rᵢ + c`, formalizing why relative frequency alone cannot separate absolute clonal expansion
   from slower contraction.
-/

namespace BioProblems.Statements.CARTClonalKinetics

/-- A valid CD8+ CAR-T TCRB repertoire probability distribution over `M` distinct clonotypes:
each clonotype relative frequency `p i` is non-negative and the frequencies sum to `1`
(Methods, *TCRB sequencing*). -/
def IsRepertoire {M : ℕ} (p : Fin M → ℝ) : Prop :=
  (∀ i : Fin M, 0 ≤ p i) ∧ ∑ i : Fin M, p i = 1

/-- Maximally polyclonal uniform repertoire assigning equal frequency `1 / M` to all `M` clones. -/
noncomputable def uniformRepertoire (M : ℕ) : Fin M → ℝ :=
  fun _ => (1 : ℝ) / (M : ℝ)

/-- Completely monoclonal repertoire concentrated on a single clonotype `k`. -/
noncomputable def monoclonalRepertoire {M : ℕ} (k : Fin M) : Fin M → ℝ :=
  fun i => if i = k then 1 else 0

/-- Shannon entropy index `H(p) = -∑ i, p i * log (p i)` of a TCRB clonotype repertoire
(Results Fig. 1c; Methods, *TCRB sequencing*), using `0 * log 0 = 0` via Mathlib's `Real.log 0 = 0`. -/
noncomputable def shannonEntropy {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  -∑ i : Fin M, p i * Real.log (p i)

/-- Normalized TCRB clonality `C(p) = 1 - H(p) / log M` for a repertoire of `M ≥ 2` clonotypes
(complement of Pielou evenness, rising from `0` at uniform diversity to `1` at monoclonality). -/
noncomputable def normalizedClonality {M : ℕ} (p : Fin M → ℝ) : ℝ :=
  1 - shannonEntropy p / Real.log (M : ℝ)

/-- Pairwise clonal-dominance frequency transfer: clone `a` gains frequency mass `δ` at the expense
of clone `b`, while all other clonotype frequencies remain unchanged. -/
noncomputable def clonalTransfer {M : ℕ} (p : Fin M → ℝ) (a b : Fin M) (δ : ℝ) : Fin M → ℝ :=
  fun i => if i = a then p a + δ else if i = b then p b - δ else p i

/-- One-parameter dominant-clone repertoire family on `M` clonotypes: one dominant clone (`i = 0`)
occupies frequency `q`, and the remaining `M - 1` background clones share `1 - q` equally
(modeling oligoclonal dominance such as ALL-2 at 46.0% or NHL-2 at 16.8%, Results). -/
noncomputable def dominantCloneRepertoire (M : ℕ) (q : ℝ) : Fin M → ℝ :=
  fun i => if i.val = 0 then q else (1 - q) / ((M : ℝ) - 1)

/-- Average blood volume per kilogram for women (`65 ml/kg`, Methods, *CAR-T cell isolation,
enumeration, and immunophenotyping*). -/
def avgBloodVolWomen : ℝ := 65

/-- Average blood volume per kilogram for men (`75 ml/kg`, Methods, *CAR-T cell isolation,
enumeration, and immunophenotyping*). -/
def avgBloodVolMen : ℝ := 75

/-- Day 0 absolute blood concentration of CD8+ CAR-T cells immediately after infusion:
`InfusedDose / (Weight * AvgBloodVol)` (Methods, *CAR-T cell isolation, enumeration, and
immunophenotyping*). -/
noncomputable def day0BloodCount (dose weight avgBloodVol : ℝ) : ℝ :=
  dose / (weight * avgBloodVol)

/-- Exponential clonal expansion/contraction trajectory `N(t) = N₀ exp(r t)` for an individual
CD8+ CAR-T clonotype with Day 0 absolute blood count `N₀` and net kinetic rate `r`
(Results Fig. 3c). -/
noncomputable def cloneCount (N0 r t : ℝ) : ℝ :=
  N0 * Real.exp (r * t)

/-- Two-clone differential exponential expansion ratio `N₁(t) / N₂(t)`. -/
noncomputable def cloneRatio (N1_0 N2_0 r1 r2 t : ℝ) : ℝ :=
  cloneCount N1_0 r1 t / cloneCount N2_0 r2 t

/-- Relative frequency `N₁(t) / (N₁(t) + N₂(t))` of clone 1 in a two-clone CD8+ CAR-T pool
(Methods, *TCRB sequencing*). -/
noncomputable def twoCloneFreq (N1_0 N2_0 r1 r2 t : ℝ) : ℝ :=
  cloneCount N1_0 r1 t / (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t)

/-- Overtaking (rank-reversal) time `t* = log(N₂₀ / N₁₀) / (r₁ - r₂)` at which an initially
lower-ranking IP clone (`N₁₀ < N₂₀`) with faster expansion (`r₁ > r₂`) equals clone 2 in blood
(Results Figs. 3a–b). -/
noncomputable def crossoverTime (N1_0 N2_0 r1 r2 : ℝ) : ℝ :=
  Real.log (N2_0 / N1_0) / (r1 - r2)

/-- Target 1: Shannon entropy bounds `[0, log M]`, unique maximum at the uniform polyclonal
repertoire `p i = 1 / M`, and exact zero characterization at monoclonal repertoires. -/
def TargetShannonEntropyBounds : Prop :=
  (∀ (M : ℕ) (p : Fin M → ℝ), 1 ≤ M → IsRepertoire p →
    0 ≤ shannonEntropy p ∧ shannonEntropy p ≤ Real.log (M : ℝ)) ∧
  (∀ (M : ℕ), 1 ≤ M →
    IsRepertoire (uniformRepertoire M) ∧
    shannonEntropy (uniformRepertoire M) = Real.log (M : ℝ)) ∧
  (∀ (M : ℕ) (p : Fin M → ℝ), 1 ≤ M → IsRepertoire p →
    (shannonEntropy p = Real.log (M : ℝ) ↔ p = uniformRepertoire M)) ∧
  (∀ (M : ℕ) (p : Fin M → ℝ), 1 ≤ M → IsRepertoire p →
    (shannonEntropy p = 0 ↔ ∃ k : Fin M, p = monoclonalRepertoire k))

/-- Target 2: Normalized clonality `C(p) = 1 - H(p) / log M` lies in `[0, 1]` with exact uniform
and monoclonal boundary characterizations, strictly increases under any pairwise clonal-dominance
transfer, and strictly increases with exact positive derivative along the dominant-clone family. -/
def TargetNormalizedClonality : Prop :=
  (∀ (M : ℕ) (p : Fin M → ℝ), 2 ≤ M → IsRepertoire p →
    0 ≤ normalizedClonality p ∧ normalizedClonality p ≤ 1 ∧
    (normalizedClonality p = 0 ↔ p = uniformRepertoire M) ∧
    (normalizedClonality p = 1 ↔ ∃ k : Fin M, p = monoclonalRepertoire k)) ∧
  (∀ (M : ℕ) (p : Fin M → ℝ) (a b : Fin M) (δ : ℝ),
    2 ≤ M → IsRepertoire p → a ≠ b → p b ≤ p a → 0 < δ → δ ≤ p b →
    IsRepertoire (clonalTransfer p a b δ) ∧
    shannonEntropy (clonalTransfer p a b δ) < shannonEntropy p ∧
    normalizedClonality p < normalizedClonality (clonalTransfer p a b δ)) ∧
  (∀ (M : ℕ) (q1 q2 : ℝ), 2 ≤ M →
    (1 : ℝ) / (M : ℝ) ≤ q1 → q1 < q2 → q2 ≤ 1 →
    IsRepertoire (dominantCloneRepertoire M q1) ∧
    IsRepertoire (dominantCloneRepertoire M q2) ∧
    normalizedClonality (dominantCloneRepertoire M q1) <
      normalizedClonality (dominantCloneRepertoire M q2)) ∧
  (∀ (M : ℕ) (q : ℝ), 2 ≤ M → (1 : ℝ) / (M : ℝ) < q → q < 1 →
    HasDerivAt (fun u => normalizedClonality (dominantCloneRepertoire M u))
      (Real.log (((M : ℝ) - 1) * q / (1 - q)) / Real.log (M : ℝ)) q ∧
    0 < Real.log (((M : ℝ) - 1) * q / (1 - q)) / Real.log (M : ℝ))

/-- Target 3: Two-clone differential exponential expansion ratio `N₁(t) / N₂(t)` satisfies the
exact exponential law, log-linearity, and ODE `R'(t) = (r₁ - r₂) R(t)`; exhibits strict
monotonicity and unique positive rank-reversal time `t*` when `N₁₀ < N₂₀` and `r₁ > r₂`; and its
associated two-clone relative frequency obeys the logistic selection ODE and exact invariance
under common growth-rate shifts `rᵢ ↦ rᵢ + c`. -/
def TargetTwoCloneExpansionRatio : Prop :=
  (∀ (N1_0 N2_0 r1 r2 t : ℝ), 0 < N1_0 → 0 < N2_0 →
    cloneRatio N1_0 N2_0 r1 r2 t = (N1_0 / N2_0) * Real.exp ((r1 - r2) * t) ∧
    Real.log (cloneRatio N1_0 N2_0 r1 r2 t) = Real.log (N1_0 / N2_0) + (r1 - r2) * t ∧
    HasDerivAt (fun s => cloneRatio N1_0 N2_0 r1 r2 s)
      ((r1 - r2) * cloneRatio N1_0 N2_0 r1 r2 t) t) ∧
  (∀ (N1_0 N2_0 r1 r2 : ℝ), 0 < N1_0 → N1_0 < N2_0 → r2 < r1 →
    0 < crossoverTime N1_0 N2_0 r1 r2 ∧
    cloneRatio N1_0 N2_0 r1 r2 (crossoverTime N1_0 N2_0 r1 r2) = 1 ∧
    (∀ t1 t2 : ℝ, t1 < t2 → cloneRatio N1_0 N2_0 r1 r2 t1 < cloneRatio N1_0 N2_0 r1 r2 t2) ∧
    (∀ t : ℝ, t < crossoverTime N1_0 N2_0 r1 r2 → cloneCount N1_0 r1 t < cloneCount N2_0 r2 t) ∧
    (∀ t : ℝ, crossoverTime N1_0 N2_0 r1 r2 < t → cloneCount N2_0 r2 t < cloneCount N1_0 r1 t)) ∧
  (∀ (N1_0 N2_0 r1 r2 c t : ℝ), 0 < N1_0 → 0 < N2_0 →
    0 < twoCloneFreq N1_0 N2_0 r1 r2 t ∧
    twoCloneFreq N1_0 N2_0 r1 r2 t < 1 ∧
    HasDerivAt (fun s => twoCloneFreq N1_0 N2_0 r1 r2 s)
      ((r1 - r2) * twoCloneFreq N1_0 N2_0 r1 r2 t * (1 - twoCloneFreq N1_0 N2_0 r1 r2 t)) t ∧
    cloneRatio N1_0 N2_0 (r1 + c) (r2 + c) t = cloneRatio N1_0 N2_0 r1 r2 t ∧
    twoCloneFreq N1_0 N2_0 (r1 + c) (r2 + c) t = twoCloneFreq N1_0 N2_0 r1 r2 t)

/-- Non-vacuity witness grounded in Sheih et al. (2020): Day 0 blood volume formula for a 70 kg
man (`75 ml/kg`) and 60 kg woman (`65 ml/kg`), uniform vs ALL-2 early dominant (46.0%) top-10
TCRB repertoires, and a low-rank IP clone (`N₁₀ = 1`, `N₂₀ = 10`, `r₁ = 0.3/d`, `r₂ = 0.1/d`)
whose overtaking time `t* = 5 log 10` is strictly positive. -/
theorem nonvacuous :
    day0BloodCount 52500000 70 avgBloodVolMen = 10000 ∧
    day0BloodCount 39000000 60 avgBloodVolWomen = 10000 ∧
    IsRepertoire (uniformRepertoire 10) ∧
    IsRepertoire (dominantCloneRepertoire 10 (46 / 100)) ∧
    normalizedClonality (uniformRepertoire 10) = 0 ∧
    cloneRatio 1 10 (3 / 10) (1 / 10) 0 = 1 / 10 ∧
    0 < crossoverTime 1 10 (3 / 10) (1 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold day0BloodCount avgBloodVolMen; norm_num
  · unfold day0BloodCount avgBloodVolWomen; norm_num
  · constructor
    · intro _; unfold uniformRepertoire; norm_num
    · unfold uniformRepertoire; norm_num
  · constructor
    · intro i
      unfold dominantCloneRepertoire
      split_ifs <;> norm_num
    · unfold dominantCloneRepertoire
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
  · unfold normalizedClonality shannonEntropy uniformRepertoire
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      Real.log_inv]
    have hlog10 : Real.log (10 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog10]
    ring
  · unfold cloneRatio cloneCount
    norm_num
  · unfold crossoverTime
    have hlog : 0 < Real.log ((10 : ℝ) / 1) := Real.log_pos (by norm_num)
    exact div_pos hlog (by norm_num)

end BioProblems.Statements.CARTClonalKinetics
