import Mathlib

/-!
# Extrachromosomal DNA (ecDNA) Evolutionary Dynamics in Human Cancers

Source: Lange JT, Rose JC, Chen CY, Pichugin Y, Xie L, Tang J, Hung KL, Yost KE, Shi Q,
Erb ML, Rajkumar U, Wu S, Taschner-Mandl S, Bernkopf M, Swanton C, Bafna V, Chang HY,
Werner B, Mischel PS (2022), *The evolutionary dynamics of extrachromosomal DNA in human cancers*,
Nature Genetics 54:1527–1533 (`PMC9534767`, Methods Eqs. 1–15, DOI `10.1038/s41588-022-01177-x`).

Non-chromosomal oncogene amplifications on circular extrachromosomal DNA (ecDNA) lack centromeres
and therefore replicate (`i → 2i`) and segregate binomially `Bin(2i, 1/2)` between daughter cells
at mitosis. We formalize and prove three core mathematical results from Methods (Eqs. 1–15):
1. **Binomial Random Segregation Copy Conservation & Heterogeneity Variance** (Eqs. 1, 8):
   For any parent ecDNA copy number `i ∈ ℕ`, the segregation kernel `P(k | i) = C(2i, k) (1/2)^(2i)`
   satisfies exact normalization `∑_{k=0}^{2i} P(k | i) = 1`, exact mean copy conservation
   `E[k] = i` (total copy number doubles to `2i` across both daughters), exact second moment
   `E[k²] = i² + i / 2`, hence exact mitosis segregation variance `Var(k) = i / 2` (driving rapid
   intratumoral copy-number heterogeneity), and exact complete-loss probability `(1/2)^(2i)`.
2. **Neutral `1/t` Dilution vs Positive-Selection Tumour Domination** (Eqs. 2–7):
   - In the neutral regime (`s = 1`, Eq. 4), `f_+(t) = 2 / (2 + t)` satisfies the exact dilution
     ODE `df_+/dt = -f_+² / 2`, `f_+(0) = 1`, `0 < f_+(t) ≤ 1`, and strict `O(1/t)` decay.
   - Under positive selection (`s > 1`, Eqs. 5–6) with segregation loss rate `υ ∈ (0, 1)`, the
     fraction ODE `df_+/dt = f_+ ((s(1 - υ) - 1) - (s - 1) f_+)` admits a unique positive interior
     equilibrium `f_+^* = (s(1 - υ) - 1) / (s - 1) ∈ (0, 1)` iff `s (1 - υ) > 1`, strictly
     increasing with selection fitness `s` and locally stable (`df'/df(f_+^*) = -(s(1 - υ) - 1) < 0`).
3. **Neutral Variance Explosion & Positive-Selection Mean Amplification** (Eqs. 10–15):
   Under neutral segregation, `M_1(t) = M_1(0)` is conserved while `M_2(t) = M_2(0) + t M_1(0)`
   grows linearly, causing copy-number variance `Var(t) = Var(0) + t M_1(0)` to diverge linearly
   in generation time `t`. Under positive selection `s > 1`, `M_1(t) = M_1(0) exp((s - 1) Φ(t))`
   satisfies the exact Eq. (13)–(14) moment ODE `dM_1/dt = (s - 1) ρ_0(t) M_1(t)` and grows
   strictly whenever ecDNA-free cells `ρ_0(t) > 0` remain.
-/

namespace BioProblems.Statements.EcDNAEvolutionaryDynamics

/-- Binomial random segregation probability `P(k | i) = C(2i, k) * (1/2)^(2i)` (Eqs. 1, 8). -/
noncomputable def binomSegProb (i k : ℕ) : ℝ :=
  (Nat.choose (2 * i) k : ℝ) * ((1 : ℝ) / 2) ^ (2 * i)

/-- Neutral ecDNA-positive cell fraction `f_+(t) = 2 / (2 + t)` (Eq. 4). -/
noncomputable def neutralFraction (t : ℝ) : ℝ :=
  2 / (2 + t)

/-- Positive-selection ecDNA fraction vector field `df_+/dt = f_+ ((s(1 - υ) - 1) - (s - 1) f_+)`
derived from Eqs. (5)–(6) for total population `N = N_+ + N_-`. -/
def selectionFracRHS (s u f : ℝ) : ℝ :=
  f * ((s * (1 - u) - 1) - (s - 1) * f)

/-- Interior selection equilibrium `f_+^* = (s(1 - υ) - 1) / (s - 1)`. -/
noncomputable def selectionEquilib (s u : ℝ) : ℝ :=
  (s * (1 - u) - 1) / (s - 1)

/-- Exact neutral second-moment evolution `M_2(t) = M_2(0) + t * M_1(0)` (Eq. 15). -/
def neutralM2 (m10 m20 t : ℝ) : ℝ :=
  m20 + t * m10

/-- Target 1: Exact binomial segregation normalization, mean copy conservation `E[k] = i`,
second moment `E[k²] = i² + i / 2`, variance `Var(k) = i / 2`, and zero-copy extinction
probability `P(0 | i) = (1/2)^(2i)` for all `i ∈ ℕ` (Eqs. 1, 8). -/
def TargetBinomialSegregationMoments : Prop :=
  ∀ i : ℕ,
    (∑ k ∈ Finset.range (2 * i + 1), binomSegProb i k) = 1 ∧
    (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * binomSegProb i k) = (i : ℝ) ∧
    (∑ k ∈ Finset.range (2 * i + 1), ((k : ℝ) ^ 2) * binomSegProb i k) =
      (i : ℝ) ^ 2 + (i : ℝ) / 2 ∧
    (∑ k ∈ Finset.range (2 * i + 1), ((k : ℝ) - (i : ℝ)) ^ 2 * binomSegProb i k) =
      (i : ℝ) / 2 ∧
    binomSegProb i 0 = ((1 : ℝ) / 2) ^ (2 * i)

/-- Target 2: Neutral `2 / (2 + t)` dilution ODE and strict decay (Eq. 4), plus positive-selection
interior equilibrium existence, `[0, 1]` bounds, fitness monotonicity, and local stability
(Eqs. 5–6). -/
def TargetNeutralVsSelectionDynamics : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    neutralFraction 0 = 1 ∧
    0 < neutralFraction t ∧ neutralFraction t ≤ 1 ∧
    HasDerivAt neutralFraction (-(neutralFraction t) ^ 2 / 2) t) ∧
  (∀ (t1 t2 : ℝ), 0 ≤ t1 → t1 < t2 → neutralFraction t2 < neutralFraction t1) ∧
  (∀ (s u : ℝ), 1 < s → 0 < u → u < 1 → 1 < s * (1 - u) →
    0 < selectionEquilib s u ∧ selectionEquilib s u < 1 ∧
    selectionFracRHS s u (selectionEquilib s u) = 0 ∧
    HasDerivAt (fun f => selectionFracRHS s u f) (-(s * (1 - u) - 1)) (selectionEquilib s u) ∧
    -(s * (1 - u) - 1) < 0) ∧
  (∀ (s1 s2 u : ℝ), 1 < s1 → s1 < s2 → 0 < u →
    selectionEquilib s1 u < selectionEquilib s2 u)

/-- Target 3: Neutral linear second-moment / variance divergence (Eq. 15) and positive-selection
first-moment exponential amplification ODE `dM_1/dt = (s - 1) ρ_0(t) M_1(t)` (Eqs. 13–14). -/
def TargetMomentScalingLaws : Prop :=
  (∀ (m10 m20 t : ℝ), 0 < m10 →
    HasDerivAt (fun τ => neutralM2 m10 m20 τ) m10 t ∧
    neutralM2 m10 m20 t - m10 ^ 2 = (m20 - m10 ^ 2) + t * m10) ∧
  (∀ (s m10 : ℝ) (Φ ρ0 : ℝ → ℝ) (t : ℝ),
    1 < s → 0 < m10 → HasDerivAt Φ (ρ0 t) t →
    HasDerivAt (fun τ => m10 * Real.exp ((s - 1) * Φ τ))
      ((s - 1) * ρ0 t * (m10 * Real.exp ((s - 1) * Φ t))) t ∧
    (0 < ρ0 t → 0 < (s - 1) * ρ0 t * (m10 * Real.exp ((s - 1) * Φ t))))

/-- Non-vacuity witness: parent cell with `i = 1` ecDNA copy (`P(0)=1/4, P(1)=1/2, P(2)=1/4`),
neutral fraction at `t = 2` (`f_+(2) = 1/2`), and selection fitness `s = 2`, loss `υ = 1/4`
(`f_+^* = 1/2`). -/
theorem nonvacuous :
    binomSegProb 1 0 = 1 / 4 ∧
    neutralFraction 2 = 1 / 2 ∧
    selectionEquilib 2 (1 / 4) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold binomSegProb; norm_num
  · unfold neutralFraction; norm_num
  · unfold selectionEquilib; norm_num

end BioProblems.Statements.EcDNAEvolutionaryDynamics
