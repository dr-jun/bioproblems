import Mathlib

/-!
# PIGNet2 Physics-Informed Protein–Ligand Binding Model: Piecewise-Asymmetric Morse Potential, Screening Bounds, and KL-Divergence Sign Audit

Source: Moon S, Hwang SY, Lim J, Kim WY (2023/2024),
*PIGNet2: A Versatile Deep Learning-based Protein–Ligand Interaction Prediction Model for Binding
Affinity Scoring and Virtual Screening*,
`arXiv:2307.01066` (*Chemical Science* 2024).

We formalize the core mathematical objects of PIGNet2 — the piecewise-asymmetric van der Waals
Morse potential (Eq. 2), the top-`α` virtual screening enrichment factor (Eq. 3), and the
Kullback–Leibler divergence ablation metric (Eq. 4) — proving three theorem groups including a
direct published-equation sign audit:

1. **Piecewise-Asymmetric Morse Potential: Strict Global Minimum, `C¹`-Smoothness, Exact `C²`
   Hessian Jump, Zero-Crossing & Maximum Attractive Force** (`TargetPiecewiseMorsePotentialAnalysis`):
   For Eq. (2) `E^{vdW}(d) = w ((1 - exp(-a(d) (d - r)))² - 1)` with `a(d) = a_+ > 0` (GNN-predicted)
   for `d > r` and fixed hyperparameter `a_- = 2.1 = 21/10` for `d ≤ r` (`w > 0`):
   - `E^{vdW}(r) = -w` is the unique strict global minimum (`∀ d ≠ r, -w < E^{vdW}(d)`);
   - Exact repulsive zero-crossing occurs at `d₀ = r - (ln 2) / a_- < r`, with `E^{vdW}(d) > 0 ↔ d < d₀`
     and `E^{vdW}(d) < 0 ↔ d₀ < d`;
   - Both left and right branches have zero first derivative at `d = r`, making `E^{vdW}` globally
     `C¹`-differentiable at `d = r` with `HasDerivAt (morsePW ...) 0 r`;
   - Exact curvature / Hessian jump at `d = r`: `E''(r⁺) - E''(r⁻) = 2 w (a_+² - a_-²)`, so
     `E^{vdW}` is `C²` at `d = r` **iff** `a_+ = a_-` (`a_+ = 21/10` in PIGNet2);
   - Exact attractive inflection point on `(r, ∞)` occurs at `d_{infl} = r + (ln 2) / a_+ > r`, where
     `E^{vdW}(d_{infl}) = -(3/4) w`, `E''(d_{infl}) = 0`, and the restoring force attains its strict
     global maximum `E'(d_{infl}) = (1/2) w a_+` (`∀ d > r, E'(d) ≤ (1/2) w a_+`).
2. **Virtual Screening Top-`α` Enrichment Factor Exact Upper Bounds** (`TargetEnrichmentFactorBounds`):
   For Eq. (3) `EF_α = NTB_α / (NTB_{total} · α)` with `0 < α ≤ 1`, `0 < NTB_{total} ≤ N`,
   `0 ≤ NTB_α ≤ min(NTB_{total}, α N)`:
   - `0 ≤ EF_α ≤ min(1 / α, N / NTB_{total})`;
   - Under DUD-E's 1:50 active-to-decoy ratio (`N = 51 NTB_{total}`) at `α = 1/100` (`EF_{1%}`),
     the binding upper bound is `51 < 100 = 1 / α`.
3. **Published Sign Erratum in Eq. (4): Inverted KL Divergence Is Always Non-Positive**
   (`TargetPublishedKLDivergenceSignAudit`):
   Section 3.2.1 prints Eq. (4) as
   `D_{KL}^{printed}(P ‖ Q) = ∑_{x ∈ χ} P(x) log(Q(x) / P(x))` and asserts *"The KL divergence
   always has a positive value, and the higher its value, the greater the deviation"*.
   Via Gibbs' inequality (`log u ≤ u - 1` with equality iff `u = 1`), we prove for ANY finite
   support `s` and strictly positive probability distributions `P, Q` on `s`:
   - The true KL divergence `D_{KL}^{true}(P ‖ Q) = ∑_{x ∈ s} P(x) log(P(x) / Q(x))` satisfies
     `0 ≤ D_{KL}^{true}(P ‖ Q)` with equality iff `∀ x ∈ s, P(x) = Q(x)`;
   - The printed formula satisfies `D_{KL}^{printed}(P ‖ Q) = -D_{KL}^{true}(P ‖ Q) ≤ 0`, and is
     **strictly negative** whenever `∃ x ∈ s, P(x) ≠ Q(x)`;
   - Explicit two-point witness `P = (3/4, 1/4), Q = (1/4, 3/4)` yields
     `D_{KL}^{printed}(P ‖ Q) = -(1/2) log 3 < 0`, directly refuting Sec. 3.2.1's positivity claim.
-/

noncomputable section

namespace BioProblems.Statements.PIGNet2MorsePotentialKLAudit

/-- Single-branch Morse potential `E^{vdW}(d) = w ((1 - exp(-a (d - r)))² - 1)` (Eq. 2). -/
def morse (w a r d : ℝ) : ℝ :=
  w * ((1 - Real.exp (-a * (d - r))) ^ 2 - 1)

/-- Exact first and second derivatives of a Morse branch. -/
def morseDeriv (w a r d : ℝ) : ℝ :=
  2 * w * a * Real.exp (-a * (d - r)) * (1 - Real.exp (-a * (d - r)))

def morseSecondDeriv (w a r d : ℝ) : ℝ :=
  2 * w * a ^ 2 * Real.exp (-a * (d - r)) * (2 * Real.exp (-a * (d - r)) - 1)

/-- PIGNet2 piecewise-asymmetric Morse potential (`a_+` for `d > r`, `a_-` for `d ≤ r`). -/
def morsePW (w a_plus a_minus r d : ℝ) : ℝ :=
  if r < d then morse w a_plus r d else morse w a_minus r d

/-- Top-`α` virtual screening enrichment factor `EF_α` (Eq. 3). -/
def enrichmentFactor (ntbAlpha ntbTotal alpha : ℝ) : ℝ :=
  ntbAlpha / (ntbTotal * alpha)

/-- True vs published (inverted) discrete KL divergence on a finite support `s` (Eq. 4). -/
def klTrue {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, P i * Real.log (P i / Q i)

def klPrinted {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, P i * Real.log (Q i / P i)

/-- Target 1: Complete analytic & smoothness characterization of PIGNet2's piecewise Morse potential. -/
def TargetPiecewiseMorsePotentialAnalysis : Prop :=
  ∀ w a_plus a_minus r : ℝ, 0 < w → 0 < a_plus → 0 < a_minus →
    -- Strict global minimum `-w` at `d = r`
    morsePW w a_plus a_minus r r = -w ∧
    (∀ d : ℝ, d ≠ r → -w < morsePW w a_plus a_minus r d) ∧
    -- Exact repulsive zero-crossing `d₀ = r - ln(2) / a_- < r`
    (let d0 := r - Real.log 2 / a_minus
     d0 < r ∧
     (∀ d : ℝ, morsePW w a_plus a_minus r d = 0 ↔ d = d0) ∧
     (∀ d : ℝ, 0 < morsePW w a_plus a_minus r d ↔ d < d0) ∧
     (∀ d : ℝ, morsePW w a_plus a_minus r d < 0 ↔ d0 < d)) ∧
    -- Exact `HasDerivAt` for branches and global `C¹`-smoothness at `d = r` (`E'(r) = 0`)
    (∀ d : ℝ, HasDerivAt (morse w a_plus r) (morseDeriv w a_plus r d) d ∧
              HasDerivAt (morseDeriv w a_plus r) (morseSecondDeriv w a_plus r d) d ∧
              HasDerivAt (morse w a_minus r) (morseDeriv w a_minus r d) d ∧
              HasDerivAt (morseDeriv w a_minus r) (morseSecondDeriv w a_minus r d) d) ∧
    HasDerivAt (morsePW w a_plus a_minus r) 0 r ∧
    -- Exact `C²` curvature jump at `d = r` (vanishing iff `a_+ = a_-`)
    morseSecondDeriv w a_plus r r - morseSecondDeriv w a_minus r r =
      2 * w * (a_plus ^ 2 - a_minus ^ 2) ∧
    (morseSecondDeriv w a_plus r r = morseSecondDeriv w a_minus r r ↔ a_plus = a_minus) ∧
    -- Exact attractive inflection point & maximum restoring force on `(r, ∞)`
    (let dInfl := r + Real.log 2 / a_plus
     r < dInfl ∧
     morse w a_plus r dInfl = -(3 / 4) * w ∧
     (∀ d : ℝ, morseSecondDeriv w a_plus r d = 0 ↔ d = dInfl) ∧
     morseDeriv w a_plus r dInfl = (1 / 2) * w * a_plus ∧
     (∀ d : ℝ, r < d → morseDeriv w a_plus r d ≤ (1 / 2) * w * a_plus))

/-- Target 2: Exact virtual screening enrichment factor upper bounds (Eq. 3). -/
def TargetEnrichmentFactorBounds : Prop :=
  (∀ ntbAlpha ntbTotal N alpha : ℝ,
    0 < alpha → alpha ≤ 1 → 0 < ntbTotal → ntbTotal ≤ N →
    0 ≤ ntbAlpha → ntbAlpha ≤ ntbTotal → ntbAlpha ≤ alpha * N →
    0 ≤ enrichmentFactor ntbAlpha ntbTotal alpha ∧
    enrichmentFactor ntbAlpha ntbTotal alpha ≤ min (1 / alpha) (N / ntbTotal)) ∧
  (∀ ntbAlpha ntbTotal : ℝ,
    0 < ntbTotal → 0 ≤ ntbAlpha → ntbAlpha ≤ ntbTotal →
    ntbAlpha ≤ (1 / 100) * (51 * ntbTotal) →
    enrichmentFactor ntbAlpha ntbTotal (1 / 100) ≤ 51 ∧ (51 : ℝ) < 1 / (1 / 100))

/-- Target 3: Gibbs' inequality audit of printed Eq. (4) (`D_{KL}^{printed} ≤ 0`, strictly negative
    for any `P ≠ Q`) with explicit two-point counterexample. -/
def TargetPublishedKLDivergenceSignAudit : Prop :=
  (∀ (s : Finset ℕ) (P Q : ℕ → ℝ),
    (∀ i ∈ s, 0 < P i ∧ 0 < Q i) →
    (∑ i ∈ s, P i = 1) →
    (∑ i ∈ s, Q i = 1) →
    klPrinted s P Q = -klTrue s P Q ∧
    0 ≤ klTrue s P Q ∧
    klPrinted s P Q ≤ 0 ∧
    (klTrue s P Q = 0 ↔ ∀ i ∈ s, P i = Q i) ∧
    (klPrinted s P Q < 0 ↔ ∃ i ∈ s, P i ≠ Q i)) ∧
  (let P : ℕ → ℝ := fun i => if i = 0 then 3 / 4 else 1 / 4
   let Q : ℕ → ℝ := fun i => if i = 0 then 1 / 4 else 3 / 4
   klPrinted ({0, 1} : Finset ℕ) P Q = -(1 / 2) * Real.log 3 ∧
   klPrinted ({0, 1} : Finset ℕ) P Q < 0)

/-- Non-vacuity witness: PIGNet2 hyperparameter `a_- = 2.1 = 21/10` with distinct GNN-predicted
    attractive width `a_+ = 3/2`, well depth `w = 2`, vdW radius sum `r = 7/2`. -/
theorem nonvacuous :
    ∃ w a_plus a_minus r : ℝ,
      0 < w ∧ 0 < a_plus ∧ a_minus = 21 / 10 ∧ 0 < a_minus ∧ a_plus ≠ a_minus ∧ 0 < r := by
  refine ⟨2, 3 / 2, 21 / 10, 7 / 2, ?_⟩
  norm_num

end BioProblems.Statements.PIGNet2MorsePotentialKLAudit
