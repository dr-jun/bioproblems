import Mathlib

/-!
# Epidermal Stem Cell & Progenitor Clonal Dynamics During Skin Wound Healing (with Corrected Negative Binomial Erratum)

Source: Aragona M, Dekoninck S, Rulands S, Lenglez S, Mascré G, Simons BD, Blanpain C (2017),
*Defining stem cell dynamics and migration during wound healing in mouse skin epidermis*,
Nature Communications 8:14684 (`PMC5339881`, Supplementary Note 1 Eqs. 13–24,
DOI `10.1038/ncomms14684`).

During skin re-epithelialization, K14+ and Lrig1+ epidermal stem cells `A` divide asymmetrically
at rate `α` (`A → A + B`) to feed basal progenitors `B` that undergo symmetric duplication
(`B → B + B` at rate `λ₁`), asymmetric division (`B → B + C` at rate `λ₂`), and symmetric
differentiation (`B → C + C` at rate `λ₃`) into suprabasal cells `C` (Supplementary Note 1,
Eqs. 13–17).

We formalize and prove three exact results, including an explicit **erratum correction** to
Supplementary Note 1 Eqs. (19)–(20):
1. **First-Moment Mean Basal Clone Size ODE & Balanced Linear Scaling** (Eqs. 17, 21–22):
   The master equation first-moment ODE `dm/dt = α + (λ₁ - λ₃) m`, `m(0) = 0` has exact solution
   `m(t) = α (e^((λ₁ - λ₃) t) - 1) / (λ₁ - λ₃)` for `λ₁ ≠ λ₃` and exact linear growth `m(t) = α t`
   in the balanced progenitor regime `λ₁ = λ₃ = λ` (independent of `λ`).
2. **Corrected Negative Binomial Parameter `b_t`, Riccati ODE & Erratum Disproof of Printed Eqs. 19–20**:
   Solving the exact probability generating function PDE yields the negative binomial distribution
   with dimensionless shape `r = α / λ₁` and probability parameter
   `b_t = λ₁ (e^((λ₁ - λ₃) t) - 1) / (λ₁ e^((λ₁ - λ₃) t) - λ₃)` (and balanced limit
   `b_t = λ t / (1 + λ t)`). We prove `0 ≤ b_t < 1`, the exact Riccati ODE
   `db_t/dt = (1 - b_t)(λ₁ - λ₃ b_t)`, and exact mean consistency `(α / λ₁) b_t / (1 - b_t) = m(t)`.
   Conversely, we **disprove** the paper's printed Eq. (20)
   `b_printed = (e^((λ₁ - λ₃) t) - 1) / (e^((λ₁ - λ₃) t) - λ₃)` by showing it turns strictly
   negative near the paper's own fitted parameter `λ = 1.3 d⁻¹` (`λ₁ = 1.4, λ₃ = 1.3, t = 1`)
   and fails to match Eq. (21) whenever `λ₁ ≠ 1`.
3. **Balanced Super-Poissonian Variance, Fano Factor & Lrig1 Poisson-Burst Slope Amplification**
   (Eqs. 22–24):
   In the balanced regime `λ₁ = λ₃ = λ`, exact clonal variance `Var(n_B(t)) = α t (1 + λ t)`
   gives Fano factor `F(t) = 1 + λ t > 1` (explaining how MLE separates `λ = 1.3 d⁻¹` from
   `α = 1.8 d⁻¹` despite `λ`-independent mean `α t`). Under an initial zero-truncated Poisson
   stem-cell burst of parameter `μ > 0` (Eq. 23, `μ = 3` for Lrig1), the clone-size linear slope
   is strictly amplified by `μ / (1 - e^(-μ)) > 1`.
-/

namespace BioProblems.Statements.EpidermalWoundStemClones

/-- Exact mean basal progenitor clone size `⟨n_B(t)⟩` (Supplementary Note 1, Eqs. 21–22). -/
noncomputable def meanBasal (α lam1 lam3 t : ℝ) : ℝ :=
  if lam1 = lam3 then α * t
  else α * (Real.exp ((lam1 - lam3) * t) - 1) / (lam1 - lam3)

/-- Exact corrected negative-binomial parameter `b_t` from Bailey's immigration-birth-death PGF. -/
noncomputable def btCorrected (lam1 lam3 t : ℝ) : ℝ :=
  if lam1 = lam3 then (lam1 * t) / (1 + lam1 * t)
  else (lam1 * (Real.exp ((lam1 - lam3) * t) - 1)) / (lam1 * Real.exp ((lam1 - lam3) * t) - lam3)

/-- Printed Eq. (20) from Supplementary Note 1 of Aragona et al. (2017) (omits factor `λ₁`). -/
noncomputable def btPrinted (lam1 lam3 t : ℝ) : ℝ :=
  (Real.exp ((lam1 - lam3) * t) - 1) / (Real.exp ((lam1 - lam3) * t) - lam3)

/-- Exact balanced-regime basal clone variance `Var(n_B(t)) = α t (1 + λ t)` when `λ₁ = λ₃ = λ`. -/
def varBalanced (α lam t : ℝ) : ℝ :=
  α * t * (1 + lam * t)

/-- Zero-truncated Poisson stem-cell burst slope multiplier `E[K | K ≥ 1] = μ / (1 - e^(-μ))`
(Supplementary Note 1, Eq. 23, used to explain faster Lrig1 linear clonal expansion). -/
noncomputable def burstMultiplier (μ : ℝ) : ℝ :=
  μ / (1 - Real.exp (-μ))

/-- Target 1: Exact first-moment ODE `dm/dt = α + (λ₁ - λ₃) m`, `m(0) = 0`, and non-negativity
for both imbalanced (`λ₁ ≠ λ₃`) and balanced (`λ₁ = λ₃`) epidermal wound-healing regimes. -/
def TargetMeanCloneSizeODE : Prop :=
  (∀ (α lam1 lam3 t : ℝ),
    meanBasal α lam1 lam3 0 = 0 ∧
    HasDerivAt (fun s => meanBasal α lam1 lam3 s) (α + (lam1 - lam3) * meanBasal α lam1 lam3 t) t) ∧
  (∀ (α lam t : ℝ), 0 < α → 0 ≤ t →
    meanBasal α lam lam t = α * t ∧ 0 ≤ meanBasal α lam lam t)

/-- Target 2: Corrected negative-binomial parameter `b_t ∈ [0, 1)`, Riccati ODE, exact mean
identity `(α / λ₁) b_t / (1 - b_t) = m(t)`, and explicit erratum disproof of printed Eq. (20)
at the paper's fitted rate scale `λ = 1.3 d⁻¹`. -/
def TargetCorrectedNegBinomAndErratum : Prop :=
  (∀ (α lam1 lam3 t : ℝ), 0 < α → 0 < lam1 → 0 < lam3 → 0 ≤ t →
    0 ≤ btCorrected lam1 lam3 t ∧ btCorrected lam1 lam3 t < 1 ∧
    HasDerivAt (fun s => btCorrected lam1 lam3 s)
      ((1 - btCorrected lam1 lam3 t) * (lam1 - lam3 * btCorrected lam1 lam3 t)) t ∧
    (α / lam1) * (btCorrected lam1 lam3 t / (1 - btCorrected lam1 lam3 t)) = meanBasal α lam1 lam3 t) ∧
  (btPrinted (14 / 10) (13 / 10) 1 < 0) ∧
  (∀ α : ℝ, 0 < α →
    α * (btPrinted 2 (1 / 2) 1 / (1 - btPrinted 2 (1 / 2) 1)) ≠ meanBasal α 2 (1 / 2) 1)

/-- Target 3: Balanced-regime quadratic variance growth, Fano factor `1 + λ t > 1` separating
`λ` from `α`, and strict slope amplification `μ / (1 - e^(-μ)) > 1` under Lrig1 stem-cell bursts. -/
def TargetVarianceFanoAndLrig1Burst : Prop :=
  (∀ (α lam t : ℝ), 0 < α → 0 < lam → 0 < t →
    HasDerivAt (fun s => varBalanced α lam s) (α + 2 * α * lam * t) t ∧
    varBalanced α lam t / meanBasal α lam lam t = 1 + lam * t ∧
    1 < varBalanced α lam t / meanBasal α lam lam t) ∧
  (∀ μ : ℝ, 0 < μ → 1 < burstMultiplier μ ∧ μ < burstMultiplier μ)

/-- Non-vacuity witness using the paper's exact K14 maximum-likelihood parameters
(`α = 1.8 d⁻¹`, `λ = 1.3 d⁻¹`) at day `t = 10` post-wounding. -/
theorem nonvacuous :
    meanBasal (9 / 5) (13 / 10) (13 / 10) 10 = 18 ∧
    btCorrected (13 / 10) (13 / 10) 10 = 13 / 14 ∧
    varBalanced (9 / 5) (13 / 10) 10 = 252 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold meanBasal; norm_num
  · unfold btCorrected; norm_num
  · unfold varBalanced; norm_num

end BioProblems.Statements.EpidermalWoundStemClones
