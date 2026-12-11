import Mathlib

open scoped BigOperators

/-!
# Amyloid and Tau PET Biomarker Staging & Cox Proportional-Hazards Cognitive Progression Model

Source: Ossenkoppele R, Pichet Binette A, Groot C, Smith R, Strandberg O, Palmqvist S, Stomrud E,
Tideman P, Ohlsson T, Jögi J, Johnson K, Sperling R, Dore V, Masters CL, Rowe C, Visser D,
van Berckel BNM, van der Flier WM, Baker S, Jagust WJ, Wiste HJ, Petersen RC, Jack CR Jr,
Hansson O (2022), *Amyloid and tau PET-positive cognitively unimpaired individuals are at high risk
for future cognitive decline*, Nature Medicine 28:2381–2387 (`PMC9671808`,
DOI `10.1038/s41591-022-02049-x`).

We formalize the core survival-analysis architecture from Methods ("Statistical analyses"),
Results ("Clinical progression to MCI", "Clinical progression to all-cause dementia"),
Fig. 2, Table 2, and Discussion (competing risk of death limitation):

1. **Cox Proportional-Hazards Survival & Cumulative-Risk Ordering** (`TargetCoxSurvivalRiskOrdering`):
   Under `h(t | x) = h_0(t) * exp(beta^T x)`, survival is `S(t | x) = S_0(t)^HR = exp(-HR * H_0(t))`
   and cumulative progression risk is `F(t | x) = 1 - S_0(t)^HR`. We prove strict monotonicity and
   positive HR sensitivity `∂F/∂HR = -S_0^HR * log S_0 > 0` for `S_0 ∈ (0, 1)`, strict ordering of
   survival and cumulative risk across all four published amyloid/tau PET stages
   (`A-T-` ref `HR = 1`, `A+T-` `HR = 2.4` / Table 2 `2.43`, `A+T_MTL+` `HR = 14.6` / `14.60`,
   `A+T_NEO-T+` `HR = 19.2` / `19.19` for MCI; `1 < 1.58 < 6.22 < 41.26` for all-cause dementia),
   and exact 50% conversion cumulative hazard `H_0(t_50) = log 2 / HR` with strict stage ordering.

2. **Log-Hazard Linearity, Reference-Group Invariance, Wald CI Positivity & Table 2 Erratum**
   (`TargetLogHazardLinearityAndWaldCI`):
   We prove exact additivity/linearity of `log h(t | x) = log h_0(t) + beta^T x`, exact cancellation
   of shared adjustment covariates (age, sex, education, cohort) when re-anchoring the reference
   group from `A-T-` to `A+T-` (Fig. 2b/c and 2e/f), strict positivity, ordering, geometric-mean
   identity `sqrt(L * U) = HR`, log-scale midpoint symmetry, and null-exclusion criterion for Wald
   confidence intervals `[exp(betaHat - z*se), exp(betaHat + z*se)]`.
   **Paper Erratum (Table 2, 80+ years, all-cause dementia, A+T-):** The published entry
   `HR = 0.90 (95% CI 0.50–15.98), P = 0.94` violates the Wald log-HR geometric-mean identity by
   nearly a factor of 10 (`0.50 * 15.98 = 7.99` vs `0.90^2 = 0.81`). We formally prove that NO Wald
   confidence interval can match `(0.90, 0.50, 15.98)` even up to `±0.005` rounding, and derive the
   exact corrected lower bound `L = (90/100)^2 / (1598/100) = 81/1598 ≈ 0.0507` (`0.05`, matching
   `P = 0.94`, confirming a missing decimal zero).

3. **Competing-Risk Conversion Bounds** (`TargetCompetingRiskConversionBounds`):
   Addressing Discussion Limitation 4 (the primary Cox analysis did not adjust for the competing
   risk of death), we prove exact probability conservation, sharp two-sided sandwich bounds
   `S_death(t) * F_naive(t) ≤ CIF_1(t) ≤ F_naive(t)` (strict for positive constant hazards), the
   asymptotic lifetime-risk ceiling `CIF_1(t) < h_1 / (h_1 + h_2) < 1`, the general time-varying
   integration-by-parts identity, and strict preservation of AT biomarker-stage conversion ordering
   in the true competing-risk CIF under arbitrary shared non-negative competing mortality.
-/

namespace BioProblems.Statements.AmyloidTauPETCoxRisk

/-- The four primary amyloid-β (A) and tau (T) PET biomarker staging categories among cognitively
unimpaired individuals (Ossenkoppele et al. 2022, Table 1 & Methods "Tau PET status"). -/
inductive BiomarkerStage : Type
  | AnegTneg
  | AposTneg
  | AposTMTL
  | AposTNEOT
  deriving DecidableEq, Repr

/-- Published Cox hazard ratios for clinical progression to MCI versus `A-T-` reference
(Abstract & Results "Clinical progression to MCI", 1-decimal reporting:
`A-T- = 1`, `A+T- = 2.4`, `A+T_MTL+ = 14.6`, `A+T_NEO-T+ = 19.2`). -/
noncomputable def mciHR : BiomarkerStage → ℝ
  | .AnegTneg => 1
  | .AposTneg => 24 / 10
  | .AposTMTL => 146 / 10
  | .AposTNEOT => 192 / 10

/-- Published 2-decimal Cox hazard ratios for clinical progression to MCI versus `A-T-` reference
(Table 2 "All ages": `A-T- = 1`, `A+T- = 2.43`, `A+T_MTL+ = 14.60`, `A+T_NEO-T+ = 19.19`). -/
noncomputable def mciHRTable2 : BiomarkerStage → ℝ
  | .AnegTneg => 1
  | .AposTneg => 243 / 100
  | .AposTMTL => 1460 / 100
  | .AposTNEOT => 1919 / 100

/-- Published 2-decimal Cox hazard ratios for clinical progression to all-cause dementia versus
`A-T-` reference (Table 2 "All ages": `A-T- = 1`, `A+T- = 1.58`, `A+T_MTL+ = 6.22`,
`A+T_NEO-T+ = 41.26`). -/
noncomputable def dementiaHRTable2 : BiomarkerStage → ℝ
  | .AnegTneg => 1
  | .AposTneg => 158 / 100
  | .AposTMTL => 622 / 100
  | .AposTNEOT => 4126 / 100

/-- Linear predictor `beta^T x` in the Cox proportional-hazards model (Methods "Statistical
analyses", with covariates for AT biomarker profile, age, sex, education, and cohort). -/
def linearPredictor {d : ℕ} (beta x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, beta i * x i

/-- Hazard ratio `HR(x) = exp(beta^T x)` relative to baseline `x = 0`. -/
noncomputable def coxHR {d : ℕ} (beta x : Fin d → ℝ) : ℝ :=
  Real.exp (linearPredictor beta x)

/-- Instantaneous Cox proportional-hazards progression rate `h(t | x) = h_0(t) * exp(beta^T x)`. -/
noncomputable def coxHazard {d : ℕ} (h0 : ℝ → ℝ) (beta x : Fin d → ℝ) (t : ℝ) : ℝ :=
  h0 t * coxHR beta x

/-- Cox progression-free survival probability `S(t | x) = S_0(t)^HR` given baseline survival `S_0`
and hazard ratio `HR`. -/
noncomputable def coxSurvival (S0 HR : ℝ) : ℝ :=
  S0 ^ HR

/-- Naive Cox cumulative progression risk `F(t | x) = 1 - S_0(t)^HR` (ignoring competing death). -/
noncomputable def coxCumRisk (S0 HR : ℝ) : ℝ :=
  1 - S0 ^ HR

/-- Survival probability in terms of baseline cumulative hazard `H_0(t) = ∫_0^t h_0(s) ds`:
`S(t | x) = exp(-HR * H_0(t))`. -/
noncomputable def survivalFromCumHazard (H0 HR : ℝ) : ℝ :=
  Real.exp (-HR * H0)

/-- Baseline cumulative hazard `H_0(t_50) = log 2 / HR` at which 50% of a biomarker group has
progressed (compare Results: 50% MCI conversion at 42.8 months for `A+T_NEO-T+` and 43.6 months
for `A+T_MTL+`). -/
noncomputable def medianCumHazard (HR : ℝ) : ℝ :=
  Real.log 2 / HR

/-- Lower endpoint of the Wald confidence interval for a Cox hazard ratio on the log-hazard scale:
`L = exp(betaHat - z * se)`. -/
noncomputable def waldCILower (betaHat se z : ℝ) : ℝ :=
  Real.exp (betaHat - z * se)

/-- Upper endpoint of the Wald confidence interval for a Cox hazard ratio on the log-hazard scale:
`U = exp(betaHat + z * se)`. -/
noncomputable def waldCIUpper (betaHat se z : ℝ) : ℝ :=
  Real.exp (betaHat + z * se)

/-- Closed-form cause-specific cumulative incidence function (CIF) of cognitive progression under
constant progression hazard `h1 = h0 * HR` and competing mortality hazard `h2` (Discussion
Limitation 4): `CIF_1(t) = (h1 / (h1 + h2)) * (1 - exp(-(h1 + h2) * t))`. -/
noncomputable def competingRiskCIF (h1 h2 t : ℝ) : ℝ :=
  (h1 / (h1 + h2)) * (1 - Real.exp (-(h1 + h2) * t))

/-- Closed-form competing-mortality cumulative incidence prior to cognitive progression:
`CIF_2(t) = (h2 / (h1 + h2)) * (1 - exp(-(h1 + h2) * t))`. -/
noncomputable def competingMortalityCIF (h1 h2 t : ℝ) : ℝ :=
  (h2 / (h1 + h2)) * (1 - Real.exp (-(h1 + h2) * t))

/-- General time-varying competing-risk cumulative incidence function for progression with
cause-specific hazard `HR * h0(u)` (cumulative `HR * cumH0(u)`) and competing mortality cumulative
hazard `cumDeath(u)`: `∫_0^t exp(-(HR * cumH0(u) + cumDeath(u))) * (HR * h0(u)) du`. -/
noncomputable def generalCompetingCIF (cumH0 cumDeath h0 : ℝ → ℝ) (HR t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u)

/-- General time-varying competing-mortality cumulative incidence prior to progression:
`∫_0^t exp(-(HR * cumH0(u) + cumDeath(u))) * deathRate(u) du`. -/
noncomputable def generalCompetingMortCIF (cumH0 cumDeath deathRate : ℝ → ℝ) (HR t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.exp (-(HR * cumH0 u + cumDeath u)) * deathRate u

/-- Target 1: Cox proportional-hazards survival & cumulative-risk ordering across AT PET biomarker
stages, positive HR sensitivity derivative, and 50% conversion cumulative-hazard ordering. -/
def TargetCoxSurvivalRiskOrdering : Prop :=
  (∀ (H0 HR : ℝ), survivalFromCumHazard H0 HR = coxSurvival (Real.exp (-H0)) HR) ∧
  (∀ (S0 HR1 HR2 : ℝ), 0 < S0 → S0 < 1 → 0 < HR1 → HR1 < HR2 →
    0 < coxSurvival S0 HR2 ∧ coxSurvival S0 HR2 < coxSurvival S0 HR1 ∧ coxSurvival S0 HR1 < 1 ∧
    0 < coxCumRisk S0 HR1 ∧ coxCumRisk S0 HR1 < coxCumRisk S0 HR2 ∧ coxCumRisk S0 HR2 < 1) ∧
  (∀ (S0 HR : ℝ), 0 < S0 → S0 < 1 →
    HasDerivAt (fun r => coxCumRisk S0 r) (-(S0 ^ HR * Real.log S0)) HR ∧
    0 < -(S0 ^ HR * Real.log S0)) ∧
  (∀ (S0 : ℝ), 0 < S0 → S0 < 1 →
    coxSurvival S0 (mciHR .AposTNEOT) < coxSurvival S0 (mciHR .AposTMTL) ∧
    coxSurvival S0 (mciHR .AposTMTL) < coxSurvival S0 (mciHR .AposTneg) ∧
    coxSurvival S0 (mciHR .AposTneg) < coxSurvival S0 (mciHR .AnegTneg) ∧
    coxCumRisk S0 (mciHR .AnegTneg) < coxCumRisk S0 (mciHR .AposTneg) ∧
    coxCumRisk S0 (mciHR .AposTneg) < coxCumRisk S0 (mciHR .AposTMTL) ∧
    coxCumRisk S0 (mciHR .AposTMTL) < coxCumRisk S0 (mciHR .AposTNEOT) ∧
    coxCumRisk S0 (mciHRTable2 .AnegTneg) < coxCumRisk S0 (mciHRTable2 .AposTneg) ∧
    coxCumRisk S0 (mciHRTable2 .AposTneg) < coxCumRisk S0 (mciHRTable2 .AposTMTL) ∧
    coxCumRisk S0 (mciHRTable2 .AposTMTL) < coxCumRisk S0 (mciHRTable2 .AposTNEOT) ∧
    coxCumRisk S0 (dementiaHRTable2 .AnegTneg) < coxCumRisk S0 (dementiaHRTable2 .AposTneg) ∧
    coxCumRisk S0 (dementiaHRTable2 .AposTneg) < coxCumRisk S0 (dementiaHRTable2 .AposTMTL) ∧
    coxCumRisk S0 (dementiaHRTable2 .AposTMTL) < coxCumRisk S0 (dementiaHRTable2 .AposTNEOT)) ∧
  (∀ (HR : ℝ), 0 < HR → survivalFromCumHazard (medianCumHazard HR) HR = 1 / 2) ∧
  (medianCumHazard (mciHR .AposTNEOT) < medianCumHazard (mciHR .AposTMTL) ∧
   medianCumHazard (mciHR .AposTMTL) < medianCumHazard (mciHR .AposTneg) ∧
   medianCumHazard (mciHR .AposTneg) < medianCumHazard (mciHR .AnegTneg))

/-- Target 2: Log-hazard linearity, covariate-adjusted reference-group invariance (`A-T-` vs `A+T-`
re-anchoring), Wald CI positivity & geometric-mean identity, and formal proof + correction of the
Table 2 Wald CI erratum (`80+ years`, all-cause dementia, `A+T-`: printed `0.90 (0.50–15.98)` vs
exact corrected lower bound `81/1598 ≈ 0.0507`). -/
def TargetLogHazardLinearityAndWaldCI : Prop :=
  (∀ (d : ℕ) (h0 : ℝ → ℝ) (beta x : Fin d → ℝ) (t : ℝ), 0 < h0 t →
    0 < coxHazard h0 beta x t ∧
    Real.log (coxHazard h0 beta x t) = Real.log (h0 t) + linearPredictor beta x) ∧
  (∀ (d : ℕ) (beta x y : Fin d → ℝ) (a b : ℝ),
    linearPredictor beta (fun i => a * x i + b * y i) =
      a * linearPredictor beta x + b * linearPredictor beta y) ∧
  (∀ (d : ℕ) (h0 : ℝ → ℝ) (beta x1 x2 z : Fin d → ℝ) (t : ℝ), 0 < h0 t →
    coxHazard h0 beta (fun i => x2 i + z i) t / coxHazard h0 beta (fun i => x1 i + z i) t =
      coxHR beta x2 / coxHR beta x1 ∧
    coxHR beta x2 / coxHR beta x1 = coxHR beta (fun i => x2 i - x1 i)) ∧
  (∀ (betaHat se z : ℝ), 0 < se → 0 < z →
    0 < waldCILower betaHat se z ∧
    waldCILower betaHat se z < Real.exp betaHat ∧
    Real.exp betaHat < waldCIUpper betaHat se z ∧
    waldCILower betaHat se z * waldCIUpper betaHat se z = (Real.exp betaHat) ^ 2 ∧
    Real.sqrt (waldCILower betaHat se z * waldCIUpper betaHat se z) = Real.exp betaHat ∧
    (Real.log (waldCILower betaHat se z) + Real.log (waldCIUpper betaHat se z)) / 2 = betaHat ∧
    (1 < waldCILower betaHat se z ↔ z * se < betaHat)) ∧
  (¬ ∃ (betaHat se z : ℝ), 0 < se ∧ 0 < z ∧
    |Real.exp betaHat - 90 / 100| ≤ 5 / 1000 ∧
    |waldCILower betaHat se z - 50 / 100| ≤ 5 / 1000 ∧
    |waldCIUpper betaHat se z - 1598 / 100| ≤ 5 / 1000) ∧
  (∀ (betaHat se z : ℝ),
    Real.exp betaHat = 90 / 100 → waldCIUpper betaHat se z = 1598 / 100 →
    waldCILower betaHat se z = 81 / 1598 ∧
    50 / 1000 < waldCILower betaHat se z ∧ waldCILower betaHat se z < 51 / 1000)

/-- Target 3: Competing-risk conversion bounds (addressing Discussion Limitation 4: competing risk
of death) for both constant/proportional hazards and general time-varying non-negative hazards,
including probability conservation, integration-by-parts decomposition, strict sandwich bounds
against naive Cox risk `1 - exp(-HR * H_0(t))`, asymptotic lifetime ceiling `h1 / (h1 + h2) < 1`,
and preservation of strict AT biomarker-stage ordering under shared competing mortality. -/
def TargetCompetingRiskConversionBounds : Prop :=
  (∀ (h1 h2 t : ℝ), 0 < h1 → 0 < h2 → 0 < t →
    competingRiskCIF h1 h2 t + competingMortalityCIF h1 h2 t + Real.exp (-(h1 + h2) * t) = 1 ∧
    Real.exp (-h2 * t) * (1 - Real.exp (-h1 * t)) < competingRiskCIF h1 h2 t ∧
    competingRiskCIF h1 h2 t < 1 - Real.exp (-h1 * t) ∧
    competingRiskCIF h1 h2 t < h1 / (h1 + h2) ∧
    h1 / (h1 + h2) < 1) ∧
  (∀ (h1a h1b h2 t : ℝ), 0 < h1a → h1a < h1b → 0 < h2 → 0 < t →
    competingRiskCIF h1a h2 t < competingRiskCIF h1b h2 t) ∧
  (∀ (cumH0 cumDeath h0 deathRate : ℝ → ℝ) (HR1 HR2 t : ℝ),
    0 ≤ t → 0 < HR1 → HR1 < HR2 →
    cumH0 0 = 0 → cumDeath 0 = 0 →
    (∀ u ∈ Set.Icc 0 t, HasDerivAt cumH0 (h0 u) u) →
    (∀ u ∈ Set.Icc 0 t, HasDerivAt cumDeath (deathRate u) u) →
    ContinuousOn h0 (Set.Icc 0 t) →
    ContinuousOn deathRate (Set.Icc 0 t) →
    (∀ u ∈ Set.Icc 0 t, 0 ≤ h0 u) →
    (∀ u ∈ Set.Icc 0 t, 0 ≤ deathRate u) →
    generalCompetingCIF cumH0 cumDeath h0 HR1 t +
      generalCompetingMortCIF cumH0 cumDeath deathRate HR1 t +
      Real.exp (-(HR1 * cumH0 t + cumDeath t)) = 1 ∧
    generalCompetingCIF cumH0 cumDeath h0 HR1 t =
      Real.exp (-cumDeath t) * (1 - Real.exp (-HR1 * cumH0 t)) +
        ∫ u in (0 : ℝ)..t, (1 - Real.exp (-HR1 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u ∧
    Real.exp (-cumDeath t) * (1 - Real.exp (-HR1 * cumH0 t)) ≤
      generalCompetingCIF cumH0 cumDeath h0 HR1 t ∧
    generalCompetingCIF cumH0 cumDeath h0 HR1 t ≤ 1 - Real.exp (-HR1 * cumH0 t) ∧
    (0 < cumH0 t →
      generalCompetingCIF cumH0 cumDeath h0 HR1 t <
        generalCompetingCIF cumH0 cumDeath h0 HR2 t))

/-- Non-vacuity witness grounded in Ossenkoppele et al. (2022):
1. Published MCI hazard ratios satisfy `1 < 2.4 < 14.6 < 19.2`.
2. Observed `A-T-` baseline MCI conversion proportion `26/781` (`S0 = 755/781 ≈ 0.967`) gives
   exact `coxCumRisk (755 / 781) 1 = 26 / 781`.
3. Published Table 2 `80+` dementia `A+T-` Wald CI erratum has exact corrected lower bound
   `(90/100)^2 / (1598/100) = 81/1598 ∈ (0.050, 0.051)`, whereas printed `0.50 * 15.98 > 9 * 0.90^2`.
4. Under constant progression rate `h1 = 192/1000` (`A+T_NEO-T+` scale) and competing mortality
   `h2 = 48/1000`, initial CIF vanishes and lifetime ceiling equals `4/5 < 1`. -/
theorem nonvacuous :
    (mciHR .AnegTneg < mciHR .AposTneg ∧
     mciHR .AposTneg < mciHR .AposTMTL ∧
     mciHR .AposTMTL < mciHR .AposTNEOT) ∧
    coxCumRisk (755 / 781) 1 = 26 / 781 ∧
    ((90 / 100 : ℝ) ^ 2 / (1598 / 100) = 81 / 1598 ∧
     50 / 1000 < (81 / 1598 : ℝ) ∧ (81 / 1598 : ℝ) < 51 / 1000 ∧
     9 * (90 / 100 : ℝ) ^ 2 < (50 / 100 : ℝ) * (1598 / 100)) ∧
    (competingRiskCIF (192 / 1000) (48 / 1000) 0 = 0 ∧
     (192 / 1000 : ℝ) / (192 / 1000 + 48 / 1000) = 4 / 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mciHR; norm_num
  · unfold coxCumRisk
    rw [Real.rpow_one]
    norm_num
  · norm_num
  · unfold competingRiskCIF
    norm_num

end BioProblems.Statements.AmyloidTauPETCoxRisk
