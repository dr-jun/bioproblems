import Mathlib

/-!
# Nationwide US Alopecia Areata, Totalis, and Universalis Cohort Epidemiology Rates

Source: Mostaghimi A, Gao W, Ray M, Bartolome L, Wang T, Carley C, Done N, Swallow E (2023),
*Trends in Prevalence and Incidence of Alopecia Areata, Alopecia Totalis, and Alopecia Universalis
Among Adults and Children in a US Employer-Sponsored Insured Population*,
JAMA Dermatology 159(4):411–418 (`PMC9979012`, DOI `10.1001/jamadermatol.2023.0002`).

We formalize the core mathematical relationships grounded in Methods ("Measures and Outcomes:
Prevalence and Incidence", "Statistical Analysis"), Results ("Annual Prevalence and Incidence in
the Overall Population", "Annual Prevalence and Incidence by Subgroup", "Patient Characteristics"),
and the published Incidence Cohort Table (2016–2019):

1. **Steady-State Prevalence–Incidence–Duration Identity & Rare-Disease Bound**
   (`TargetSteadyStatePrevalenceIncidenceDuration`):
   `P = I * D / (1 + I * D)` with rare-disease upper bound `P ≤ I * D`, exact prevalence-odds
   identity `P / (1 - P) = I * D`, exact relative approximation error `(I * D - P) / (I * D) = P`,
   exact duration inversion `D = P / (I * (1 - P)) ≥ P / I`, exact partial derivatives via
   `HasDerivAt`, strict monotonicity in `I` and `D`, and implied duration & sub-0.25% rare-disease
   approximation error bounds on the published 2016–2019 AA and AT/AU estimates.
2. **Cohort Ordering Across AA vs AT/AU & Subgroups, Plus 2018 Table Erratum**
   (`TargetCohortOrderingAndTableErratum`):
   Published 2016–2019 prevalence and incidence orderings (AA vs AT/AU, 2016 vs 2019 growth,
   female vs male, adults vs children/adolescents, Northeast vs other regions, age strata) and
   exact count-partition verification of the JAMA Dermatology Table — including an explicit
   counterexample and unique correction for a verified arithmetic erratum in the published 2018
   column (`8998 + 5374 = 14372 ≠ 14231`, surplus `+141`, with unique consistent Male count
   `5233 = 14231 - 8998` matching the printed `36.8%`).
3. **Person-Year Rate Additivity, ACS-Weighted Stratum Pooling & Washout-Cohort Identities**
   (`TargetPersonYearRateAdditivityAndPoolingBounds`):
   Exact additivity of disjoint subtype rates (`AA = AT/AU ⊔ Non-AT/AU`), exact person-year
   weighting and convex-hull minimax bounds (with strict interiority under stratum heterogeneity)
   for crude and American Community Survey (ACS) population-weighted pooled rates across finite
   strata, and the exact non-case survival factorization & denominator-shrinkage inequality of the
   paper's 2-year lookback prevalence / 1-year washout incidence definitions.
-/

namespace BioProblems.Statements.AlopeciaEpidemiologyRates

/-- Classical stationary prevalence–incidence–duration relation `P = I * D / (1 + I * D)`,
linking point prevalence `P`, incidence rate `I` (per person-year), and mean disease duration `D`
(in years). -/
noncomputable def steadyPrevalence (I D : ℝ) : ℝ :=
  (I * D) / (1 + I * D)

/-- Implied stationary mean disease duration `D = P / (I * (1 - P))` recovered from prevalence `P`
and incidence rate `I`. -/
noncomputable def impliedDuration (P I : ℝ) : ℝ :=
  P / (I * (1 - P))

/-- Crude person-year incidence rate (or proportion) `cases / py`. -/
noncomputable def personYearRate (cases py : ℝ) : ℝ :=
  cases / py

/-- Nationally weighted pooled rate across `n` disjoint demographic/regional strata with survey
weights `w` (American Community Survey weights in Methods, "Prevalence and Incidence"), stratum
case counts `cases`, and stratum person-years `py`. -/
noncomputable def weightedPooledRate {n : ℕ} (w cases py : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, w i * cases i) / (∑ i : Fin n, w i * py i)

/-- Unweighted (crude) person-year pooled rate across `n` disjoint strata. -/
noncomputable def pooledRate {n : ℕ} (cases py : Fin n → ℝ) : ℝ :=
  weightedPooledRate (fun _ => 1) cases py

/-- Annual prevalence rate under Mostaghimi et al. Methods ("Prevalence and Incidence"):
enrollees with at least 1 diagnosis in the year prior (`Cprior`) or newly diagnosed in the
analysis year (`Cinc`), divided by total continuously enrolled population `N`. -/
noncomputable def annualPrevalence (N Cprior Cinc : ℝ) : ℝ :=
  (Cprior + Cinc) / N

/-- Annual incidence rate under Mostaghimi et al. Methods ("Prevalence and Incidence"):
newly diagnosed enrollees (`Cinc`) divided by the at-risk washout cohort (`N - Cprior`) free of
diagnosis during the prior calendar year. -/
noncomputable def washoutIncidence (N Cprior Cinc : ℝ) : ℝ :=
  Cinc / (N - Cprior)

/-- Published incidence cohort summary counts for a single calendar year in Mostaghimi et al.
(2023), Table ("Patient Characteristics of the Incidence Cohort From 2016 to 2019"). -/
structure IncidenceCohortYear where
  total : ℕ
  female : ℕ
  male : ℕ
  northeast : ℕ
  midwest : ℕ
  south : ℕ
  west : ℕ
  atAu : ℕ
  nonAtAu : ℕ

/-- Exact additive partition consistency across sex, 4 US Census regions, and AA subtype. -/
def isPartitionConsistent (c : IncidenceCohortYear) : Prop :=
  c.female + c.male = c.total ∧
  c.northeast + c.midwest + c.south + c.west = c.total ∧
  c.atAu + c.nonAtAu = c.total

/-- Published 2016 incidence cohort counts (JAMA Dermatol. 2023, Table). -/
def cohort2016 : IncidenceCohortYear :=
  { total := 18368
    female := 12295
    male := 6073
    northeast := 4455
    midwest := 3034
    south := 7979
    west := 2900
    atAu := 1694
    nonAtAu := 16674 }

/-- Published 2017 incidence cohort counts (JAMA Dermatol. 2023, Table). -/
def cohort2017 : IncidenceCohortYear :=
  { total := 14372
    female := 9195
    male := 5177
    northeast := 3522
    midwest := 2376
    south := 6101
    west := 2373
    atAu := 1114
    nonAtAu := 13258 }

/-- Published 2018 incidence cohort counts verbatim from JAMA Dermatol. 2023 Table.
Contains a verified arithmetic erratum in the Male row (`5374` instead of `5233`, yielding
`8998 + 5374 = 14372 ≠ 14231` and `37.76% ≠ 36.8%`). -/
def cohort2018Published : IncidenceCohortYear :=
  { total := 14231
    female := 8998
    male := 5374
    northeast := 4027
    midwest := 2437
    south := 5485
    west := 2282
    atAu := 1063
    nonAtAu := 13168 }

/-- Corrected 2018 incidence cohort counts restoring the exact sex partition (`14231 - 8998 = 5233`,
whose share `5233 / 14231 ≈ 36.77%` matches the table's printed `36.8%`). -/
def cohort2018Corrected : IncidenceCohortYear :=
  { cohort2018Published with male := 5233 }

/-- Published 2019 incidence cohort counts (JAMA Dermatol. 2023, Table). -/
def cohort2019 : IncidenceCohortYear :=
  { total := 13455
    female := 8322
    male := 5133
    northeast := 3857
    midwest := 2371
    south := 5262
    west := 1965
    atAu := 1069
    nonAtAu := 12386 }

/-- Target 1: Steady-state prevalence–incidence–duration identity `P = I * D / (1 + I * D)`,
rare-disease upper bound `P ≤ I * D`, exact odds and relative-error formulas, duration inversion,
`HasDerivAt` sensitivities, strict monotonicity, and implied duration / rare-disease error bounds
for the published 2016–2019 AA and AT/AU rates. -/
def TargetSteadyStatePrevalenceIncidenceDuration : Prop :=
  (∀ I D : ℝ, 0 ≤ I → 0 ≤ D →
    0 ≤ steadyPrevalence I D ∧
    steadyPrevalence I D < 1 ∧
    steadyPrevalence I D ≤ I * D ∧
    steadyPrevalence I D / (1 - steadyPrevalence I D) = I * D ∧
    I * D - steadyPrevalence I D = I * D * steadyPrevalence I D) ∧
  (∀ I D : ℝ, 0 < I → 0 < D →
    (I * D - steadyPrevalence I D) / (I * D) = steadyPrevalence I D) ∧
  (∀ P I : ℝ, 0 ≤ P → P < 1 → 0 < I →
    steadyPrevalence I (impliedDuration P I) = P ∧
    P / I ≤ impliedDuration P I) ∧
  (∀ I D : ℝ, 0 < I → 0 ≤ D →
    impliedDuration (steadyPrevalence I D) I = D) ∧
  (∀ I D : ℝ, 0 ≤ I → 0 ≤ D →
    HasDerivAt (fun x : ℝ => steadyPrevalence x D) (D / (1 + I * D) ^ 2) I ∧
    HasDerivAt (fun d : ℝ => steadyPrevalence I d) (I / (1 + I * D) ^ 2) D) ∧
  (∀ I1 I2 D : ℝ, 0 ≤ I1 → I1 < I2 → 0 < D →
    steadyPrevalence I1 D < steadyPrevalence I2 D) ∧
  (∀ I D1 D2 : ℝ, 0 < I → 0 ≤ D1 → D1 < D2 →
    steadyPrevalence I D1 < steadyPrevalence I D2) ∧
  (let pAA16 : ℝ := 199 / 100000
   let iAA16 : ℝ := 9146 / 10000000
   let pAA19 : ℝ := 222 / 100000
   let iAA19 : ℝ := 9290 / 10000000
   let pATAU16 : ℝ := 12 / 100000
   let iATAU16 : ℝ := 892 / 10000000
   2 < impliedDuration pAA16 iAA16 ∧
   impliedDuration pAA16 iAA16 < 22 / 10 ∧
   23 / 10 < impliedDuration pAA19 iAA19 ∧
   impliedDuration pAA19 iAA19 < 25 / 10 ∧
   13 / 10 < impliedDuration pATAU16 iATAU16 ∧
   impliedDuration pATAU16 iATAU16 < 14 / 10 ∧
   impliedDuration pATAU16 iATAU16 < impliedDuration pAA16 iAA16 ∧
   impliedDuration pAA16 iAA16 < impliedDuration pAA19 iAA19 ∧
   (iAA19 * impliedDuration pAA19 iAA19 - steadyPrevalence iAA19 (impliedDuration pAA19 iAA19)) /
     (iAA19 * impliedDuration pAA19 iAA19) < 25 / 10000 ∧
   (iATAU16 * impliedDuration pATAU16 iATAU16 -
     steadyPrevalence iATAU16 (impliedDuration pATAU16 iATAU16)) /
     (iATAU16 * impliedDuration pATAU16 iATAU16) < 2 / 10000)

/-- Target 2: Published 2016–2019 AA vs AT/AU and demographic subgroup prevalence/incidence
orderings (Results), exact Table partition verification, monotonic female-share decline, and
formal counterexample + unique correction for the 2018 Male count erratum in the published Table. -/
def TargetCohortOrderingAndTableErratum : Prop :=
  -- (1) Overall AA vs AT/AU prevalence & incidence trends (2016–2019)
  ((199 / 100000 : ℝ) < 222 / 100000 ∧
   (12 / 100000 : ℝ) < 19 / 100000 ∧
   ((222 / 100000 : ℝ) - 199 / 100000) / (199 / 100000) <
     ((19 / 100000 : ℝ) - 12 / 100000) / (12 / 100000) ∧
   (5 / 100 : ℝ) < (12 / 100000) / (199 / 100000) ∧
   ((12 / 100000 : ℝ) / (199 / 100000)) < (19 / 100000) / (222 / 100000) ∧
   ((19 / 100000 : ℝ) / (222 / 100000)) < 10 / 100 ∧
   (5 / 100 : ℝ) < (709 / 10000000) / (8739 / 10000000) ∧
   ((709 / 10000000 : ℝ) / (8739 / 10000000)) < (892 / 10000000) / (9146 / 10000000) ∧
   ((892 / 10000000 : ℝ) / (9146 / 10000000)) < 10 / 100) ∧
  -- (2) Uniform demographic & regional prevalence-ratio dominance (Results, 2016–2019 ranges)
  (∀ pF pM : ℝ, 252 / 100000 ≤ pF → pF ≤ 271 / 100000 →
    145 / 100000 ≤ pM → pM ≤ 171 / 100000 → pM < pF ∧ 28 / 19 ≤ pF / pM) ∧
  (∀ pA pC : ℝ, 220 / 100000 ≤ pA → pA ≤ 245 / 100000 →
    120 / 100000 ≤ pC → pC ≤ 135 / 100000 → pC < pA ∧ 44 / 27 ≤ pA / pC) ∧
  (∀ pNE pO : ℝ, 273 / 100000 ≤ pNE → pNE ≤ 305 / 100000 →
    155 / 100000 ≤ pO → pO ≤ 222 / 100000 → pO < pNE ∧ 91 / 74 ≤ pNE / pO) ∧
  (∀ p12 p05 : ℝ, 149 / 100000 ≤ p12 → p12 ≤ 165 / 100000 →
    67 / 100000 ≤ p05 → p05 ≤ 72 / 100000 → p05 < p12 ∧ 2 < p12 / p05) ∧
  (∀ p18 p65 : ℝ, 254 / 100000 ≤ p18 → p18 ≤ 278 / 100000 →
    150 / 100000 ≤ p65 → p65 ≤ 167 / 100000 → p65 < p18 ∧ 3 / 2 < p18 / p65) ∧
  -- (3) Uniform demographic & regional incidence-rate-ratio dominance (per 100,000 PYs)
  (∀ iF iM : ℝ, 10853 / 100 ≤ iF → iF ≤ 11856 / 100 →
    6368 / 100 ≤ iM → iM ≤ 7209 / 100 → iM < iF ∧ 3 / 2 < iF / iM) ∧
  (∀ iA iC : ℝ, 9545 / 100 ≤ iA → iA ≤ 10263 / 100 →
    5608 / 100 ≤ iC → iC ≤ 6005 / 100 → iC < iA ∧ 3 / 2 < iA / iC) ∧
  (∀ iNE iO : ℝ, 11695 / 100 ≤ iNE → iNE ≤ 12421 / 100 →
    6716 / 100 ≤ iO → iO ≤ 9712 / 100 → iO < iNE ∧ 6 / 5 < iNE / iO) ∧
  -- (4) Table partition consistency, 2018 erratum counterexample + unique correction, & trends
  (isPartitionConsistent cohort2016 ∧
   isPartitionConsistent cohort2017 ∧
   isPartitionConsistent cohort2019 ∧
   ¬ isPartitionConsistent cohort2018Published ∧
   cohort2018Published.female + cohort2018Published.male = cohort2018Published.total + 141 ∧
   9 / 1000 < |(cohort2018Published.male : ℝ) / (cohort2018Published.total : ℝ) - 368 / 1000| ∧
   isPartitionConsistent cohort2018Corrected ∧
   (∀ m : ℕ, cohort2018Published.female + m = cohort2018Published.total ↔
     m = cohort2018Corrected.male) ∧
   |(cohort2018Corrected.male : ℝ) / (cohort2018Corrected.total : ℝ) - 368 / 1000| < 1 / 2000 ∧
   (7 / 100 : ℝ) < (cohort2016.atAu : ℝ) / cohort2016.total ∧
   ((cohort2016.atAu : ℝ) / cohort2016.total) < 10 / 100 ∧
   (7 / 100 : ℝ) < (cohort2017.atAu : ℝ) / cohort2017.total ∧
   ((cohort2017.atAu : ℝ) / cohort2017.total) < 10 / 100 ∧
   (7 / 100 : ℝ) < (cohort2018Corrected.atAu : ℝ) / cohort2018Corrected.total ∧
   ((cohort2018Corrected.atAu : ℝ) / cohort2018Corrected.total) < 10 / 100 ∧
   (7 / 100 : ℝ) < (cohort2019.atAu : ℝ) / cohort2019.total ∧
   ((cohort2019.atAu : ℝ) / cohort2019.total) < 10 / 100 ∧
   ((cohort2019.female : ℝ) / cohort2019.total) <
     (cohort2018Corrected.female : ℝ) / cohort2018Corrected.total ∧
   ((cohort2018Corrected.female : ℝ) / cohort2018Corrected.total) <
     (cohort2017.female : ℝ) / cohort2017.total ∧
   ((cohort2017.female : ℝ) / cohort2017.total) <
     (cohort2016.female : ℝ) / cohort2016.total)

/-- Target 3: Exact person-year rate additivity over disjoint subtypes (`AA = AT/AU ⊔ Non-AT/AU`),
ACS-weighted and crude person-year pooling convex-hull bounds across finite strata (with strict
interiority under heterogeneous rates), and the exact 2-year lookback prevalence / 1-year washout
incidence identities from Methods ("Prevalence and Incidence"). -/
def TargetPersonYearRateAdditivityAndPoolingBounds : Prop :=
  (∀ c1 c2 py : ℝ, personYearRate (c1 + c2) py = personYearRate c1 py + personYearRate c2 py) ∧
  (∀ c1 c2 py : ℝ, 0 ≤ c1 → 0 ≤ c2 → 0 < py →
    0 ≤ personYearRate c1 py ∧ personYearRate c1 py ≤ personYearRate (c1 + c2) py) ∧
  (∀ (n : ℕ) (w cases py : Fin n → ℝ),
    0 < n → (∀ i, 0 < w i) → (∀ i, 0 < py i) →
    let W := ∑ i : Fin n, w i * py i
    0 < W ∧
    (∑ i : Fin n, (w i * py i) / W = 1) ∧
    weightedPooledRate w cases py =
      ∑ i : Fin n, ((w i * py i) / W) * personYearRate (cases i) (py i) ∧
    (∀ L : ℝ, (∀ i, L ≤ personYearRate (cases i) (py i)) → L ≤ weightedPooledRate w cases py) ∧
    (∀ U : ℝ, (∀ i, personYearRate (cases i) (py i) ≤ U) → weightedPooledRate w cases py ≤ U) ∧
    ((∃ i j : Fin n, personYearRate (cases i) (py i) < personYearRate (cases j) (py j)) →
      (∃ i : Fin n, personYearRate (cases i) (py i) < weightedPooledRate w cases py) ∧
      (∃ j : Fin n, weightedPooledRate w cases py < personYearRate (cases j) (py j)))) ∧
  (∀ (n : ℕ) (cases py : Fin n → ℝ),
    0 < n → (∀ i, 0 < py i) →
    let PY := ∑ i : Fin n, py i
    0 < PY ∧
    pooledRate cases py = ∑ i : Fin n, (py i / PY) * personYearRate (cases i) (py i) ∧
    (∀ L U : ℝ, (∀ i, L ≤ personYearRate (cases i) (py i) ∧ personYearRate (cases i) (py i) ≤ U) →
      L ≤ pooledRate cases py ∧ pooledRate cases py ≤ U)) ∧
  (∀ N Cprior Cinc : ℝ,
    0 ≤ Cprior → 0 ≤ Cinc → Cprior + Cinc < N →
    0 ≤ annualPrevalence N Cprior Cinc ∧
    annualPrevalence N Cprior Cinc < 1 ∧
    0 ≤ washoutIncidence N Cprior Cinc ∧
    washoutIncidence N Cprior Cinc < 1 ∧
    1 - annualPrevalence N Cprior Cinc =
      (1 - Cprior / N) * (1 - washoutIncidence N Cprior Cinc) ∧
    Cinc / N ≤ washoutIncidence N Cprior Cinc ∧
    (0 < Cprior → 0 < Cinc → Cinc / N < washoutIncidence N Cprior Cinc) ∧
    Cinc / N ≤ annualPrevalence N Cprior Cinc)

/-- Non-vacuity witness evaluated at Mostaghimi et al.'s published 2016 AA prevalence (`0.199%`),
2016 AA incidence (`91.46` per `100,000` PYs), 2016 cohort partition, and the exact 2018 Table
sex-count discrepancy (`5374 - 5233 = 141`). -/
theorem nonvacuous :
    steadyPrevalence (9146 / 10000000) (impliedDuration (199 / 100000) (9146 / 10000000)) =
      199 / 100000 ∧
    isPartitionConsistent cohort2016 ∧
    cohort2018Published.male - cohort2018Corrected.male = 141 ∧
    personYearRate (1694 + 16674) 18368 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold steadyPrevalence impliedDuration
    norm_num
  · unfold isPartitionConsistent cohort2016
    decide
  · unfold cohort2018Published cohort2018Corrected
    decide
  · unfold personYearRate
    norm_num

end BioProblems.Statements.AlopeciaEpidemiologyRates
