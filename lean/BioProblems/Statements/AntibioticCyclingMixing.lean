import Mathlib

/-!
# Optimal Antibiotic Stewardship: Clinical Information Advantage & Mixing vs. Cycling Trade-Off

Source: Beardmore RE, Peña-Miller R, Gori F, Iredell J (2017),
*Antibiotic Cycling and Antibiotic Mixing: Which One Best Mitigates Antibiotic Resistance?*,
Molecular Biology and Evolution 34(4):802–817
(`DOI: 10.1093/molbev/msw292`, `PMID: 28096304`, `PMC5400377`).

We formalize the clinical drug-allocation and two-strain resistance optimal control models
(Eqs. 1–3b, generalizing Reluga 2005):
1. **Static Cohort Information-Optimal Allocation** (Eqs. 1–2): For resistance prevalences
   `p, q ∈ [0, 1]` to drugs A and B, the expected appropriately treated patient fraction
   `E(a; p, q) = a (1 - p) + (1 - a) (1 - q)` is maximized on `[0, 1]` by pure allocation
   (`a = 1` if `q > p`, `a = 0` if `p > q`), outperforming 50–50 mixing (`a = 1/2`) by the exact
   margin `|p - q| / 2`.
2. **Two-Strain Positive Invariance & Instantaneous Bang-Bang Burden Minimization** (Eqs. 3a–3b):
   For `dI₁/dt = m₁ + I₁ (1 - I₁ - I₂) - γ₁ a I₁` and
   `dI₂/dt = m₂ + I₂ (1 - I₁ - I₂) - γ₂ (1 - a) I₂`, the nonnegative orthant is positively
   invariant, and the instantaneous total-infection rate `d(I₁ + I₂)/dt` is globally minimized
   over `a ∈ [0, 1]` by the bang-bang law `a_opt = 1` if `γ₁ I₁ ≥ γ₂ I₂` else `0`, reducing
   instantaneous burden below 50–50 mixing by the exact margin `|γ₁ I₁ - γ₂ I₂| / 2`.
3. **Symmetric Equilibrium Trade-Off Explaining Mixing vs. Static Monotherapy**:
   Under symmetric clearance (`γ₁ = γ₂ = γ`, `m₁ = m₂ = 0`), static monotherapy (`a = 1`)
   always admits the resistant takeover steady state `(0, 1)` with total burden `S = 1`, whereas
   50–50 mixing (`a = 1/2`) reduces the symmetric coexistence equilibrium to `S_mix = 1 - γ/2 < 1`
   for `γ < 2` and drives complete eradication (`dS/dt < 0` for all `S > 0`) for `γ ≥ 2`.
-/

namespace BioProblems.Statements.AntibioticCyclingMixing

/-- Nonnegative admittance and positive clearance parameters for the two-strain clinic model
(Beardmore et al. 2017, Eqs. 3a–3b). -/
structure AntibioticParams where
  m1 : ℝ
  m2 : ℝ
  g1 : ℝ
  g2 : ℝ
  h_m1 : 0 ≤ m1
  h_m2 : 0 ≤ m2
  h_g1 : 0 < g1
  h_g2 : 0 < g2

/-- Expected fraction of patients receiving an appropriate antibiotic (Eqs. 1–2):
`E(a; p, q) = a (1 - p) + (1 - a) (1 - q)`. -/
def expectedAppropriate (p q a : ℝ) : ℝ :=
  a * (1 - p) + (1 - a) * (1 - q)

/-- Drug-2-resistant strain `I₁` ODE RHS (Eq. 3a). -/
def dI1 (P : AntibioticParams) (a I1 I2 : ℝ) : ℝ :=
  P.m1 + I1 * (1 - I1 - I2) - P.g1 * a * I1

/-- Drug-1-resistant strain `I₂` ODE RHS (Eq. 3b). -/
def dI2 (P : AntibioticParams) (a I1 I2 : ℝ) : ℝ :=
  P.m2 + I2 * (1 - I1 - I2) - P.g2 * (1 - a) * I2

/-- Total infected patient burden rate `d(I₁ + I₂)/dt`. -/
def dTotal (P : AntibioticParams) (a I1 I2 : ℝ) : ℝ :=
  dI1 P a I1 I2 + dI2 P a I1 I2

/-- Instantaneous bang-bang drug allocation minimizing `d(I₁ + I₂)/dt`. -/
noncomputable def bangBangAlloc (P : AntibioticParams) (I1 I2 : ℝ) : ℝ :=
  if P.g2 * I2 ≤ P.g1 * I1 then 1 else 0

/-- Target 1: Optimal cohort allocation and exact excess treatment advantage `|p - q| / 2`
over 50–50 mixing (Eqs. 1–2). -/
def TargetClinicalInformationAdvantage : Prop :=
  (∀ (p q a : ℝ), 0 ≤ a → a ≤ 1 →
    expectedAppropriate p q a ≤ max (1 - p) (1 - q)) ∧
  (∀ (p q : ℝ),
    max (1 - p) (1 - q) - expectedAppropriate p q (1 / 2) = |p - q| / 2) ∧
  (∀ (p q a : ℝ), p < q → 0 ≤ a → a < 1 →
    expectedAppropriate p q a < expectedAppropriate p q 1) ∧
  (∀ (p q a : ℝ), q < p → 0 < a → a ≤ 1 →
    expectedAppropriate p q a < expectedAppropriate p q 0)

/-- Target 2: Positive orthant inward flow and instantaneous bang-bang burden minimization
with exact improvement `|γ₁ I₁ - γ₂ I₂| / 2` over 50–50 mixing (Eqs. 3a–3b). -/
def TargetTwoStrainBangBangControl : Prop :=
  (∀ (P : AntibioticParams) (a I1 I2 : ℝ),
    0 ≤ dI1 P a 0 I2 ∧ 0 ≤ dI2 P a I1 0) ∧
  (∀ (P : AntibioticParams) (a I1 I2 : ℝ), 0 ≤ a → a ≤ 1 →
    dTotal P (bangBangAlloc P I1 I2) I1 I2 ≤ dTotal P a I1 I2) ∧
  (∀ (P : AntibioticParams) (I1 I2 : ℝ),
    dTotal P (1 / 2) I1 I2 - dTotal P (bangBangAlloc P I1 I2) I1 I2 =
      |P.g1 * I1 - P.g2 * I2| / 2)

/-- Target 3: Symmetric-strain steady-state trade-off between static monotherapy (`S = 1`)
and 50–50 mixing (`S = 1 - γ/2` for `γ < 2`, global eradication for `γ ≥ 2`). -/
def TargetSymmetricMixingVsMonotherapy : Prop :=
  (∀ (P : AntibioticParams), P.m1 = 0 → P.m2 = 0 →
    dI1 P 1 0 1 = 0 ∧ dI2 P 1 0 1 = 0 ∧ dI1 P 0 1 0 = 0 ∧ dI2 P 0 1 0 = 0) ∧
  (∀ (P : AntibioticParams) (g : ℝ),
    P.m1 = 0 → P.m2 = 0 → P.g1 = g → P.g2 = g → g < 2 →
    let Ieq := (1 - g / 2) / 2
    0 < Ieq ∧ dI1 P (1 / 2) Ieq Ieq = 0 ∧ dI2 P (1 / 2) Ieq Ieq = 0 ∧ Ieq + Ieq < 1) ∧
  (∀ (P : AntibioticParams) (g I1 I2 : ℝ),
    P.m1 = 0 → P.m2 = 0 → P.g1 = g → P.g2 = g → 2 ≤ g →
    0 ≤ I1 → 0 ≤ I2 → 0 < I1 + I2 →
    dTotal P (1 / 2) I1 I2 < 0)

/-- Non-vacuity witness matching the paper's 90% vs. 10% clinical resistance example. -/
theorem nonvacuous :
    expectedAppropriate (9 / 10) (1 / 10) 0 - expectedAppropriate (9 / 10) (1 / 10) (1 / 2) = 2 / 5 := by
  unfold expectedAppropriate
  norm_num

end BioProblems.Statements.AntibioticCyclingMixing
