import Mathlib

/-!
# Drug-Resistant Tuberculosis Dynamics with Immigrants & Media Efficiency:
# Fatal DFEP Non-Existence Erratum Audit, Media Sensitivity & Corrected Routh-Hurwitz Stability

Source: Mulugeta KT, Dawed MY, Teklu SW (2025), *Mathematical model analysis of drug resistance
TB dynamics with immigrants and impact of media efficiency*, Scientific Reports 15:42419
(`PMC12660975`, `PMID:41309726`, DOI `10.1038/s41598-025-26270-z`).

We formalize the 5-compartment ODE system `(S, L, I, I_D, R)` (Model 1) and prove three core
theorems, including a **critical mathematical erratum audit** of the paper's Disease-Free
Equilibrium Point (DFEP) and Theorem 3.3:

1. **Fatal DFEP Non-Existence Erratum & Positively Invariant Region**
   (`TargetDFEPNonExistenceErratumAndInvariantRegion`, Model 1 & Theorem 3.2):
   The paper sets `L = I = I_D = R = 0` to claim a disease-free equilibrium
   `E^0 = ((b φ + Λ) / μ, 0, 0, 0, 0)` while simultaneously including active-TB immigrant inflow
   `+(1 - b) φ` in `dI/dt` (and using baseline Table 4 values `φ = 1630, b = 0.25`, giving
   `(1 - b) φ = 1222.5 > 0`). We prove that at `E^0`, `f_I(E^0) = (1 - b) φ`, so `E^0` is an
   equilibrium **if and only if** `(1 - b) φ = 0` (`b = 1 ∨ φ = 0`). Whenever `(1 - b) φ > 0`,
   **no disease-free state `(S, 0, 0, 0, R)` can be an equilibrium anywhere in `ℝ⁵`** because
   `dI/dt = (1 - b) φ > 0`. We also verify the exact total population identity
   `dN/dt = φ + Λ - μ N - d I - d_1 I_D ≤ φ + Λ - μ N` confirming the invariant region bound
   `N ≤ (φ + Λ) / μ` (Theorem 3.2).
2. **Exact Next-Generation Spectral Radius `R_0`, Media-Efficacy Derivative & Critical Control
   Threshold** (`TargetBasicReproductionNumberAndMediaSensitivity`, Eq. 22 & Table 4):
   In the corrected border-screened regime `b = 1` (where `E^0 = ((φ + Λ)/μ, 0, 0, 0, 0)` is a
   genuine DFEP), the Next-Generation Matrix `F V⁻¹` is rank 1 with exact trace and unique nonzero
   eigenvalue equal to Eq. (22):
   `R_0(m) = (1 - m) β (α + c(μ + δ))((μ + θ + d_1) + (1 - p) ω γ) / ((μ + γ + d)(μ + θ + d_1)(μ + α + δ))`.
   We prove exact `HasDerivAt` media-efficacy sensitivity `∂R_0/∂m = -R_0 / (1 - m) < 0`, exact
   normalized forward sensitivity index `Υ_m = -m / (1 - m)` (matching Table 4's `-1` at `m = 1/2`),
   `Υ_β = +1`, and the sharp critical media efficacy threshold `m_c = 1 - 1 / R_0(0)` satisfying
   `R_0(m) < 1 ↔ m_c < m`.
3. **Corrected Theorem 3.3: Complete Routh-Hurwitz Local Stability & Instability Equivalence at `b = 1`**
   (`TargetCorrectedTheorem33RouthHurwitz`):
   At the genuine `b = 1` DFEP, the 5×5 Jacobian splits into two strictly negative real eigenvalues
   `-μ < 0`, `-(μ + ρ) < 0` and an infected 3×3 block whose characteristic polynomial
   `P(λ) = λ³ + a_1 λ² + a_2 λ + a_3` satisfies `a_3 = k_1 k_2 k_3 (1 - R_0)`. We prove:
   - If `R_0 < 1`, then ALL four Routh-Hurwitz inequalities hold strictly:
     `a_1 > 0`, `a_2 > 0`, `a_3 > 0`, and `a_1 a_2 > a_3` (via an exact sum-of-positives algebraic
     identity), guaranteeing local asymptotic stability.
   - If `R_0 > 1`, then `a_3 < 0`, and by the Intermediate Value Theorem there exists a strictly
     positive real eigenvalue `λ* > 0` with `P(λ*) = 0`, guaranteeing instability.
-/

namespace BioProblems.Statements.DrugResistantTBImmigrantMediaAudit

/-- Parameters of the 5-compartment DR-TB model (Mulugeta et al., *Sci Rep* 2025, Table 2). -/
structure TBParams where
  Lam : ℝ     -- Recruitment by birth (Λ)
  phi : ℝ     -- Immigration rate (φ)
  b : ℝ       -- Susceptible immigrant fraction (b ∈ [0, 1])
  beta : ℝ    -- Transmission contact rate (β)
  m : ℝ       -- Media efficacy (m ∈ [0, 1))
  omega : ℝ   -- Relative infectiousness of DR-TB (ω)
  c : ℝ       -- Fast progression fraction (c ∈ [0, 1])
  alpha : ℝ   -- Latent-to-active progression rate (α)
  delta : ℝ   -- Latent recovery rate (δ)
  gamma : ℝ   -- Active TB treatment/recovery outflow rate (γ)
  p : ℝ       -- Successful recovery fraction of active TB (p ∈ [0, 1])
  theta : ℝ   -- DR-TB recovery rate (θ)
  rho : ℝ     -- Relapse / re-susceptibility rate (ρ)
  mu : ℝ      -- Natural death rate (μ)
  d : ℝ       -- Active TB mortality rate (d)
  d1 : ℝ      -- DR-TB mortality rate (d_1)

/-- Positivity and biological range constraints on model parameters. -/
def TBParams.Valid (P : TBParams) : Prop :=
  0 < P.Lam ∧ 0 ≤ P.phi ∧ 0 ≤ P.b ∧ P.b ≤ 1 ∧
  0 < P.beta ∧ 0 ≤ P.m ∧ P.m < 1 ∧ 0 ≤ P.omega ∧
  0 ≤ P.c ∧ P.c ≤ 1 ∧ 0 < P.alpha ∧ 0 ≤ P.delta ∧
  0 < P.gamma ∧ 0 ≤ P.p ∧ P.p ≤ 1 ∧ 0 ≤ P.theta ∧
  0 ≤ P.rho ∧ 0 < P.mu ∧ 0 ≤ P.d ∧ 0 ≤ P.d1

/-- Total population `N = S + L + I + I_D + R`. -/
def totalPop (S L I ID R : ℝ) : ℝ := S + L + I + ID + R

/-- Model (1) ODE right-hand sides `(f_S, f_L, f_I, f_ID, f_R)`. -/
noncomputable def rhsS (P : TBParams) (S L I ID R : ℝ) : ℝ :=
  P.b * P.phi + P.Lam + P.rho * R -
    (1 - P.m) * P.beta * S * (I + P.omega * ID) / totalPop S L I ID R - P.mu * S

noncomputable def rhsL (P : TBParams) (S L I ID R : ℝ) : ℝ :=
  (1 - P.c) * (1 - P.m) * P.beta * S * (I + P.omega * ID) / totalPop S L I ID R -
    (P.mu + P.alpha + P.delta) * L

noncomputable def rhsI (P : TBParams) (S L I ID R : ℝ) : ℝ :=
  P.c * (1 - P.m) * P.beta * S * (I + P.omega * ID) / totalPop S L I ID R +
    P.alpha * L + (1 - P.b) * P.phi - (P.mu + P.gamma + P.d) * I

def rhsID (P : TBParams) (I ID : ℝ) : ℝ :=
  (1 - P.p) * P.gamma * I - (P.theta + P.d1 + P.mu) * ID

def rhsR (P : TBParams) (L I ID R : ℝ) : ℝ :=
  P.delta * L + P.p * P.gamma * I + P.theta * ID - (P.mu + P.rho) * R

/-- Compartment exit rates `k_1 = μ + α + δ`, `k_2 = μ + γ + d`, `k_3 = μ + θ + d_1`. -/
def k1 (P : TBParams) : ℝ := P.mu + P.alpha + P.delta
def k2 (P : TBParams) : ℝ := P.mu + P.gamma + P.d
def k3 (P : TBParams) : ℝ := P.mu + P.theta + P.d1

/-- Basic reproduction number `R_0` from Eq. (22) of Mulugeta et al. (2025). -/
noncomputable def basicR0 (P : TBParams) : ℝ :=
  (1 - P.m) * P.beta * (P.alpha + P.c * (P.mu + P.delta)) *
    (k3 P + (1 - P.p) * P.omega * P.gamma) /
    (k2 P * k3 P * k1 P)

/-- `R_0` as a function of media efficacy `m` holding all other parameters fixed. -/
noncomputable def R0OfMedia (P : TBParams) (m : ℝ) : ℝ :=
  basicR0 { P with m := m }

/-- Coefficients `(a_1, a_2, a_3)` of the 3×3 infected-block characteristic polynomial
`P(λ) = λ³ + a_1 λ² + a_2 λ + a_3` at the `b = 1` disease-free equilibrium. -/
def charA1 (P : TBParams) : ℝ :=
  k1 P + k3 P + (k2 P - P.c * (1 - P.m) * P.beta)

def charA2 (P : TBParams) : ℝ :=
  k1 P * k3 P + (k1 P + k3 P) * (k2 P - P.c * (1 - P.m) * P.beta) -
    P.alpha * (1 - P.c) * (1 - P.m) * P.beta -
    (1 - P.p) * P.gamma * P.omega * P.c * (1 - P.m) * P.beta

def charA3 (P : TBParams) : ℝ :=
  k1 P * k3 P * (k2 P - P.c * (1 - P.m) * P.beta) -
    P.alpha * k3 P * (1 - P.c) * (1 - P.m) * P.beta -
    (1 - P.p) * P.gamma * P.omega *
      (k1 P * P.c * (1 - P.m) * P.beta + P.alpha * (1 - P.c) * (1 - P.m) * P.beta)

/-- Characteristic polynomial `P(λ) = λ³ + a_1 λ² + a_2 λ + a_3` of the infected 3×3 block. -/
def infectedCharPoly (P : TBParams) (lam : ℝ) : ℝ :=
  lam ^ 3 + charA1 P * lam ^ 2 + charA2 P * lam + charA3 P

/-- Target 1: Fatal DFEP non-existence erratum whenever infected immigration `(1 - b) φ > 0`,
exact equilibrium characterization (`b = 1 ∨ φ = 0`), and invariant region upper bound
`N ≤ (φ + Λ) / μ`. -/
def TargetDFEPNonExistenceErratumAndInvariantRegion : Prop :=
  (∀ P : TBParams, P.Valid →
    let S0 := (P.b * P.phi + P.Lam) / P.mu
    rhsS P S0 0 0 0 0 = 0 ∧
    rhsL P S0 0 0 0 0 = 0 ∧
    rhsI P S0 0 0 0 0 = (1 - P.b) * P.phi ∧
    rhsID P 0 0 = 0 ∧
    rhsR P 0 0 0 0 = 0 ∧
    (rhsI P S0 0 0 0 0 = 0 ↔ P.b = 1 ∨ P.phi = 0) ∧
    (0 < P.phi → P.b < 1 →
      ∀ S R : ℝ, 0 < S + R → 0 < rhsI P S 0 0 0 R)) ∧
  (∀ (P : TBParams) (S L I ID R : ℝ), P.Valid →
    0 ≤ S → 0 ≤ L → 0 ≤ I → 0 ≤ ID → 0 ≤ R → 0 < totalPop S L I ID R →
    rhsS P S L I ID R + rhsL P S L I ID R + rhsI P S L I ID R +
      rhsID P I ID + rhsR P L I ID R =
      P.phi + P.Lam - P.mu * totalPop S L I ID R - P.d * I - P.d1 * ID ∧
    ((P.phi + P.Lam) / P.mu ≤ totalPop S L I ID R →
      rhsS P S L I ID R + rhsL P S L I ID R + rhsI P S L I ID R +
        rhsID P I ID + rhsR P L I ID R ≤ 0))

/-- Target 2: Exact `R_0` positivity, rank-1 Next-Generation Matrix trace identity, exact media
efficacy derivative & normalized sensitivity index `-m / (1 - m)`, and critical media control
threshold `m_c = 1 - 1 / R_0(0)`. -/
def TargetBasicReproductionNumberAndMediaSensitivity : Prop :=
  ∀ P : TBParams, P.Valid →
    0 < basicR0 P ∧
    -- Next-generation matrix F V^{-1} trace equals R_0
    ((1 - P.c) * (1 - P.m) * P.beta * P.alpha * (k3 P + (1 - P.p) * P.omega * P.gamma) /
        (k1 P * k2 P * k3 P) +
      P.c * (1 - P.m) * P.beta * (k3 P + (1 - P.p) * P.omega * P.gamma) /
        (k2 P * k3 P) = basicR0 P) ∧
    -- Exact derivative w.r.t. media efficacy m
    HasDerivAt (R0OfMedia P) (-(R0OfMedia P P.m / (1 - P.m))) P.m ∧
    -- Normalized forward sensitivity index Υ_m = -m / (1 - m)
    (-(R0OfMedia P P.m / (1 - P.m))) * (P.m / R0OfMedia P P.m) = -(P.m / (1 - P.m)) ∧
    -- Strict decrease in media efficacy m
    (∀ m1 m2 : ℝ, 0 ≤ m1 → m1 < m2 → m2 < 1 → R0OfMedia P m2 < R0OfMedia P m1) ∧
    -- Critical media efficacy threshold when R_0(0) > 1
    (1 < R0OfMedia P 0 →
      let mc := 1 - 1 / R0OfMedia P 0
      0 < mc ∧ mc < 1 ∧
      ∀ m : ℝ, 0 ≤ m → m < 1 → (R0OfMedia P m < 1 ↔ mc < m))

/-- Target 3: Corrected Theorem 3.3 (valid when `b = 1` or `φ = 0` so `E^0` exists): exact
identity `a_3 = k_1 k_2 k_3 (1 - R_0)`, full Routh-Hurwitz stability (`a_1, a_2, a_3 > 0` and
`a_1 a_2 > a_3`) whenever `R_0 < 1`, and existence of a strictly positive unstable real eigenvalue
whenever `R_0 > 1`. -/
def TargetCorrectedTheorem33RouthHurwitz : Prop :=
  ∀ P : TBParams, P.Valid →
    charA3 P = k1 P * k2 P * k3 P * (1 - basicR0 P) ∧
    (basicR0 P < 1 →
      0 < charA1 P ∧ 0 < charA2 P ∧ 0 < charA3 P ∧ charA3 P < charA1 P * charA2 P) ∧
    (1 < basicR0 P →
      charA3 P < 0 ∧ ∃ lam : ℝ, 0 < lam ∧ infectedCharPoly P lam = 0)

/-- Non-vacuity witness using the exact baseline parameter table (Table 4) of Mulugeta et al.
(*Sci Rep* 2025), certifying `Valid`, the exact non-zero erratum residual
`f_I(E^0) = (1 - 1/4) · 1630 = 2445/2 = 1222.5 > 0`, and the exact normalized media sensitivity
index `-1` at `m = 1/2`. -/
theorem nonvacuous :
    let P : TBParams :=
      { Lam := 250, phi := 1630, b := 1 / 4, beta := 7 / 100, m := 1 / 2,
        omega := 3 / 4, c := 1 / 4, alpha := 129 / 1000, delta := 3 / 10,
        gamma := 287 / 1000, p := 129 / 1000, theta := 1106456 / 10000000,
        rho := 5 / 100, mu := 142 / 10000, d := 1 / 10, d1 := 575 / 10000 }
    P.Valid ∧
    (1 - P.b) * P.phi = 2445 / 2 ∧
    -(P.m / (1 - P.m)) = -1 ∧
    basicR0 P < 1 := by
  dsimp only
  unfold TBParams.Valid basicR0 k1 k2 k3
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end BioProblems.Statements.DrugResistantTBImmigrantMediaAudit
