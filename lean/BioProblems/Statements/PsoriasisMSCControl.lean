import Mathlib

/-!
# Invariant Box, Keratinocyte Cap Suppression, and Impulsive Periodic Ceiling in Psoriasis MSC Therapy

Source: Kushary S, Cao X, Ghosh T, Roy PK (2024), *A mathematical insight to control the disease
psoriasis using mesenchymal stem cell transplantation with a biologic inhibitor*,
Scientific Reports 14:22040 (`DOI: 10.1038/s41598-024-71251-3`, `PMID:39300232`, `PMC11413237`).

We formalize the 4-compartment ODE for T cells (`T`), Dendritic cells (`D`), Keratinocytes (`K`),
and Mesenchymal Stem Cells (`S_M`):
1. Exact positive invariance and inward boundary flow on the bounding box `Γ` (Theorems 1–2):
   `B₁ = α_T / μ_T + η T_max / (4 μ_T)`, `B₂ = α_D / μ_D`,
   `B₃(S_min) = α_K / μ_K + β₁ B₁ B₂ / (μ_K (1 + γ₁ S_min)) + β₂ B₁ B₂ / (μ_K (1 + γ₂ S_min))`,
   `B₄ = α_SM / μ_SM`.
2. Strict monotone suppression of the keratinocyte upper bound `B₃(S_min)` as the mesenchymal stem
   cell floor `S_min` increases.
3. Exact closed-form geometric series formula and strict periodic ceiling
   `S_M^* + δ / (1 - exp(-μ_SM τ))` for impulsive periodic MSC transplantation of dose `δ` at
   interval `τ` (Section "Impulsive MSC replacement").
-/

namespace BioProblems.Statements.PsoriasisMSCControl

/-- Positive biological parameters of the Kushary–Cao–Ghosh–Roy (2024) psoriasis–MSC ODE model. -/
structure PsoriasisParams where
  alphaT : ℝ
  eta : ℝ
  Tmax : ℝ
  beta1 : ℝ
  gamma1 : ℝ
  xi : ℝ
  muT : ℝ
  alphaD : ℝ
  beta2 : ℝ
  gamma2 : ℝ
  muD : ℝ
  alphaK : ℝ
  muK : ℝ
  alphaSM : ℝ
  muSM : ℝ
  h_alphaT : 0 < alphaT
  h_eta : 0 < eta
  h_Tmax : 0 < Tmax
  h_beta1 : 0 < beta1
  h_gamma1 : 0 < gamma1
  h_xi : 0 < xi
  h_muT : 0 < muT
  h_alphaD : 0 < alphaD
  h_beta2 : 0 < beta2
  h_gamma2 : 0 < gamma2
  h_muD : 0 < muD
  h_alphaK : 0 < alphaK
  h_muK : 0 < muK
  h_alphaSM : 0 < alphaSM
  h_muSM : 0 < muSM

/-- 4D ODE vector field `(dT/dt, dD/dt, dK/dt, dS_M/dt)` of Eq. (2), Kushary et al. (2024). -/
noncomputable def dT (p : PsoriasisParams) (T D K SM : ℝ) : ℝ :=
  p.alphaT + p.eta * T * (1 - T / p.Tmax) - p.beta1 * T * D / (1 + p.gamma1 * SM) -
    p.xi * T * K - p.muT * T

noncomputable def dD (p : PsoriasisParams) (T D SM : ℝ) : ℝ :=
  p.alphaD - p.beta2 * T * D / (1 + p.gamma2 * SM) - p.muD * D

noncomputable def dK (p : PsoriasisParams) (T D K SM : ℝ) : ℝ :=
  p.alphaK + p.beta1 * T * D / (1 + p.gamma1 * SM) + p.beta2 * T * D / (1 + p.gamma2 * SM) -
    p.muK * K

noncomputable def dSM (p : PsoriasisParams) (SM : ℝ) : ℝ :=
  p.alphaSM - p.muSM * SM

/-- Exact bounding-box caps `B₁, B₂, B₃(S_min), B₄` from Theorem 2 of Kushary et al. (2024). -/
noncomputable def capB1 (p : PsoriasisParams) : ℝ :=
  p.alphaT / p.muT + p.eta * p.Tmax / (4 * p.muT)

noncomputable def capB2 (p : PsoriasisParams) : ℝ :=
  p.alphaD / p.muD

noncomputable def capB3 (p : PsoriasisParams) (Smin : ℝ) : ℝ :=
  p.alphaK / p.muK +
    p.beta1 * capB1 p * capB2 p / (p.muK * (1 + p.gamma1 * Smin)) +
    p.beta2 * capB1 p * capB2 p / (p.muK * (1 + p.gamma2 * Smin))

noncomputable def capB4 (p : PsoriasisParams) : ℝ :=
  p.alphaSM / p.muSM

/-- Post-impulse MSC level after `n` periodic transplants of dose `δ` every `τ` days, starting from
`S_M(0⁺) = δ` under `dS_M/dt = α_SM - μ_SM S_M` between impulses. -/
noncomputable def impulsiveMSC (p : PsoriasisParams) (delta tau : ℝ) : ℕ → ℝ
  | 0 => delta
  | n + 1 =>
      capB4 p + (impulsiveMSC p delta tau n - capB4 p) * Real.exp (-p.muSM * tau) + delta

/-- Exact periodic post-impulse MSC ceiling `S_M^* + δ / (1 - exp(-μ_SM τ))`. -/
noncomputable def impulsiveCeiling (p : PsoriasisParams) (delta tau : ℝ) : ℝ :=
  capB4 p + delta / (1 - Real.exp (-p.muSM * tau))

/-- Target 1: Exact positivity and inward boundary flow on every face of the bounding box `Γ`. -/
def TargetInvariantBox : Prop :=
  ∀ (p : PsoriasisParams) (T D K SM Smin : ℝ),
    0 ≤ T → T ≤ capB1 p →
    0 ≤ D → D ≤ capB2 p →
    0 ≤ K → K ≤ capB3 p Smin →
    0 ≤ Smin → Smin ≤ SM →
    0 < dT p 0 D K SM ∧
    dT p (capB1 p) D K SM ≤ 0 ∧
    0 < dD p T 0 SM ∧
    dD p T (capB2 p) SM ≤ 0 ∧
    0 < dK p T D 0 SM ∧
    dK p T D (capB3 p Smin) SM ≤ 0 ∧
    0 < dSM p 0 ∧
    dSM p (capB4 p) = 0

/-- Target 2: Strictly higher MSC floor `S_min` strictly reduces the keratinocyte plaque cap `B₃`. -/
def TargetMSCKeratinocyteSuppression : Prop :=
  ∀ (p : PsoriasisParams) (S1 S2 : ℝ),
    0 ≤ S1 → S1 < S2 → capB3 p S2 < capB3 p S1

/-- Target 3: Exact closed-form geometric series formula and strict periodic ceiling for impulsive
MSC transplantation (`S_M(nτ⁺)`), strictly exceeding the endogenous baseline `S_M^*`. -/
def TargetImpulsiveMSCPeriodicCeiling : Prop :=
  ∀ (p : PsoriasisParams) (delta tau : ℝ),
    0 < delta → 0 < tau →
    (∀ n : ℕ,
      let r := Real.exp (-p.muSM * tau)
      impulsiveMSC p delta tau n =
        capB4 p * (1 - r ^ n) + delta * (1 - r ^ (n + 1)) / (1 - r)) ∧
    (∀ n : ℕ, impulsiveMSC p delta tau n < impulsiveCeiling p delta tau) ∧
    capB4 p < impulsiveCeiling p delta tau

/-- Non-vacuity witness: positive parameter tuple for the psoriasis–MSC dynamical model. -/
theorem nonvacuous : ∃ p : PsoriasisParams, 0 < capB1 p ∧ 0 < capB3 p 0 ∧ 0 < capB4 p := by
  refine ⟨{
    alphaT := 15, eta := 1 / 10, Tmax := 100, beta1 := 1 / 50, gamma1 := 1 / 2,
    xi := 1 / 100, muT := 1 / 10, alphaD := 10, beta2 := 1 / 50, gamma2 := 1 / 2,
    muD := 1 / 10, alphaK := 5, muK := 1 / 10, alphaSM := 1, muSM := 1 / 2
    h_alphaT := by norm_num
    h_eta := by norm_num
    h_Tmax := by norm_num
    h_beta1 := by norm_num
    h_gamma1 := by norm_num
    h_xi := by norm_num
    h_muT := by norm_num
    h_alphaD := by norm_num
    h_beta2 := by norm_num
    h_gamma2 := by norm_num
    h_muD := by norm_num
    h_alphaK := by norm_num
    h_muK := by norm_num
    h_alphaSM := by norm_num
    h_muSM := by norm_num
  }, ?_, ?_, ?_⟩
  · unfold capB1; norm_num
  · unfold capB3 capB1 capB2; norm_num
  · unfold capB4; norm_num

/- Kushary et al., (2), (8)–(11), Lemma 3, (12)–(22), Theorem 4 and Tables.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11413237.1/PMC11413237.1.xml -/

noncomputable def CubicRH (a b c : ℝ) : Prop := 0 < a ∧ 0 < c ∧ c < a*b

theorem nonvacuous_cubic : CubicRH 3 3 1 := by norm_num [CubicRH]

end BioProblems.Statements.PsoriasisMSCControl
