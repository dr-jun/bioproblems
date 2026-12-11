import Mathlib

/-!
# Controlled Amyloid-β Clearance Threshold, Cascade Monotonicity, and Pontryagin Optimal Dosing in Alzheimer's Disease

Source: Hao W, Lenhart S, Petrella JR (2022), *Optimal anti-amyloid-beta therapy for Alzheimer's
disease via a personalized mathematical model*, PLOS Computational Biology 18(9):e1010481
(`DOI: 10.1371/journal.pcbi.1010481`, `PMID:36054214`, `PMC9477429`, CC-BY 4.0).

We formalize the 5-biomarker personalized AD cascade ODE (Eqs. 1–5, 10) for amyloid-β (`Aβ`),
Aβ-related tau (`τ_p`), age-related tau (`τ_o`), neurodegeneration (`N`), and cognitive decline
(`C`) under anti-amyloid-β monoclonal antibody dosing control `u(t) ∈ [0, u_max]`, together with
the Pontryagin optimal control Hamiltonian (Eqs. 11–14):
1. **Exact Amyloid-β Clearance Threshold**: Under constant anti-Aβ clearance `u ≥ 0`:
   - If `u ≥ λ_Aβ`, `dAβ/dt < 0` strictly for all `Aβ > 0` (monotone amyloid clearance; no positive
     plaque steady state exists).
   - If `0 ≤ u < λ_Aβ`, there is a unique positive plaque equilibrium `Aβ*(u) = K_Aβ (1 - u/λ_Aβ)`,
     strictly decreasing in `u`, attracting from `(0, Aβ*)` and `(Aβ*, ∞)`.
2. **Global Convexity & Unique Pontryagin Optimal Dosing Projection** (formally resolving the
   printed `max`/`min` ordering typo in Eq. 14 of Hao et al. 2022): for every `ε > 0`, `u_max > 0`,
   and `(Aβ, Λ₁)`, the Hamiltonian `u ↦ ε u² - Λ₁ Aβ u + H₀` has a **unique global minimizer** on
   `[0, u_max]` given by `u⋆ = min u_max (max 0 (Λ₁ Aβ / (2 ε)))`.
3. **Downstream Biomarker Cascade Monotonicity & Carrying-Capacity Invariance** (Eqs. 2, 4, 5):
   reducing amyloid-β strictly reduces `dτ_p/dt`, reducing `τ_p` strictly reduces `dN/dt` and
   `dC/dt`, and the biomarker carrying-capacity box `[0, K_Aβ] × [0, K_τp] × [0, K_N] × [0, K_C]`
   is positively invariant.
-/

namespace BioProblems.Statements.AlzheimerAntiAmyloidControl

/-- Positive personalized AD biomarker cascade parameters (Hao, Lenhart & Petrella 2022, Eqs. 1–5). -/
structure ADTherapyParams where
  lamA : ℝ
  KA : ℝ
  lamTau : ℝ
  KTau : ℝ
  lamTauO : ℝ
  lamNTauO : ℝ
  lamNTauP : ℝ
  KN : ℝ
  lamCN : ℝ
  lamCTau : ℝ
  KC : ℝ
  h_lamA : 0 < lamA
  h_KA : 0 < KA
  h_lamTau : 0 < lamTau
  h_KTau : 0 < KTau
  h_lamTauO : 0 < lamTauO
  h_lamNTauO : 0 < lamNTauO
  h_lamNTauP : 0 < lamNTauP
  h_KN : 0 < KN
  h_lamCN : 0 < lamCN
  h_lamCTau : 0 < lamCTau
  h_KC : 0 < KC

/-- Controlled amyloid-β ODE RHS (Eq. 10): `dAβ/dt = λ_Aβ Aβ (1 - Aβ / K_Aβ) - u Aβ`. -/
noncomputable def dAbeta (p : ADTherapyParams) (u A : ℝ) : ℝ :=
  p.lamA * A * (1 - A / p.KA) - u * A

/-- Downstream tau, neurodegeneration, and cognitive decline RHS (Eqs. 2, 4, 5). -/
noncomputable def dTauP (p : ADTherapyParams) (A tauP : ℝ) : ℝ :=
  p.lamTau * A * (1 - tauP / p.KTau)

noncomputable def dNeuro (p : ADTherapyParams) (tauO tauP N : ℝ) : ℝ :=
  (p.lamNTauO * tauO + p.lamNTauP * tauP) * (1 - N / p.KN)

noncomputable def dCog (p : ADTherapyParams) (N tauP C : ℝ) : ℝ :=
  (p.lamCN * N + p.lamCTau * tauP) * (1 - C / p.KC)

/-- Controlled positive amyloid-β steady state `Aβ*(u) = K_Aβ (1 - u / λ_Aβ)` for `u < λ_Aβ`. -/
noncomputable def abetaEq (p : ADTherapyParams) (u : ℝ) : ℝ :=
  p.KA * (1 - u / p.lamA)

/-- Control-dependent slice of the Pontryagin Hamiltonian (Eqs. 11–13):
`H(u) = ε u² - Λ₁ Aβ u + H₀`. -/
def hamiltonian (eps lam1 A H0 u : ℝ) : ℝ :=
  eps * u ^ 2 - lam1 * A * u + H0

/-- Exact box-projected Pontryagin optimal anti-Aβ dose on `[0, u_max]`
(correcting the swapped `max`/`min` typography in printed Eq. 14 of Hao et al. 2022). -/
noncomputable def optimalDose (eps lam1 A umax : ℝ) : ℝ :=
  min umax (max 0 (lam1 * A / (2 * eps)))

/-- Target 1: Exact controlled logistic Aβ clearance threshold and unique positive equilibrium. -/
def TargetAmyloidClearanceThreshold : Prop :=
  (∀ (p : ADTherapyParams) (u A : ℝ),
    p.lamA ≤ u → 0 < A → dAbeta p u A < 0) ∧
  (∀ (p : ADTherapyParams) (u : ℝ),
    0 ≤ u → u < p.lamA →
    0 < abetaEq p u ∧ abetaEq p u ≤ p.KA ∧
    dAbeta p u (abetaEq p u) = 0 ∧
    (∀ A, 0 < A → A < abetaEq p u → 0 < dAbeta p u A) ∧
    (∀ A, abetaEq p u < A → dAbeta p u A < 0)) ∧
  (∀ (p : ADTherapyParams) (u1 u2 : ℝ),
    u1 < u2 → abetaEq p u2 < abetaEq p u1)

/-- Target 2: Global optimality and uniqueness of the box-projected Pontryagin anti-Aβ control
`u⋆ = min u_max (max 0 (Λ₁ Aβ / (2 ε)))` on `[0, u_max]`. -/
def TargetPontryaginOptimalDose : Prop :=
  ∀ (eps lam1 A H0 umax : ℝ),
    0 < eps → 0 < umax →
    let uStar := optimalDose eps lam1 A umax
    (0 ≤ uStar ∧ uStar ≤ umax) ∧
    (∀ u, 0 ≤ u → u ≤ umax → hamiltonian eps lam1 A H0 uStar ≤ hamiltonian eps lam1 A H0 u) ∧
    (∀ u, 0 ≤ u → u ≤ umax →
      hamiltonian eps lam1 A H0 u = hamiltonian eps lam1 A H0 uStar → u = uStar)

/-- Target 3: Biomarker carrying-capacity inward flow and strict downstream cascade monotonicity. -/
def TargetCascadeMonotonicity : Prop :=
  (∀ (p : ADTherapyParams) (u : ℝ), 0 ≤ u → dAbeta p u 0 = 0 ∧ dAbeta p u p.KA ≤ 0) ∧
  (∀ (p : ADTherapyParams) (A1 A2 tauP : ℝ),
    A1 < A2 → tauP < p.KTau → dTauP p A1 tauP < dTauP p A2 tauP) ∧
  (∀ (p : ADTherapyParams) (tauO tauP1 tauP2 N : ℝ),
    tauP1 < tauP2 → N < p.KN → dNeuro p tauO tauP1 N < dNeuro p tauO tauP2 N) ∧
  (∀ (p : ADTherapyParams) (N1 N2 tauP1 tauP2 C : ℝ),
    N1 ≤ N2 → tauP1 < tauP2 → C < p.KC → dCog p N1 tauP1 C < dCog p N2 tauP2 C) ∧
  (∀ (p : ADTherapyParams) (A tauO tauP N : ℝ),
    0 ≤ A → 0 ≤ tauO → 0 ≤ tauP → 0 ≤ N →
    0 ≤ dTauP p A 0 ∧ dTauP p A p.KTau = 0 ∧
    0 ≤ dNeuro p tauO tauP 0 ∧ dNeuro p tauO tauP p.KN = 0 ∧
    0 ≤ dCog p N tauP 0 ∧ dCog p N tauP p.KC = 0)

/-- Non-vacuity witness using ADNI-scale positive biomarker parameters. -/
theorem nonvacuous : ∃ p : ADTherapyParams, 0 < abetaEq p (p.lamA / 2) := by
  refine ⟨{
    lamA := 1 / 10, KA := 1, lamTau := 1 / 20, KTau := 1, lamTauO := 1 / 100,
    lamNTauO := 1 / 50, lamNTauP := 1 / 25, KN := 1, lamCN := 1 / 20, lamCTau := 1 / 20, KC := 1
    h_lamA := by norm_num
    h_KA := by norm_num
    h_lamTau := by norm_num
    h_KTau := by norm_num
    h_lamTauO := by norm_num
    h_lamNTauO := by norm_num
    h_lamNTauP := by norm_num
    h_KN := by norm_num
    h_lamCN := by norm_num
    h_lamCTau := by norm_num
    h_KC := by norm_num
  }, ?_⟩
  unfold abetaEq
  norm_num

end BioProblems.Statements.AlzheimerAntiAmyloidControl
