import Mathlib

/-!
# Analytical Equilibrium Stability, Boundary-Equilibrium Bifurcations, and Treatment Shift in Atopic Dermatitis

Source: Tanaka G, Domínguez-Hüttinger E, Christodoulides P, Aihara K, Tanaka RJ (2018),
*Bifurcation analysis of a mathematical model of atopic dermatitis to determine patient-specific
effects of treatments on dynamic phenotypes*, Journal of Theoretical Biology 448:66–79
(`DOI: 10.1016/j.jtbi.2018.04.002`, `PMID:29625204`, CC-BY 4.0).

We formalize the 2D hybrid skin-barrier / pathogen-load ODE (Eqs. 6–7) under constant topical
antibiotics `Abar`, emollients `Ebar`, and corticosteroids `Cbar`, together with:
1. Exact healthy steady state `H = (P_H, B_H)` (Eqs. 11–12) and its unconditional local asymptotic
   stability via the exact 2×2 Jacobian (Eq. 10: `tr(J_H) < 0` and `det(J_H) > 0`).
2. Exact boundary-equilibrium (BE) bifurcation equivalence (Eq. 13): `P_H < P⁺ ↔ κ_P < κ_P⁺`.
3. Strict monotone therapeutic widening of the healthy recovery threshold `κ_P⁺` under topical
   antibiotics `Abar` and emollients `Ebar`.
4. Exact stability criterion for the unhealthy flare equilibrium `U = (P_U, B_U)` Jacobian `J_U`
   (Eq. 10), making precise the `B_U ≈ 0` approximation used in Tanaka et al. (2018).
-/

namespace BioProblems.Statements.AtopicDermatitisBifurcation

/-- Positive biological parameters and constant topical treatment doses `(Abar, Ebar, Cbar)`
of the Tanaka et al. (2018) atopic dermatitis model (Eqs. 6–17). -/
structure ADParams where
  Penv : ℝ
  gammaB : ℝ
  kappaP : ℝ
  alphaI : ℝ
  deltaP : ℝ
  kappaB : ℝ
  gammaR : ℝ
  deltaB : ℝ
  gammaG : ℝ
  Pplus : ℝ
  Pminus : ℝ
  Roff : ℝ
  Ron : ℝ
  Gstar : ℝ
  Koff : ℝ
  mon : ℝ
  betaon : ℝ
  Abar : ℝ
  Ebar : ℝ
  Cbar : ℝ
  beta1 : ℝ
  beta2 : ℝ
  beta3 : ℝ
  h_Penv : 0 < Penv
  h_gammaB : 0 < gammaB
  h_kappaP : 0 < kappaP
  h_alphaI : 0 < alphaI
  h_deltaP : 0 < deltaP
  h_kappaB : 0 < kappaB
  h_gammaR : 0 < gammaR
  h_deltaB : 0 < deltaB
  h_gammaG : 0 < gammaG
  h_Pminus : 0 < Pminus
  h_Pord : Pminus < Pplus
  h_Roff : 0 ≤ Roff
  h_Ron : 0 < Ron
  h_Gstar : 0 ≤ Gstar
  h_Koff : 0 ≤ Koff
  h_mon : 0 < mon
  h_Abar : 0 ≤ Abar
  h_Ebar : 0 ≤ Ebar
  h_Cbar : 0 ≤ Cbar
  h_beta1 : 0 ≤ beta1
  h_beta2 : 0 ≤ beta2
  h_beta3 : 0 ≤ beta3

/-- Corticosteroid attenuation factors `c_j = 1 / (1 + β_j C̄)` (Section 3.1). -/
noncomputable def c1 (p : ADParams) : ℝ := 1 / (1 + p.beta1 * p.Cbar)
noncomputable def c2 (p : ADParams) : ℝ := 1 / (1 + p.beta2 * p.Cbar)
noncomputable def c3 (p : ADParams) : ℝ := 1 / (1 + p.beta3 * p.Cbar)

/-- Effective barrier production rate `κ̃_B(R) = κ_B / ((1 + c₂ γ_R R)(1 + c₃ γ_G G*))`. -/
noncomputable def effKappaB (p : ADParams) (R : ℝ) : ℝ :=
  p.kappaB / ((1 + c2 p * p.gammaR * R) * (1 + c3 p * p.gammaG * p.Gstar))

/-- Effective pathogen clearance rate `r_P(R) = c₁ α_I R + δ_P + Ā`. -/
noncomputable def effClearance (p : ADParams) (R : ℝ) : ℝ :=
  c1 p * p.alphaI * R + p.deltaP + p.Abar

/-- Right-hand side of Eqs. (6)–(7) for fixed switch state `(R, K)`. -/
noncomputable def pDot (p : ADParams) (R P B : ℝ) : ℝ :=
  p.Penv * p.kappaP / (1 + p.gammaB * B) - effClearance p R * P

noncomputable def bDot (p : ADParams) (R K B : ℝ) : ℝ :=
  effKappaB p R * (1 - B) - p.deltaB * K * B + p.Ebar

/-- Healthy steady-state barrier integrity `B_H` (Eq. 12). -/
noncomputable def healthyB (p : ADParams) : ℝ :=
  (effKappaB p p.Roff + p.Ebar) / (effKappaB p p.Roff + p.deltaB * p.Koff)

/-- Healthy steady-state pathogen load `P_H` (Eq. 11). -/
noncomputable def healthyP (p : ADParams) : ℝ :=
  p.Penv * p.kappaP / (effClearance p p.Roff * (1 + p.gammaB * healthyB p))

/-- Healthy boundary-equilibrium (BE) permeability threshold `κ_P⁺` (Eq. 13). -/
noncomputable def kappaPPlus (p : ADParams) : ℝ :=
  (1 + p.gammaB * healthyB p) * effClearance p p.Roff * p.Pplus / p.Penv

/-- Exact 2×2 Jacobian (Eq. 10) at any equilibrium `(P*, B*)` with switch `(R*, K*, K')`. -/
noncomputable def jacobianAt (p : ADParams) (R K Kprime B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(effClearance p R), -p.Penv * p.kappaP * p.gammaB / (1 + p.gammaB * B) ^ 2;
     -p.deltaB * Kprime * B, -(effKappaB p R + p.deltaB * K)]

/-- Target 1: `(P_H, B_H)` is an exact steady state with strictly negative trace and strictly
positive determinant of `J_H` (`K' = 0`). -/
def TargetHealthyEquilibriumStability : Prop :=
  ∀ p : ADParams,
    0 < healthyB p ∧
    0 < healthyP p ∧
    pDot p p.Roff (healthyP p) (healthyB p) = 0 ∧
    bDot p p.Roff p.Koff (healthyB p) = 0 ∧
    Matrix.trace (jacobianAt p p.Roff p.Koff 0 (healthyB p)) < 0 ∧
    0 < Matrix.det (jacobianAt p p.Roff p.Koff 0 (healthyB p))

/-- Target 2: Exact BE bifurcation threshold equivalence (Eq. 13): `P_H < P⁺ ↔ κ_P < κ_P⁺`. -/
def TargetBEBifurcationThreshold : Prop :=
  ∀ p : ADParams, healthyP p < p.Pplus ↔ p.kappaP < kappaPPlus p

/-- Target 3: Strict therapeutic enlargement of the healthy permeability window `κ_P⁺`
under topical antibiotics (`Ā`) and emollients (`Ē`, whenever `K_off > 0`). -/
def TargetTreatmentShiftMonotonicity : Prop :=
  (∀ (p : ADParams) (A1 A2 : ℝ) (h1 : 0 ≤ A1) (h2 : 0 ≤ A2),
    A1 < A2 →
    kappaPPlus { p with Abar := A1, h_Abar := h1 } <
      kappaPPlus { p with Abar := A2, h_Abar := h2 }) ∧
  (∀ (p : ADParams) (E1 E2 : ℝ) (h1 : 0 ≤ E1) (h2 : 0 ≤ E2),
    0 < p.Koff → E1 < E2 →
    healthyB { p with Ebar := E1, h_Ebar := h1 } <
      healthyB { p with Ebar := E2, h_Ebar := h2 } ∧
    kappaPPlus { p with Ebar := E1, h_Ebar := h1 } <
      kappaPPlus { p with Ebar := E2, h_Ebar := h2 })

/-- Target 4: Exact stability characterization of the unhealthy equilibrium Jacobian `J_U` (Eq. 10)
without neglecting `B_U`: trace is always strictly negative, and `det(J_U) > 0` iff the diagonal
damping product strictly exceeds the barrier–kallikrein destabilizing feedback product. -/
def TargetUnhealthyJacobianExact : Prop :=
  ∀ (p : ADParams) (BU KU : ℝ),
    0 < BU → 0 < KU →
    Matrix.trace (jacobianAt p p.Ron KU p.mon BU) < 0 ∧
    (0 < Matrix.det (jacobianAt p p.Ron KU p.mon BU) ↔
      (p.Penv * p.kappaP * p.gammaB / (1 + p.gammaB * BU) ^ 2) * (p.deltaB * p.mon * BU) <
        effClearance p p.Ron * (effKappaB p p.Ron + p.deltaB * KU))

/-- Non-vacuity witness using the nominal Table 2 parameter values of Tanaka et al. (2018). -/
theorem nonvacuous : ∃ p : ADParams, 0 < p.Koff ∧ p.kappaP < kappaPPlus p := by
  refine ⟨{
    Penv := 95, gammaB := 1, kappaP := 3 / 5, alphaI := 1 / 4, deltaP := 1,
    kappaB := 1 / 2, gammaR := 10, deltaB := 1 / 10, gammaG := 1,
    Pplus := 40, Pminus := 133 / 5, Roff := 0, Ron := 167 / 10, Gstar := 0,
    Koff := 1, mon := 9 / 20, betaon := 671 / 100,
    Abar := 0, Ebar := 0, Cbar := 0, beta1 := 0, beta2 := 0, beta3 := 0
    h_Penv := by norm_num
    h_gammaB := by norm_num
    h_kappaP := by norm_num
    h_alphaI := by norm_num
    h_deltaP := by norm_num
    h_kappaB := by norm_num
    h_gammaR := by norm_num
    h_deltaB := by norm_num
    h_gammaG := by norm_num
    h_Pminus := by norm_num
    h_Pord := by norm_num
    h_Roff := by norm_num
    h_Ron := by norm_num
    h_Gstar := by norm_num
    h_Koff := by norm_num
    h_mon := by norm_num
    h_Abar := by norm_num
    h_Ebar := by norm_num
    h_Cbar := by norm_num
    h_beta1 := by norm_num
    h_beta2 := by norm_num
    h_beta3 := by norm_num
  }, by norm_num, ?_⟩
  unfold kappaPPlus healthyB effKappaB effClearance c1 c2 c3
  norm_num

end BioProblems.Statements.AtopicDermatitisBifurcation
