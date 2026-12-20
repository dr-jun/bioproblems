import Mathlib

/-!
# Anagen Homeostatic Stability and Slow-Recruitment Instability in Hair Follicle Stem Cell Regeneration

Source: Duran C, Barcenas M, Wang Q (2022), *Modeling of ionizing radiation induced hair follicle
regenerative dynamics*, Journal of Theoretical Biology 555:111283
(`DOI: 10.1016/j.jtbi.2022.111283`, `PMID:36181867`, `PMC10151310`).

We formalize the 4-compartment ODE Jacobian `J` at the anagen homeostatic steady state
`([ORS_q], [ORS_a], [Mx], [Apop]) = (E_q, C_ORS, E_Mx, 0)` with zero spontaneous apoptosis
(`s_2 = s_3 = 0`, Appendix D of Duran et al. 2022).

Our theorem sharpens Lemma 2 of Duran et al. (2022) — which only verified negative eigenvalues at a
single calibrated mouse dataset — into two universal analytical results:
1. **Exact Decoupling & Characteristic Polynomial**: `det(λ I - J) = (λ + d)(λ³ + c₂ λ² + c₁ λ + c₀)`
   is completely independent of all apoptosis feedback parameters `(α₂, p₂, α₃, p₃)`.
2. **Universal Routh-Hurwitz Stability Criterion**: Whenever quiescent-to-active ORS stem-cell
   recruitment matches or exceeds active ORS division (`h_ORS ≥ ν_ORS`), every Routh-Hurwitz
   invariant (`d > 0`, `c₂ > 0`, `c₁ > 0`, `c₀ > 0`, `c₂ c₁ > c₀`) holds strictly for ALL positive
   biological parameters.
3. **Slow-Recruitment Destabilization Counterexample**: Conversely, there exist biologically
   feasible parameter sets (`s₂ = s₃ = 0`, `p₁ ∈ (0, 1]`, `r ∈ (0, 1/2)`, `n₁ = 2`) with
   `h_ORS < ν_ORS` where `c₁ < 0` and `c₂ c₁ < c₀`, ruling out Hurwitz stability and showing that
   Lemma 2 of Duran et al. (2022) requires an explicit ORS recruitment-rate lower bound.
-/

namespace BioProblems.Statements.HairFollicleStemCellStability

/-- Positive biological parameters of the Duran–Barcenas–Wang (2022) anagen hair follicle ODE
at the zero-spontaneous-apoptosis homeostatic steady state `(E_q, C_ORS, E_Mx, 0)`. -/
structure HFParams where
  hORS : ℝ
  CORS : ℝ
  vORS : ℝ
  vMx : ℝ
  Eq : ℝ
  EMx : ℝ
  a1 : ℝ
  n1 : ℝ
  d : ℝ
  h_hORS : 0 < hORS
  h_CORS : 0 < CORS
  h_vORS : 0 < vORS
  h_vMx : 0 < vMx
  h_Eq : 0 < Eq
  h_EMx : 0 < EMx
  h_a1 : 0 < a1
  h_n1 : 0 < n1
  h_d : 0 < d
  /-- Feasibility of Eq. (11a): `p₁ = (1 + α₁ E_Mx^{n₁}) / (2 α₁ E_Mx^{n₁}) ≤ 1`. -/
  h_p1_feasible : 1 ≤ a1 * EMx ^ n1
  /-- Feasibility of Eq. (11b): `r = (1 - ν_ORS C_ORS / (ν_Mx E_Mx)) / 2 ≥ 0`. -/
  h_r_feasible : vORS * CORS ≤ vMx * EMx

/-- Hill denominator `1 + α₁ E_Mx^{n₁}` at homeostatic matrix cell density `E_Mx`. -/
noncomputable def hillDenom (p : HFParams) : ℝ :=
  1 + p.a1 * p.EMx ^ p.n1

/-- Quiescent-ORS depletion sensitivity `e = ν_ORS C_ORS / E_q = -E = F > 0`. -/
noncomputable def eRate (p : HFParams) : ℝ :=
  p.CORS * p.vORS / p.Eq

/-- Matrix-compartment net turnover rate `m = ν_ORS C_ORS / E_Mx = -ν_Mx (2r - 1) > 0`. -/
noncomputable def mRate (p : HFParams) : ℝ :=
  p.CORS * p.vORS / p.EMx

/-- Proliferation Hill sensitivity `B = n₁ ν_ORS C_ORS / (E_Mx (1 + α₁ E_Mx^{n₁})) > 0`. -/
noncomputable def bEntry (p : HFParams) : ℝ :=
  p.n1 * mRate p / hillDenom p

/-- Exact 4×4 Jacobian matrix `J` at `(E_q, C_ORS, E_Mx, 0)` (Appendix D, Duran et al. 2022). -/
noncomputable def jacobian (p : HFParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, p.hORS, 0, 0;
     -(eRate p), -p.hORS, bEntry p, 0;
     eRate p, p.vORS, -(bEntry p + mRate p), 0;
     0, 0, 0, -p.d]

/-- Cubic characteristic coefficients of the coupled `(ORS_q, ORS_a, Mx)` block:
`λ³ + c₂ λ² + c₁ λ + c₀`. -/
noncomputable def coeffC2 (p : HFParams) : ℝ :=
  p.hORS + mRate p + bEntry p

noncomputable def coeffC1 (p : HFParams) : ℝ :=
  p.hORS * eRate p + p.hORS * mRate p + bEntry p * (p.hORS - p.vORS)

noncomputable def coeffC0 (p : HFParams) : ℝ :=
  p.hORS * eRate p * mRate p

/-- Exact Routh-Hurwitz discriminant `Δ₂ = c₂ c₁ - c₀` for the 3×3 epithelial block. -/
noncomputable def routhDelta2 (p : HFParams) : ℝ :=
  coeffC2 p * coeffC1 p - coeffC0 p

/-- Target 1: Exact characteristic determinant factorization of the 4×4 homeostatic Jacobian. -/
def TargetCharPoly : Prop :=
  ∀ (p : HFParams) (lam : ℝ),
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jacobian p) =
      (lam + p.d) * (lam ^ 3 + coeffC2 p * lam ^ 2 + coeffC1 p * lam + coeffC0 p)

/-- Target 2: Universal Routh-Hurwitz stability whenever `h_ORS ≥ ν_ORS`. -/
def TargetUniversalStability : Prop :=
  ∀ (p : HFParams), p.vORS ≤ p.hORS →
    0 < p.d ∧ 0 < coeffC2 p ∧ 0 < coeffC1 p ∧ 0 < coeffC0 p ∧ 0 < routhDelta2 p

/-- Target 3: Exact necessary Hurwitz condition (`c₁ > 0` for any real cubic with strictly negative
root real parts) plus an explicit biologically feasible slow-recruitment destabilization witness
(`h_ORS < ν_ORS`, `s₂ = s₃ = 0`, `p₁ ≤ 1`, `r ∈ [0, 1/2]`) where `c₁ < 0` and `c₂ c₁ < c₀`. -/
def TargetSlowRecruitmentInstability : Prop :=
  (∀ r1 r2 r3 : ℝ, r1 < 0 → r2 < 0 → r3 < 0 → 0 < r1 * r2 + r2 * r3 + r3 * r1) ∧
  (∀ a b w : ℝ, a < 0 → b < 0 → 0 < 2 * a * b + b ^ 2 + w ^ 2) ∧
  ∃ p : HFParams, p.n1 = 2 ∧ p.hORS < p.vORS ∧ coeffC1 p < 0 ∧ routhDelta2 p < 0

/-- Non-vacuity witness: concrete positive biological parameter tuple satisfying all constraints
and the `h_ORS ≥ ν_ORS` stability hypothesis. -/
theorem nonvacuous : ∃ p : HFParams, p.vORS ≤ p.hORS := by
  refine ⟨{
    hORS := 2, CORS := 1, vORS := 1, vMx := 2, Eq := 10, EMx := 1, a1 := 1, n1 := 2, d := 2
    h_hORS := by norm_num
    h_CORS := by norm_num
    h_vORS := by norm_num
    h_vMx := by norm_num
    h_Eq := by norm_num
    h_EMx := by norm_num
    h_a1 := by norm_num
    h_n1 := by norm_num
    h_d := by norm_num
    h_p1_feasible := by norm_num
    h_r_feasible := by norm_num
  }, by norm_num⟩

/-- Recruitment discriminant at h, with e,m,B and division rate v fixed. -/
noncomputable def recruitment (e m B v h : ℝ) :=
  (h+m+B)*(h*(e+m+B)-B*v) - h*e*m

theorem nonvacuous_boundary : recruitment 1 1 1 2 1 = 2 := by norm_num [recruitment]

end BioProblems.Statements.HairFollicleStemCellStability
