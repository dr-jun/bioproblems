import Mathlib

/-!
# Therapy Failure & Drug Resistance in GIST Liver Metastasis under Sequential TKI Therapy

Source: Cumsille P, Godoy M, Gerdtzen ZP, Conca C (2019), *Parameter estimation and mathematical
modeling for the quantitative description of therapy failure due to drug resistance in
gastrointestinal stromal tumor metastasis to the liver*, PLoS ONE 14(5):e0217332 (`PMC6542538`,
`PMID:31145737`, DOI `10.1371/journal.pone.0217332`).

We formalize the core mathematical structure of the 4-compartment GIST liver-metastasis ODE
system (Eqs. 1–10 and Table 2 variants) tracking sensitive cells `P₁`, first-line Imatinib-resistant
/ second-line Sunitinib-sensitive cells `P₂`, dual-resistant cells `P₃`, and normalized
vascularization / nutrient supply `M`:

1. **Hyperbolic-Tangent Hypoxia Switch & Exact Net-Growth Threshold**
   (`TargetTanhHypoxiaSwitchAndComplement`):
   The growth rate `μ(M) = μ_max (1 + tanh(R(M - M_hyp))) / 2` (Eq. 2) and death rate
   `δ(M) = δ_max (1 - tanh(R(M - M_hyp))) / 2` (Eq. 3) satisfy the exact complement identity
   `μ(M) / μ_max + δ(M) / δ_max = 1`, strict bounds `0 < μ(M) < μ_max` and `0 < δ(M) < δ_max`,
   exact `HasDerivAt` derivatives `μ'(M) > 0` and `δ'(M) < 0`, and a unique hypoxic-to-normoxic
   net-growth threshold `M_eq = M_hyp + (1 / (2 R)) log(δ_max / μ_max)` at which `μ(M) = δ(M)`,
   with exact equilibrium hypoxia fraction `δ(M_eq) / δ_max = μ_max / (μ_max + δ_max)`.
2. **Sequential TKI Clonal Selection & Exact Clonal-Ratio Conservation Laws**
   (`TargetSequentialTKIClonalInvariantsAndSelection`):
   Under first-line Imatinib (`χ₁ = 1, χ₂ = 0`, Eqs. 1, 4–6), `P₂` and `P₃` share the exact same
   specific growth rate `μ(M) - δ(M)`, yielding the exact clonal-ratio conservation law
   `d/dt (P₂ / P₃) = 0`, while `P₁ / P₂` decays strictly at rate `-δ₁ (α + M)` and no coexistence
   equilibrium with `P₁ > 0` and `P₂ + P₃ > 0` exists. Under second-line Sunitinib (`χ₁ = 0, χ₂ = 1`),
   `P₁` and `P₂` share specific growth rate `μ(M) - δ(M) - δ₂ (α + M)`, conserving `P₁ / P₂` while
   both `P₁ / P₃` and `P₂ / P₃` decay at rate `-δ₂ (α + M)`.
3. **Unique Dual-Resistant Equilibrium, Unconditional Hurwitz Stability & Table 2 Variant Audit**
   (`TargetDualResistantCarryingCapacityHurwitzAndVariantAudit`):
   Under second-line Sunitinib (`χ₁ = 0, χ₂ = 1`) with `M_eq > 0` and constant consumption `β > 0`
   (Variants 1–3, Eqs. 9–10), any nontrivial nonnegative equilibrium with `P₃ > 0` forces complete
   extinction of drug-sensitive clones `P₁ = P₂ = 0`, equilibrium vascularization `M = M_eq`, and
   the unique closed-form dual-resistant tumor carrying capacity
   `P₃* = (γ μ_max / ((μ_max + δ_max) β M_eq))³ ζ²`. The `2 × 2` Jacobian of the `(P₃, M)`
   dual-resistant subsystem at `(P₃*, M_eq)` has strictly negative trace `J₂₂ < 0` and strictly
   positive determinant `-J₁₂ J₂₁ > 0`, proving unconditional local asymptotic stability. Finally,
   we audit the published Table 2 vs. prose discrepancy for Variant 5 (`α = 0` in Table 2 vs.
   `α = 1` in prose below Table 2) by proving the exact qualitative boundary at `M = 0`
   (`δ_treat(0) = 0` iff `α = 0`, whereas `δ_treat(0) > 0` for `α = 1`), and verify the exact
   angiogenic sign boundary `ν ≤ 1` vs. `ν > 1` in Eq. (8).
-/

namespace BioProblems.Statements.GISTImatinibSunitinibResistance

/-- Positive parameters of the Cumsille et al. (2019) GIST metastasis model (Eqs. 1–10). -/
structure GISTParams where
  muMax : ℝ
  deltaMax : ℝ
  R : ℝ
  Mhyp : ℝ
  delta1 : ℝ
  delta2 : ℝ
  alpha : ℝ
  gamma : ℝ
  beta : ℝ
  zeta : ℝ

/-- Strict positivity admissibility predicate (with `alpha ≥ 0` allowing `α = 0` or `α = 1`). -/
def GISTParams.IsAdmissible (p : GISTParams) : Prop :=
  0 < p.muMax ∧ 0 < p.deltaMax ∧ 0 < p.R ∧
  0 < p.delta1 ∧ 0 < p.delta2 ∧ 0 ≤ p.alpha ∧
  0 < p.gamma ∧ 0 < p.beta ∧ 0 < p.zeta

/-- Nutrient-dependent proliferation rate `μ(M) = μ_max (1 + tanh(R(M - M_hyp))) / 2` (Eq. 2). -/
noncomputable def muRate (p : GISTParams) (M : ℝ) : ℝ :=
  p.muMax * (1 + Real.tanh (p.R * (M - p.Mhyp))) / 2

/-- Hypoxia-dependent death rate `δ(M) = δ_max (1 - tanh(R(M - M_hyp))) / 2` (Eq. 3). -/
noncomputable def deltaRate (p : GISTParams) (M : ℝ) : ℝ :=
  p.deltaMax * (1 - Real.tanh (p.R * (M - p.Mhyp))) / 2

/-- Unique hypoxic-to-normoxic net-growth balance point `M_eq = M_hyp + (1/(2R)) log(δ_max / μ_max)`. -/
noncomputable def mEq (p : GISTParams) : ℝ :=
  p.Mhyp + Real.log (p.deltaMax / p.muMax) / (2 * p.R)

/-- Derivative `μ'(M) = (μ_max R / 2) / cosh(R(M - M_hyp))²`. -/
noncomputable def muDeriv (p : GISTParams) (M : ℝ) : ℝ :=
  p.muMax * p.R / (2 * (Real.cosh (p.R * (M - p.Mhyp))) ^ 2)

/-- Derivative `δ'(M) = -(δ_max R / 2) / cosh(R(M - M_hyp))²`. -/
noncomputable def deltaDeriv (p : GISTParams) (M : ℝ) : ℝ :=
  -(p.deltaMax * p.R / (2 * (Real.cosh (p.R * (M - p.Mhyp))) ^ 2))

/-- Treatment-induced death rates `δᵢ^{treat}(M)` (Eqs. 4–6) under indicator values `χ₁, χ₂`. -/
def delta1Treat (p : GISTParams) (chi1 chi2 M : ℝ) : ℝ :=
  (p.delta1 * chi1 + p.delta2 * chi2) * (p.alpha + M)

def delta2Treat (p : GISTParams) (chi2 M : ℝ) : ℝ :=
  p.delta2 * chi2 * (p.alpha + M)

/-- Specific net growth rates of `P₁, P₂, P₃` (Eq. 1). -/
noncomputable def g1Rate (p : GISTParams) (chi1 chi2 M : ℝ) : ℝ :=
  muRate p M - deltaRate p M - delta1Treat p chi1 chi2 M

noncomputable def g2Rate (p : GISTParams) (chi2 M : ℝ) : ℝ :=
  muRate p M - deltaRate p M - delta2Treat p chi2 M

noncomputable def g3Rate (p : GISTParams) (M : ℝ) : ℝ :=
  muRate p M - deltaRate p M

/-- Vascularization ODE drift for the dual-resistant subsystem `(P₃, M)` under constant
consumption `β` (Eq. 10 with `P₁ = P₂ = 0`). -/
noncomputable def mDriftResistant (p : GISTParams) (P3 M : ℝ) : ℝ :=
  p.gamma * (deltaRate p M / p.deltaMax) * Real.rpow (p.zeta * P3) ((2 : ℝ) / 3) -
    p.beta * M * P3

/-- Closed-form unique dual-resistant carrying capacity `P₃*` at `M = M_eq`. -/
noncomputable def p3Star (p : GISTParams) : ℝ :=
  (p.gamma * p.muMax / ((p.muMax + p.deltaMax) * p.beta * mEq p)) ^ 3 * p.zeta ^ 2

/-- Angiogenic surface-source argument `{(1 - ν χ₂)(P₁ + P₂) + ζ P₃}` in Eq. (8). -/
def angioSourceArg (nu chi2 zeta P1 P2 P3 : ℝ) : ℝ :=
  (1 - nu * chi2) * (P1 + P2) + zeta * P3

/-- Target 1: Exact hyperbolic-tangent complement identity, bounds, derivatives, monotonicity,
and unique hypoxic-normoxic switching threshold `M_eq`. -/
def TargetTanhHypoxiaSwitchAndComplement : Prop :=
  (∀ (p : GISTParams), p.IsAdmissible → ∀ (M : ℝ),
    muRate p M / p.muMax + deltaRate p M / p.deltaMax = 1 ∧
    0 < muRate p M ∧ muRate p M < p.muMax ∧
    0 < deltaRate p M ∧ deltaRate p M < p.deltaMax ∧
    HasDerivAt (muRate p) (muDeriv p M) M ∧ 0 < muDeriv p M ∧
    HasDerivAt (deltaRate p) (deltaDeriv p M) M ∧ deltaDeriv p M < 0) ∧
  (∀ (p : GISTParams), p.IsAdmissible → ∀ (M1 M2 : ℝ), M1 < M2 →
    muRate p M1 < muRate p M2 ∧ deltaRate p M2 < deltaRate p M1) ∧
  (∀ (p : GISTParams), p.IsAdmissible → ∀ (M : ℝ),
    (g3Rate p M = 0 ↔ M = mEq p) ∧
    (0 < g3Rate p M ↔ mEq p < M) ∧
    (g3Rate p M < 0 ↔ M < mEq p)) ∧
  (∀ (p : GISTParams), p.IsAdmissible →
    deltaRate p (mEq p) / p.deltaMax = p.muMax / (p.muMax + p.deltaMax) ∧
    muRate p (mEq p) / p.muMax = p.deltaMax / (p.muMax + p.deltaMax))

/-- Target 2: Sequential TKI selection ordering, exact clonal-ratio conservation and clearance
laws (`P₂/P₃` conserved under Imatinib; `P₁/P₂` conserved under Sunitinib), and absence of
coexistence equilibrium with `P₁ > 0` and `P₂ + P₃ > 0` under Imatinib. -/
def TargetSequentialTKIClonalInvariantsAndSelection : Prop :=
  (∀ (p : GISTParams), p.IsAdmissible → ∀ (M : ℝ), 0 < p.alpha + M →
    g1Rate p 1 0 M < g2Rate p 0 M ∧ g2Rate p 0 M = g3Rate p M ∧
    g1Rate p 0 1 M = g2Rate p 1 M ∧ g2Rate p 1 M < g3Rate p M) ∧
  (∀ (p : GISTParams), p.IsAdmissible →
    ∀ (P1 P2 P3 M : ℝ → ℝ) (t : ℝ),
      P2 t ≠ 0 → P3 t ≠ 0 →
      HasDerivAt P1 (g1Rate p 1 0 (M t) * P1 t) t →
      HasDerivAt P2 (g2Rate p 0 (M t) * P2 t) t →
      HasDerivAt P3 (g3Rate p (M t) * P3 t) t →
      HasDerivAt (fun s => P2 s / P3 s) 0 t ∧
      HasDerivAt (fun s => P1 s / P2 s)
        (-(p.delta1 * (p.alpha + M t)) * (P1 t / P2 t)) t) ∧
  (∀ (p : GISTParams), p.IsAdmissible →
    ∀ (P1 P2 P3 M : ℝ → ℝ) (t : ℝ),
      P2 t ≠ 0 → P3 t ≠ 0 →
      HasDerivAt P1 (g1Rate p 0 1 (M t) * P1 t) t →
      HasDerivAt P2 (g2Rate p 1 (M t) * P2 t) t →
      HasDerivAt P3 (g3Rate p (M t) * P3 t) t →
      HasDerivAt (fun s => P1 s / P2 s) 0 t ∧
      HasDerivAt (fun s => P1 s / P3 s)
        (-(p.delta2 * (p.alpha + M t)) * (P1 t / P3 t)) t ∧
      HasDerivAt (fun s => P2 s / P3 s)
        (-(p.delta2 * (p.alpha + M t)) * (P2 t / P3 t)) t) ∧
  (∀ (p : GISTParams), p.IsAdmissible → ∀ (P1 P2 P3 M : ℝ),
    0 < P1 → 0 ≤ P2 → 0 ≤ P3 → 0 < P2 + P3 → 0 < p.alpha + M →
    g1Rate p 1 0 M * P1 = 0 →
    0 < g2Rate p 0 M * P2 + g3Rate p M * P3)

/-- Target 3: Exact closed-form dual-resistant carrying capacity `P₃*` under second-line
Sunitinib, unconditional Hurwitz stability (`tr(J) < 0 ∧ det(J) > 0`) of `(P₃*, M_eq)`,
Table 2 vs. prose Variant 5 basal-vasculature (`α = 0` vs. `α = 1`) audit, and angiogenic
sign-boundary audit on `ν`. -/
def TargetDualResistantCarryingCapacityHurwitzAndVariantAudit : Prop :=
  (∀ (p : GISTParams), p.IsAdmissible → 0 < mEq p →
    0 < p3Star p ∧
    (∀ (P1 P2 P3 M : ℝ), 0 ≤ P1 → 0 ≤ P2 → 0 < P3 → 0 < p.alpha + M →
      ((g1Rate p 0 1 M * P1 = 0 ∧ g2Rate p 1 M * P2 = 0 ∧
        g3Rate p M * P3 = 0 ∧ mDriftResistant p P3 M = 0) ↔
        (P1 = 0 ∧ P2 = 0 ∧ M = mEq p ∧ P3 = p3Star p)))) ∧
  (∀ (p : GISTParams), p.IsAdmissible → 0 < mEq p →
    let J12 := (muDeriv p (mEq p) - deltaDeriv p (mEq p)) * p3Star p
    let J21 := -(p.beta * mEq p / 3)
    let J22 := p.gamma * (deltaDeriv p (mEq p) / p.deltaMax) *
      Real.rpow (p.zeta * p3Star p) ((2 : ℝ) / 3) - p.beta * p3Star p
    HasDerivAt (fun x => g3Rate p (mEq p) * x) 0 (p3Star p) ∧
    HasDerivAt (fun m => g3Rate p m * p3Star p) J12 (mEq p) ∧
    HasDerivAt (fun x => mDriftResistant p x (mEq p)) J21 (p3Star p) ∧
    HasDerivAt (fun m => mDriftResistant p (p3Star p) m) J22 (mEq p) ∧
    J22 < 0 ∧ 0 < -(J12 * J21)) ∧
  (∀ (p : GISTParams), p.IsAdmissible →
    (delta1Treat p 1 0 0 = 0 ↔ p.alpha = 0) ∧
    (p.alpha = 1 → delta1Treat p 1 0 0 = p.delta1 ∧ 0 < delta1Treat p 1 0 0)) ∧
  (∀ (nu zeta P1 P2 : ℝ), 0 < zeta → 0 < P1 + P2 →
    angioSourceArg 1 1 zeta P1 P2 0 = 0 ∧
    (1 < nu → angioSourceArg nu 1 zeta P1 P2 0 < 0))

/-- Non-vacuity witness using representative GIST liver-metastasis parameters (`R = 5`,
`M_hyp = 1/2`, `μ_max = 1/10`, `δ_max = 1/10`, so `M_eq = M_hyp = 1/2 > 0`), comparing
Table 2 Variant 5 (`α = 0`) against Variant 4 (`α = 1`). -/
theorem nonvacuous :
    let pV5 : GISTParams := {
      muMax := 1 / 10
      deltaMax := 1 / 10
      R := 5
      Mhyp := 1 / 2
      delta1 := 2 / 10
      delta2 := 15 / 100
      alpha := 0
      gamma := 1 / 2
      beta := 1 / 10
      zeta := 1
    }
    let pV4 : GISTParams := { pV5 with alpha := 1 }
    pV5.IsAdmissible ∧ pV4.IsAdmissible ∧
    mEq pV5 = 1 / 2 ∧ 0 < mEq pV5 ∧
    delta1Treat pV5 1 0 0 = 0 ∧ 0 < delta1Treat pV4 1 0 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold GISTParams.IsAdmissible; norm_num
  · unfold GISTParams.IsAdmissible; norm_num
  · unfold mEq; norm_num
  · unfold mEq; norm_num
  · unfold delta1Treat; norm_num
  · unfold delta1Treat; norm_num

end BioProblems.Statements.GISTImatinibSunitinibResistance
