import Mathlib

/-!
# Data-Driven Alzheimer's Causal Biomarker ODE Cascade, Cognitive Blow-Up Audit & Sobol Eq. (12) Erratum

Source: Zheng H, Petrella JR, Doraiswamy PM, Lin G, Hao W (2022), *Data-driven causal model
discovery and personalized prediction in Alzheimer's disease*, npj Digital Medicine 5:137
(`PMC9458727`, `PMID:36076010`, DOI `10.1038/s41746-022-00632-7`).

We formalize three core mathematical results and two published analytical audits from Methods
Eqs. (4), (6), (11)–(13) and Table 1:

1. **Exact Biomarker Sigmoid–Quadratic ODE Equivalence, Closed-Form `Aβ` Logistic Solution &
   Triangular Jacobian Spectrum** (`TargetSigmoidODEAndAbetaLogisticCascade`):
   Every 4-parameter ADNI biomarker sigmoid `g(s) = a / (1 + exp(-b (s - c))) + d` (Eq. 4)
   satisfies an exact autonomous quadratic ODE `dg/ds = -(b d (a + d)/a) + (b (a + 2d)/a) g - (b/a) g^2`.
   In Eq. (6), setting `w_{A0} = 0`, `w_{A1} > 0`, `w_{A2} < 0` (Table 1) gives the exact logistic
   solution `Aβ(s) = K_A / (1 + (K_A / y_0 - 1) exp(-w_{A1}(s - s_0)))` with `K_A = -w_{A1}/w_{A2}`,
   strictly increasing and converging to `K_A` as `s → ∞`. Moreover, the 4×4 Jacobian of the
   `Aβ → τ → N → C` cascade is lower-triangular, so its characteristic polynomial factors cleanly
   into the four diagonal partial derivatives.
2. **Table 1 Cognitive-Decline Riccati Finite-Time Blow-Up vs. Saturation Audit**
   (`TargetTable1CognitiveRiccatiBlowupAudit`):
   For fixed neurodegeneration level `N > 0`, the cognitive-decline ODE
   `dC/ds = w_{C2} C^2 + (w_{C1} + w_{C5} N) C + (w_{C3} N + w_{C4} N^2)` behaves in two opposite
   regimes across Table 1's two calibrated cohorts:
   - In the **LMCI+AD** cohort (`w_{C2} = -0.067 < 0`), there is a unique positive asymptotically
     stable saturating equilibrium `C* > 0` with `f_C'(C*) < 0`.
   - In the **CN+LMCI+AD** cohort (`w_{C2} = +0.202 > 0`), at `N = 1` the quadratic discriminant is
     strictly negative (`Δ = (-0.017)^2 - 4(0.202)(0.029) = -0.023143 < 0`), so `dC/ds` is bounded
     strictly away from zero (`≥ 0.0286`), no real equilibrium exists, and the exact closed-form
     tangent Riccati solution escapes to `+∞` in finite Disease Progression Score `s`.
3. **Published Erratum in Eq. (12) Second-Order Sobol Sensitivity Index**
   (`TargetSobolSecondOrderErratumAudit`):
   Under independent parameters with Hoeffding–Sobol orthogonal variance decomposition
   `V = V_m + V_n + V_{m,n}^{int} + V_{rem} > 0`, the joint pair sensitivity is
   `S^{joint}_{m,n} = (V_m + V_n + V_{m,n}^{int}) / V = S_m + S_n + S^{int}_{m,n} ≤ 1` and the pure
   second-order interaction is `S^{int}_{m,n} = S^{joint}_{m,n} - S_m - S_n ≥ 0`. The paper's
   printed Eq. (12), `S^{Eq.12}_{(m,n)} = S_m + S_n + Var[E(y | w_m, w_n)] / Var(y)`, double-counts
   `S_m + S_n` (`+` instead of `-` for pure interaction), violating the Sobol upper bound `≤ 1`:
   for the purely additive model `y = w_1 + w_2` on uniform `{-1, +1}²`, exact `S_1 = S_2 = 1/2`,
   `S^{joint}_{1,2} = 1`, `S^{int}_{1,2} = 0`, whereas Eq. (12) yields `S^{Eq.12}_{(1,2)} = 2 > 1`.
-/

namespace BioProblems.Statements.AlzheimerCausalCascadeSobol

/-- Four-parameter ADNI biomarker sigmoid `g(s) = a / (1 + exp(-b (s - c))) + d` (Eq. 4). -/
noncomputable def adniSigmoid (a b c d s : ℝ) : ℝ :=
  a * (1 + Real.exp (-b * (s - c)))⁻¹ + d

/-- Closed-form logistic solution of `dAβ/ds = w_{A1} Aβ + w_{A2} Aβ^2` (`w_{A0} = 0`, Eq. 6)
with carrying capacity `K_A = -w_{A1} / w_{A2}` and initial condition `Aβ(s_0) = y_0`. -/
noncomputable def abetaLogistic (wA1 wA2 s0 y0 s : ℝ) : ℝ :=
  (-wA1 / wA2) / (1 + ((-wA1 / wA2) / y0 - 1) * Real.exp (-wA1 * (s - s0)))

/-- Characteristic determinant `det(λ I - J)` of a 4×4 lower-triangular cascade Jacobian `J`
with diagonal entries `(d0, d1, d2, d3)` and subdiagonal coupling entries `(e10, e21, e32)`. -/
def cascadeLowerTriMat (d0 d1 d2 d3 e10 e21 e32 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![d0, 0, 0, 0;
     e10, d1, 0, 0;
     0, e21, d2, 0;
     0, 0, e32, d3]

/-- Cognitive-decline quadratic RHS `f_C(C) = a C^2 + b C + c` at fixed neurodegeneration `N`,
where `a = w_{C2}`, `b = w_{C1} + w_{C5} N`, `c = w_{C3} N + w_{C4} N^2` (Eq. 6 with `w_{C0} = 0`). -/
def cogQuadRHS (a b c C : ℝ) : ℝ :=
  a * C ^ 2 + b * C + c

/-- Closed-form tangent Riccati solution of `dC/ds = a C^2 + b C + c` when `a > 0` and
`4 a c - b^2 > 0`, with `ω = √(4 a c - b^2) / 2` and phase center `s_star`. -/
noncomputable def riccatiTanSol (a b c sStar s : ℝ) : ℝ :=
  let ω := Real.sqrt (4 * a * c - b ^ 2) / 2;
  -b / (2 * a) + (ω / a) * Real.tan (ω * (s - sStar))

/-- Sobol sensitivity formulas (Eqs. 11–13) expressed via orthogonal ANOVA variance components
`V_m, V_n, V_int, V_rem ≥ 0` with `V = V_m + V_n + V_int + V_rem > 0`. -/
noncomputable def sobolFirst (Vm V : ℝ) : ℝ := Vm / V
noncomputable def sobolJoint (Vm Vn Vint V : ℝ) : ℝ := (Vm + Vn + Vint) / V
noncomputable def sobolPureInteraction (Vm Vn Vint V : ℝ) : ℝ :=
  sobolJoint Vm Vn Vint V - sobolFirst Vm V - sobolFirst Vn V
/-- Printed Eq. (12) of Zheng et al. (2022), which adds `S_m + S_n` onto the joint conditional
variance share `Var[E(y | w_m, w_n)] / Var(y)`. -/
noncomputable def sobolPaperEq12 (Vm Vn Vint V : ℝ) : ℝ :=
  sobolFirst Vm V + sobolFirst Vn V + sobolJoint Vm Vn Vint V
noncomputable def sobolTotal (VnotM V : ℝ) : ℝ := 1 - VnotM / V

/-- Target 1: Exact sigmoid-to-quadratic ODE identity (Eq. 4), closed-form logistic solution of
`dAβ/ds = w_{A1} Aβ + w_{A2} Aβ^2` (Eq. 6) with strict monotonicity and asymptotic saturation to
`-w_{A1}/w_{A2}`, and exact diagonal factorization of `det(λ I - J)` for the 4D causal cascade. -/
def TargetSigmoidODEAndAbetaLogisticCascade : Prop :=
  (∀ (a b c d s : ℝ), 0 < a →
    HasDerivAt (adniSigmoid a b c d)
      (-(b * d * (a + d) / a) + (b * (a + 2 * d) / a) * adniSigmoid a b c d s -
        (b / a) * (adniSigmoid a b c d s) ^ 2) s) ∧
  (∀ (wA1 wA2 s0 y0 : ℝ), 0 < wA1 → wA2 < 0 → 0 < y0 → y0 < -wA1 / wA2 →
    abetaLogistic wA1 wA2 s0 y0 s0 = y0 ∧
    (∀ s : ℝ,
      0 < abetaLogistic wA1 wA2 s0 y0 s ∧
      abetaLogistic wA1 wA2 s0 y0 s < -wA1 / wA2 ∧
      HasDerivAt (abetaLogistic wA1 wA2 s0 y0)
        (wA1 * abetaLogistic wA1 wA2 s0 y0 s + wA2 * (abetaLogistic wA1 wA2 s0 y0 s) ^ 2) s) ∧
    StrictMono (abetaLogistic wA1 wA2 s0 y0) ∧
    Filter.Tendsto (abetaLogistic wA1 wA2 s0 y0) Filter.atTop (nhds (-wA1 / wA2))) ∧
  (∀ (lam d0 d1 d2 d3 e10 e21 e32 : ℝ),
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - cascadeLowerTriMat d0 d1 d2 d3 e10 e21 e32) =
      (lam - d0) * (lam - d1) * (lam - d2) * (lam - d3))

/-- Target 2: Complete contrast of Table 1's two cognitive-decline regimes:
(1) When `a = w_{C2} < 0` and `c > 0` (LMCI+AD cohort), unique positive stable equilibrium `C* > 0`
with `f_C'(C*) < 0`;
(2) When `a = w_{C2} > 0` and `b^2 < 4 a c` (CN+LMCI+AD cohort at `N = 1`), `f_C(C) ≥ c - b^2/(4a) > 0`
globally (no real equilibrium), and the exact closed-form tangent Riccati solution solves
`dC/ds = a C^2 + b C + c` and blows up to `+∞` as `s → (s_* + π / (2 ω))^-`. -/
def TargetTable1CognitiveRiccatiBlowupAudit : Prop :=
  (∀ (a b c : ℝ), a < 0 → 0 < c →
    let Cstar := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    0 < Cstar ∧
    cogQuadRHS a b c Cstar = 0 ∧
    (∀ C : ℝ, 0 < C → cogQuadRHS a b c C = 0 → C = Cstar) ∧
    2 * a * Cstar + b < 0) ∧
  (∀ (a b c : ℝ), 0 < a → b ^ 2 < 4 * a * c →
    (∀ C : ℝ, 0 < c - b ^ 2 / (4 * a) ∧ c - b ^ 2 / (4 * a) ≤ cogQuadRHS a b c C) ∧
    (∀ (sStar s : ℝ),
      let ω := Real.sqrt (4 * a * c - b ^ 2) / 2;
      -(Real.pi / 2) < ω * (s - sStar) → ω * (s - sStar) < Real.pi / 2 →
      HasDerivAt (riccatiTanSol a b c sStar)
        (cogQuadRHS a b c (riccatiTanSol a b c sStar s)) s) ∧
    (∀ sStar : ℝ,
      let ω := Real.sqrt (4 * a * c - b ^ 2) / 2
      Filter.Tendsto (riccatiTanSol a b c sStar)
        (nhdsWithin (sStar + Real.pi / (2 * ω)) (Set.Iio (sStar + Real.pi / (2 * ω))))
        Filter.atTop))

/-- Target 3: Exact Hoeffding–Sobol ANOVA identities and proof of the published Eq. (12)
double-counting erratum (including the explicit additive counterexample `y = w_1 + w_2` giving
`S^{Eq.12}_{(1,2)} = 2 > 1` while `S^{joint}_{1,2} = 1` and `S^{int}_{1,2} = 0`). -/
def TargetSobolSecondOrderErratumAudit : Prop :=
  (∀ (Vm Vn Vint Vrem : ℝ), 0 ≤ Vm → 0 ≤ Vn → 0 ≤ Vint → 0 ≤ Vrem →
    let V := Vm + Vn + Vint + Vrem
    0 < V →
    0 ≤ sobolPureInteraction Vm Vn Vint V ∧
    sobolPureInteraction Vm Vn Vint V = Vint / V ∧
    sobolJoint Vm Vn Vint V = sobolFirst Vm V + sobolFirst Vn V + sobolPureInteraction Vm Vn Vint V ∧
    sobolJoint Vm Vn Vint V ≤ 1 ∧
    sobolTotal (Vn + Vrem) V = (Vm + Vint) / V ∧
    sobolFirst Vm V ≤ sobolTotal (Vn + Vrem) V ∧
    sobolTotal (Vn + Vrem) V ≤ 1 ∧
    sobolPaperEq12 Vm Vn Vint V =
      2 * (sobolFirst Vm V + sobolFirst Vn V) + sobolPureInteraction Vm Vn Vint V ∧
    (0 < Vm + Vn → sobolJoint Vm Vn Vint V < sobolPaperEq12 Vm Vn Vint V)) ∧
  (let Vm : ℝ := 1
   let Vn : ℝ := 1
   let Vint : ℝ := 0
   let Vrem : ℝ := 0
   let V := Vm + Vn + Vint + Vrem
   sobolFirst Vm V = 1 / 2 ∧
   sobolFirst Vn V = 1 / 2 ∧
   sobolJoint Vm Vn Vint V = 1 ∧
   sobolPureInteraction Vm Vn Vint V = 0 ∧
   sobolPaperEq12 Vm Vn Vint V = 2 ∧
   1 < sobolPaperEq12 Vm Vn Vint V)

/-- Non-vacuity witness using the exact Table 1 calibrated parameters of Zheng et al. (2022) for
both the CN+LMCI+AD cohort (`w_{A1}=0.917, w_{A2}=-0.873, w_{C2}=+0.202 > 0`, negative discriminant
at `N = 1`) and the LMCI+AD cohort (`w_{A1}=0.745, w_{A2}=-0.749, w_{C2}=-0.067 < 0`). -/
theorem nonvacuous :
    -- CN+LMCI+AD Table 1 Aβ parameters & initial condition y_0 = 6.35e-6
    (0 < (917 : ℝ) / 1000 ∧ (-(873 : ℝ) / 1000) < 0 ∧
     0 < (635 : ℝ) / 100000000 ∧ (635 : ℝ) / 100000000 < -((917 : ℝ) / 1000) / (-(873 : ℝ) / 1000)) ∧
    -- CN+LMCI+AD Table 1 C parameters at N = 1: a = 0.202 > 0, b = 0.159 - 0.176 = -0.017, c = 0.029
    (0 < (202 : ℝ) / 1000 ∧
     ((159 : ℝ) / 1000 - 176 / 1000) ^ 2 < 4 * ((202 : ℝ) / 1000) * ((10 : ℝ) / 1000 + 19 / 1000)) ∧
    -- LMCI+AD Table 1 C parameters at N = 1: a = -0.067 < 0, c = 0.011 > 0
    ((-(67 : ℝ) / 1000) < 0 ∧ 0 < (4 : ℝ) / 1000 + 7 / 1000) := by
  norm_num

end BioProblems.Statements.AlzheimerCausalCascadeSobol
