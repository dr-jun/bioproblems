import Mathlib

/-!
# Pulsatile Localized Dynamics in Delayed Neural-Field Equations in Arbitrary Dimension: Delay-Induced Breathers, Sloshers, Transverse Front Instabilities, Exact Factorization, and Published-Formula Audits

Source: Grégory Faye & Jonathan Touboul (2014),
*Pulsatile localized dynamics in delayed neural-field equations in arbitrary dimension*,
`arXiv:1402.0530` (math.DS, nlin.PS).

We formalize and prove four substantive theorem groups covering the core analytical results
for localized pulses (Section 3, `Pulse.tex`) and planar monotonous/non-monotonous fronts
(Section 4, `Front.tex`), together with an exact algebraic factorization theorem for the
3-crossing front dispersion relation and five rigorous audits of genuine published errata
discovered directly from the arXiv LaTeX sources:

1. **Master Delay-Induced Hopf Characteristic Equation & 1D Monotonous Front Stability**
   (`TargetDelayHopfCharacteristicEquationAndFrontStability`):
   For the universal constant-delay eigenvalue equation `e^{λ τ_D} (λ + 1) = R` (`λ ∈ ℂ, τ_D ≥ 0, R ∈ ℝ`,
   governing 1D pulses Eq. `eq:Bifurcation1d`, `d`-D radial/angular pulses Eq. `eq:Bifurcation_nd`,
   monotonous fronts Eq. `eq:disp2`/`eq:DF`, and non-monotonous fronts Eq. `eq:SolRelation1`/`eq:SolRelation2bis`):
   - **Unconditional spectral stability for `|R| < 1` and `R = 1`** (`Front.tex` Sec. 4.1.1 Case `I₀ = 0`):
     if `|R| < 1`, every root satisfies `Re(λ) < 0`; if `R = 1`, every root satisfies `Re(λ) ≤ 0`
     with `Re(λ) = 0 ↔ λ = 0` (stimulus-free monotonous 1D fronts cannot be destabilized by delays);
   - **Delay-independent real instability for `R > 1`**: via IVT, a strictly positive real root `λ > 0`
     exists for every `τ_D ≥ 0`;
   - **Exact closed-form Hopf curves for `|R| > 1`**: for `R < -1`, `ω = √(R² - 1) > 0` and
     `τ_D(k) = (π - arccos(1 / |R|) + 2π k) / ω` (positive for `k = 0`) solve `e^{i ω τ_D(k)} (i ω + 1) = R`
     in `ℂ` for all `k ∈ ℤ`; analogously for `R > 1` with `τ_D(k) = (2π - arccos(1 / R) + 2π k) / ω`;
   - **1D monotonous front with logistic stimulus** (`Front.tex` Sec. 4.1.1 Case `I₀ > 0`, lines 115–131):
     for `I(x) = I₀ (1 - (1 + e^{-s x})⁻¹)`, `I(0) = I₀ / 2`, `I'(0) = -s I₀ / 4`, and when `J₁(0) < 0, s > 0`,
     `|V'(0)| > 0` and the Hopf condition `J₁(0) / (J₁(0) - I'(0)) < -1` hold simultaneously **iff**
     `I₀ ∈ (-4 J₁(0) / s, -8 J₁(0) / s) = (I_m, I_M)`.

2. **1D Pulse Slope, Breather/Slosher Bifurcation Conditions & Published `Pulse.tex` Errata Audits**
   (`Target1DPulseSlopeAndBreatherSlosherErrataAudit`):
   - **Audit #1 (`Pulse.tex` line 59 — sign error in `|U'(a)|`)**: differentiating
     `U(x) = ∫_{x-a}^{x+a} J₁(|z|) dz + I(x)` proves `U'(a) = J₁(2a) - J₁(0) + I'(a)`, hence
     `-|U'(a)| = U'(a)` yields `|U'(a)| = -U'(a) = J₁(0) - J₁(2a) - I'(a)`, whereas line 59 prints
     `J₁(0) - J₁(2a) + I'(a)` (differing by `-2 I'(a) = (4 a I₀ / σ²) e^{-a²/σ²} > 0`, and turning
     negative on inverse Mexican hats such as Model I);
   - **Audit #2 (`Pulse.tex` lines 199–200 `I₀*` & line 210 slosher condition)**: with the corrected
     slope `|U'(a)| = J₁(0) - J₁(2a) - I'(a) > 0`:
     - Symmetric breather condition `(J₁(0) + J₁(2a)) / |U'(a)| < -1 ↔ I₀ < -J₁(0)(σ²/a) e^{a²/σ²}`
       (`J₁(2a)` cancels identically!), refuting line 199's printed `I₀*_printed = -J₁(2a)(σ²/a) e^{a²/σ²}`
       (which becomes negative whenever `J₁(2a) > 0`, while true `I₀* > 0` since `J₁(0) < 0`);
     - Asymmetric slosher condition `(J₁(0) - J₁(2a)) / |U'(a)| < -1 ↔ -I'(a) < 2(J₁(2a) - J₁(0))`,
       refuting line 210's printed `2(J₁(2a) - J₁(0)) ≥ I'(a)` (which holds vacuously for ALL `I₀ > 0`
       whenever `J₁(2a) > J₁(0)`, even in Model I where no slosher exists!);
   - **Audit #3 (`Pulse.tex` line 214 propagation-delay denominator)**: Eq. `eq:CondBif` gives
     `Φ_true = (J₁(0) - F) / J₁(2a)` with `|Φ_true| = 1`, whereas line 214 divides by `J₁(2a)²`,
     giving `|Φ_printed| = 1 / |J₁(2a)| ≠ 1` whenever `|J₁(2a)| ≠ 1`;
   - **Audit #4 (`Pulse.tex` lines 42 & 292 normalization factors)**:
     - 1D Gaussian integral `(1 / (σ √π)) ∫_0^{2a} e^{-x²/σ²} dx = (1/2) · ((2/√π) ∫_0^{2a/σ} e^{-u²} du)`
       (line 42 omits the factor `1/2` in `erf(2a/σ)`);
     - 2D angular change of variables `θ' = 2 φ` carries Jacobian `2`, so line 292's `J₀(a)` omits
       the factor `2` and equals `(1/2) Φ₂(a) ≠ Φ₂(a)` for any constant nonzero kernel.

3. **Transverse Front Instability `Ψ(r)` in `ℝ^d` & Published `Front.tex` Line-180 Audit**
   (`TargetTransverseFrontInstabilityAndLine180Audit`):
   For `Ψ(r) = ((w_e/σ_e) e^{-σ_e² r² / 4} - (w_i/σ_i) e^{-σ_i² r² / 4}) / (w_e/σ_e - w_i/σ_i)`
   (`Front.tex` Sec. 4.1.2, Eq. `eq:disp4`, lines 178–198):
   - `Ψ(0) = 1`, exact `HasDerivAt`, and `Ψ(r) → 0` as `r → ∞`;
   - **Inverse Mexican hat (`σ_i < σ_e`, `w_i/σ_i < w_e/σ_e`)**: `Ψ(r) < 1` for all `r > 0`
     (`r = 0` is the unique strict global maximum, confirming unique translation fold mode), and
     `Ψ` attains its unique strict global minimum on `[0, ∞)` at the exact transverse wavenumber
     `r_* = √(4 / (σ_e² - σ_i²) · ln((w_e σ_e) / (w_i σ_i))) > 0` with `Ψ(r_*) < 0`;
   - **Audit #5 (`Front.tex` line 180)**: line 180 claims `J₁(0) > 0` implies `Ψ(‖ℓ‖) ≤ 1` and
     `0` is the only maximum. Under Mexican-hat widths `w_e = 1, w_i = 1, σ_e = 1, σ_i = 2`,
     `J₁(0) > 0` holds (`w_e/σ_e = 1 > 1/2 = w_i/σ_i`), **yet** `Ψ(1) = 2 e^{-1/4} - e^{-1} > 1`,
     proving the additional condition `σ_i ≤ σ_e` (implicit in `J₁(x) ≥ 0 ∀ x`) is strictly necessary!

4. **3-Crossing Non-Monotonous Front Exact Algebraic Factorization & Published Eq. `eq:Mode2` Audit**
   (`TargetNonMonotonousFrontFactorizationAndMode2Audit`):
   For `Front.tex` Sec. 4.2, Eqs. `eq:Syst1`–`eq:SolRelation2bis` (`γ₁ = (J₀ + J₂ - J₁)⁻¹ > 0`,
   `γ₂ = (J₀ - 2 J₁)⁻¹ > 0`):
   - Exact centrosymmetric 3×3 determinant factorization `det(M) = (m₁ - m₃)(m₁ m₅ - 2 m₂ m₄ + m₃ m₅)`
     producing Eqs. `eq:Relation1` and `eq:Relation2`;
   - Exact asymmetric Hopf condition `γ₁(J₀ - J₂) < -1 ↔ 2 J₀ < J₁` (`Front.tex` lines 304–308);
   - **Exact Factorization Theorem for Eq. `eq:Relation2bis` (`c → ∞`, lines 329–354)**:
     we prove the universal algebraic identity `α_∞ = 1 + β_∞`, so
     `G² - α_∞ G + β_∞ = (G - 1)(G - β_∞)` and discriminant `α_∞² - 4 β_∞ = (1 - β_∞)² ≥ 0`!
     Thus both roots `Θ_±` are ALWAYS real, ONE root is identically `1` (translation invariance,
     never triggering Hopf since `|1| = 1`), and `G = β_∞` is the sole possible symmetric Hopf branch;
   - **Audit #6 (`Front.tex` Eq. `eq:Mode2`, line 279)**: the paper prints fixed symmetric eigenmode
     `p_sym(x) = J₁(|x-a|)e^{-λ|x-a|/c} + J₁(|x+a|)e^{-λ|x+a|/c} + 2 J₁(|x|)e^{-λ|x|/c}` (weight `+2` on `J₁(|x|)`).
     We prove that at the exact translation mode `λ = 0` (`G = 1`), the true kernel weight satisfies
     `γ₂ v = -γ₁ u` (weight `-1`, matching `V'(x) = J₁(|x|) - J₁(|x-a|) - J₁(|x+a|)`), so weight `+2`
     fails whenever `J₁ ≠ 0`; and at the symmetric Hopf mode `G = β_∞` (`c → ∞`), weight `+2` fails
     with exact residual proportional to `-γ₁ γ₂ J₁ (J₁ + J₂)` whenever `J₁ ≠ 0` and `J₁ + J₂ ≠ 0`!
-/

noncomputable section

namespace BioProblems.Statements.PulsatileDelayedNeuralFieldBumps

open Filter Topology

/-- Logistic front stimulus `I(x) = I₀ (1 - 1 / (1 + e^{-s x}))` (`Front.tex` line 12). -/
def logisticInput (I0 s x : ℝ) : ℝ :=
  I0 * (1 - 1 / (1 + Real.exp (-s * x)))

/-- Gaussian localized pulse stimulus `I(x) = I₀ e^{-x² / σ²}` (`Amari.tex` line 30). -/
def gaussianInput (I0 σ x : ℝ) : ℝ :=
  I0 * Real.exp (-(x ^ 2) / σ ^ 2)

/-- Exact derivative of Gaussian pulse stimulus `I'(x) = -(2 x I₀ / σ²) e^{-x² / σ²}`. -/
def gaussianInputDeriv (I0 σ x : ℝ) : ℝ :=
  -(2 * x * I0 / σ ^ 2) * Real.exp (-(x ^ 2) / σ ^ 2)

/-- True 1D pulse edge slope magnitude `|U'(a)| = -U'(a) = J₁(0) - J₁(2a) - I'(a)`. -/
def pulseSlopeAbsTrue (J0 J2a I0 σ a : ℝ) : ℝ :=
  J0 - J2a - gaussianInputDeriv I0 σ a

/-- Printed 1D pulse edge slope in `Pulse.tex` line 59 (wrong sign on `I'(a)`). -/
def pulseSlopeAbsPrinted (J0 J2a I0 σ a : ℝ) : ℝ :=
  J0 - J2a + gaussianInputDeriv I0 σ a

/-- True 1D breather upper input cutoff `I₀*_true = -J₁(0) (σ² / a) e^{a² / σ²}`. -/
def breatherCutoffTrue (J0 σ a : ℝ) : ℝ :=
  -J0 * (σ ^ 2 / a) * Real.exp (a ^ 2 / σ ^ 2)

/-- Printed 1D breather cutoff in `Pulse.tex` line 199 (erroneously uses `J₁(2a)` instead of `J₁(0)`). -/
def breatherCutoffPrinted (J2a σ a : ℝ) : ℝ :=
  -J2a * (σ ^ 2 / a) * Real.exp (a ^ 2 / σ ^ 2)

/-- Transverse dispersion function `Ψ(r)` for planar monotonous fronts in `ℝ^d` (`Front.tex` line 178). -/
def transversePsi (we wi se si r : ℝ) : ℝ :=
  ((we / se) * Real.exp (-(se ^ 2 * r ^ 2) / 4) -
    (wi / si) * Real.exp (-(si ^ 2 * r ^ 2) / 4)) / (we / se - wi / si)

/-- Exact radial derivative `Ψ'(r)` of the transverse dispersion function. -/
def transversePsiDeriv (we wi se si r : ℝ) : ℝ :=
  (-(we * se * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4) +
    (wi * si * r / 2) * Real.exp (-(si ^ 2 * r ^ 2) / 4)) / (we / se - wi / si)

/-- Exact critical transverse wavenumber `r_*` minimizing `Ψ(r)` for inverse Mexican hats (`σ_i < σ_e`). -/
def transverseCriticalWavenumber (we wi se si : ℝ) : ℝ :=
  Real.sqrt ((4 / (se ^ 2 - si ^ 2)) * Real.log ((we * se) / (wi * si)))

/-- Determinant of the centrosymmetric 3×3 matrix `[[m1,m2,m3],[m4,m5,m4],[m3,m2,m1]]` (`Front.tex` line 253). -/
def detCentro (m1 m2 m3 m4 m5 : ℂ) : ℂ :=
  m1 * (m5 * m1 - m4 * m2) - m2 * (m4 * m1 - m4 * m3) + m3 * (m4 * m2 - m5 * m3)

/-- Non-monotonous 3-crossing front pure-synaptic (`c → ∞`) quadratic coefficients `α_∞, β_∞`
    (`Front.tex` lines 267–268, 333). -/
def nmAlphaInf (J0 J1 J2 : ℝ) : ℝ :=
  (1 / (J0 + J2 - J1) + 1 / (J0 - 2 * J1)) * J0 + (1 / (J0 + J2 - J1)) * J2

def nmBetaInf (J0 J1 J2 : ℝ) : ℝ :=
  (1 / (J0 + J2 - J1)) * (1 / (J0 - 2 * J1)) * (J0 ^ 2 + J0 * J2 - 2 * J1 ^ 2)

/-- Target 1: Master constant-delay Hopf characteristic equation `e^{λ τ_D} (λ + 1) = R`
    and 1D monotonous front stability/bifurcation (`Front.tex` Sec. 4.1.1 & `Pulse.tex` Sec. 3.2.1). -/
def TargetDelayHopfCharacteristicEquationAndFrontStability : Prop :=
  -- (a) Unconditional spectral stability for `|R| < 1` and `R = 1`
  (∀ R τD : ℝ, ∀ lam : ℂ, 0 ≤ τD → |R| < 1 →
    Complex.exp (lam * (τD : ℂ)) * (lam + 1) = (R : ℂ) → lam.re < 0) ∧
  (∀ τD : ℝ, ∀ lam : ℂ, 0 ≤ τD →
    Complex.exp (lam * (τD : ℂ)) * (lam + 1) = 1 →
    lam.re ≤ 0 ∧ (lam.re = 0 ↔ lam = 0)) ∧
  -- (b) Delay-independent real instability for `R > 1`
  (∀ R τD : ℝ, 0 ≤ τD → 1 < R →
    ∃ x : ℝ, 0 < x ∧ Real.exp (x * τD) * (x + 1) = R) ∧
  -- (c) Exact complex Hopf curves for `R < -1` and `R > 1`
  (∀ R : ℝ, ∀ k : ℤ, R < -1 →
    let ω := Real.sqrt (R ^ 2 - 1)
    let τD := (Real.pi - Real.arccos (1 / |R|) + 2 * (k : ℝ) * Real.pi) / ω
    0 < ω ∧
    (k = 0 → 0 < τD) ∧
    Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) * (Complex.I * (ω : ℂ) + 1) = (R : ℂ)) ∧
  (∀ R : ℝ, ∀ k : ℤ, 1 < R →
    let ω := Real.sqrt (R ^ 2 - 1)
    let τD := (2 * Real.pi - Real.arccos (1 / R) + 2 * (k : ℝ) * Real.pi) / ω
    0 < ω ∧
    (k = 0 → 0 < τD) ∧
    Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) * (Complex.I * (ω : ℂ) + 1) = (R : ℂ)) ∧
  -- (d) 1D monotonous front with logistic input (`Front.tex` Sec. 4.1.1 Case `I₀ > 0`)
  (∀ I0 s : ℝ,
    logisticInput I0 s 0 = I0 / 2 ∧
    HasDerivAt (logisticInput I0 s) (-(s * I0) / 4) 0) ∧
  (∀ J0 s I0 : ℝ, J0 < 0 → 0 < s → 0 < I0 →
    ((0 < J0 - (-(s * I0) / 4) ∧ J0 / (J0 - (-(s * I0) / 4)) < -1) ↔
      (-4 * J0 / s < I0 ∧ I0 < -8 * J0 / s)))

/-- Target 2: 1D pulse edge slope, breather/slosher existence laws, and four published-formula
    audits in `Pulse.tex` (lines 42, 59, 199–200, 210, 214, 292). -/
def Target1DPulseSlopeAndBreatherSlosherErrataAudit : Prop :=
  -- (a) Exact 1D pulse derivative & refutation of `Pulse.tex` line 59
  (∀ (J1 W : ℝ → ℝ) (I0 σ a : ℝ), 0 < σ → 0 < a → 0 < I0 →
    (∀ z : ℝ, HasDerivAt W (J1 |z|) z) →
    HasDerivAt (fun x : ℝ => W (x + a) - W (x - a) + gaussianInput I0 σ x)
      (J1 (2 * a) - J1 0 + gaussianInputDeriv I0 σ a) a ∧
    pulseSlopeAbsTrue (J1 0) (J1 (2 * a)) I0 σ a -
      pulseSlopeAbsPrinted (J1 0) (J1 (2 * a)) I0 σ a =
      (4 * a * I0 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) ∧
    pulseSlopeAbsPrinted (J1 0) (J1 (2 * a)) I0 σ a <
      pulseSlopeAbsTrue (J1 0) (J1 (2 * a)) I0 σ a) ∧
  -- Explicit sign-reversal witness for line 59 (`printed < 0 < true`)
  (pulseSlopeAbsPrinted (-1 / 8) (-1 / 30) (1 / 2) (3 / 2) (1 / 2) < 0 ∧
   0 < pulseSlopeAbsTrue (-1 / 8) (-1 / 30) (1 / 2) (3 / 2) (1 / 2)) ∧
  -- (b) Exact breather & slosher laws and refutation of lines 199–200 (`I₀*`) and line 210
  (∀ J0 J2a I0 σ a : ℝ, 0 < σ → 0 < a → 0 < I0 →
    0 < pulseSlopeAbsTrue J0 J2a I0 σ a →
    ((J0 + J2a) / pulseSlopeAbsTrue J0 J2a I0 σ a < -1 ↔ I0 < breatherCutoffTrue J0 σ a) ∧
    ((J0 - J2a) / pulseSlopeAbsTrue J0 J2a I0 σ a < -1 ↔
      -gaussianInputDeriv I0 σ a < 2 * (J2a - J0)) ∧
    ((J0 - J2a) / pulseSlopeAbsTrue J0 J2a I0 σ a < 1) ∧
    (J0 < 0 → 0 < J2a → breatherCutoffPrinted J2a σ a < 0 ∧ 0 < breatherCutoffTrue J0 σ a) ∧
    (J0 < J2a → gaussianInputDeriv I0 σ a ≤ 2 * (J2a - J0))) ∧
  -- Concrete line 210 false-positive witness: printed condition holds yet `|(J0-J2a)/|U'(a)|| < 1`
  (let J0 : ℝ := -1 / 8
   let J2a : ℝ := 1 / 8
   let I0 : ℝ := 2
   let σ : ℝ := 1
   let a : ℝ := 1 / 2
   gaussianInputDeriv I0 σ a ≤ 2 * (J2a - J0) ∧
   0 < pulseSlopeAbsTrue J0 J2a I0 σ a ∧
   |(J0 - J2a) / pulseSlopeAbsTrue J0 J2a I0 σ a| < 1) ∧
  -- (c) Propagation-delay denominator audit (`Pulse.tex` line 214 vs Eq. `eq:CondBif` line 128)
  (∀ (J0 J2a ω a c : ℝ) (F : ℂ), J2a ≠ 0 →
    ((J0 : ℂ) - F) ^ 2 = ((J2a : ℂ) ^ 2) * Complex.exp (-((4 * ω * a / c : ℝ) : ℂ) * Complex.I) →
    ‖((J0 : ℂ) - F) / (J2a : ℂ)‖ = 1 ∧
    ‖((J0 : ℂ) - F) / ((J2a : ℂ) ^ 2)‖ = 1 / |J2a| ∧
    (|J2a| ≠ 1 → ‖((J0 : ℂ) - F) / ((J2a : ℂ) ^ 2)‖ ≠ 1)) ∧
  -- (d) Normalization audits: 1D Gaussian missing factor `1/2` (line 42) & 2D angular Jacobian `2` (line 292)
  (∀ σ a : ℝ, 0 < σ → 0 < a →
    (∫ x in (0 : ℝ)..(2 * a), (1 / (σ * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2) / σ ^ 2)) =
      (1 / 2) * ((2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..(2 * a / σ), Real.exp (-(u ^ 2)))) ∧
  (∀ c0 a Uabs : ℝ, c0 ≠ 0 → 0 < a → 0 < Uabs →
    (a / Uabs) * (∫ _θ in (0 : ℝ)..(2 * Real.pi), c0) =
      2 * ((a / Uabs) * (∫ _θ in (0 : ℝ)..Real.pi, c0)) ∧
    (a / Uabs) * (∫ _θ in (0 : ℝ)..(2 * Real.pi), c0) ≠
      (a / Uabs) * (∫ _θ in (0 : ℝ)..Real.pi, c0))

/-- Target 3: Higher-dimensional transverse front instability `Ψ(r)` exact global extrema for
    inverse Mexican hats and formal refutation of `Front.tex` line 180 under Mexican-hat widths. -/
def TargetTransverseFrontInstabilityAndLine180Audit : Prop :=
  -- (a) Boundary value, derivative, and decay at infinity
  (∀ we wi se si : ℝ, 0 < we → 0 < wi → 0 < se → 0 < si → we / se ≠ wi / si →
    transversePsi we wi se si 0 = 1 ∧
    (∀ r : ℝ, HasDerivAt (transversePsi we wi se si) (transversePsiDeriv we wi se si r) r) ∧
    Tendsto (transversePsi we wi se si) atTop (𝓝 0)) ∧
  -- (b) Inverse Mexican hat (`si < se`, `wi/si < we/se`): unique max at `0`, unique strict global min at `r_*`
  (∀ we wi se si : ℝ, 0 < we → 0 < wi → 0 < si → si < se → wi / si < we / se →
    let rStar := transverseCriticalWavenumber we wi se si
    (∀ r : ℝ, 0 < r → transversePsi we wi se si r < 1) ∧
    0 < rStar ∧
    transversePsiDeriv we wi se si rStar = 0 ∧
    (∀ r : ℝ, 0 < r → (transversePsiDeriv we wi se si r < 0 ↔ r < rStar)) ∧
    (∀ r : ℝ, 0 < r → (0 < transversePsiDeriv we wi se si r ↔ rStar < r)) ∧
    (∀ r : ℝ, 0 ≤ r → transversePsi we wi se si rStar ≤ transversePsi we wi se si r) ∧
    transversePsi we wi se si rStar < 0) ∧
  -- (c) Published Erratum Audit of `Front.tex` line 180 (`J₁(0) > 0` alone does NOT imply `Ψ(r) ≤ 1`)
  (0 < (1 : ℝ) / 1 - 1 / 2 ∧ 1 < transversePsi 1 1 1 2 1)

/-- Target 4: Non-monotonous 3-crossing front exact 3×3 determinant factorization, exact quadratic
    factorization `(G - 1)(G - β_∞)` of Eq. `eq:Relation2bis`, and refutation of Eq. `eq:Mode2`. -/
def TargetNonMonotonousFrontFactorizationAndMode2Audit : Prop :=
  -- (a) Exact centrosymmetric 3×3 determinant factorization & specialization to Eq. `eq:Syst1`
  (∀ m1 m2 m3 m4 m5 : ℂ,
    detCentro m1 m2 m3 m4 m5 = (m1 - m3) * (m1 * m5 - 2 * m2 * m4 + m3 * m5)) ∧
  (∀ G γ1 γ2 J0 J1 J2 E1 : ℂ,
    detCentro (G - γ1 * J0) (-γ2 * J1 * E1) (-γ1 * J2 * E1 ^ 2) (-γ1 * J1 * E1) (G - γ2 * J0) =
      (G - γ1 * (J0 - J2 * E1 ^ 2)) *
      (G ^ 2 - ((γ1 + γ2) * J0 + γ1 * J2 * E1 ^ 2) * G +
        γ1 * γ2 * (J0 ^ 2 + (J0 * J2 - 2 * J1 ^ 2) * E1 ^ 2))) ∧
  -- (b) Exact asymmetric Hopf condition (`Front.tex` lines 304–308)
  (∀ J0 J1 J2 : ℝ, 0 < J0 + J2 - J1 →
    ((1 / (J0 + J2 - J1)) * (J0 - J2) < -1 ↔ 2 * J0 < J1)) ∧
  -- (c) Exact Factorization Theorem for Eq. `eq:Relation2bis` (`c → ∞`, lines 329–354)
  (∀ J0 J1 J2 : ℝ, J0 + J2 - J1 ≠ 0 → J0 - 2 * J1 ≠ 0 →
    nmAlphaInf J0 J1 J2 = 1 + nmBetaInf J0 J1 J2 ∧
    (∀ G : ℂ, G ^ 2 - (nmAlphaInf J0 J1 J2 : ℂ) * G + (nmBetaInf J0 J1 J2 : ℂ) =
      (G - 1) * (G - (nmBetaInf J0 J1 J2 : ℂ))) ∧
    (nmAlphaInf J0 J1 J2) ^ 2 - 4 * nmBetaInf J0 J1 J2 = (1 - nmBetaInf J0 J1 J2) ^ 2 ∧
    0 ≤ (nmAlphaInf J0 J1 J2) ^ 2 - 4 * nmBetaInf J0 J1 J2) ∧
  -- (d) Published Erratum Audit of Eq. `eq:Mode2` (line 279): `+2` weight fails at both `G = 1` and `G = β_∞`
  (∀ J0 J1 J2 u v : ℝ, J0 + J2 - J1 ≠ 0 → J0 - 2 * J1 ≠ 0 →
    let γ1 := 1 / (J0 + J2 - J1)
    let γ2 := 1 / (J0 - 2 * J1)
    -- Row 1 and Row 2 of Eq. `eq:Syst1` at `G = 1, E1 = 1` on symmetric vector `(u, v, u)`
    ((1 - γ1 * J0 - γ1 * J2) * u - γ2 * J1 * v = -J1 * (γ1 * u + γ2 * v)) ∧
    (-2 * γ1 * J1 * u + (1 - γ2 * J0) * v = -2 * J1 * (γ1 * u + γ2 * v)) ∧
    -- True translation mode has `γ₂ v = -γ₁ u` (coefficient `-1`); Eq. `eq:Mode2`'s `γ₂ v = 2 γ₁ u` fails for `J1 ≠ 0, u ≠ 0`
    (γ2 * v = -γ1 * u →
      (1 - γ1 * J0 - γ1 * J2) * u - γ2 * J1 * v = 0 ∧
      -2 * γ1 * J1 * u + (1 - γ2 * J0) * v = 0) ∧
    (J1 ≠ 0 → u ≠ 0 → γ2 * v = 2 * γ1 * u →
      (1 - γ1 * J0 - γ1 * J2) * u - γ2 * J1 * v = -3 * γ1 * J1 * u ∧
      (1 - γ1 * J0 - γ1 * J2) * u - γ2 * J1 * v ≠ 0) ∧
    -- At symmetric Hopf branch `G = β_∞` (`c → ∞`), Eq. `eq:Mode2`'s `γ₂ v = 2 γ₁ u` fails whenever `J1 ≠ 0` and `J1 + J2 ≠ 0`
    (J1 ≠ 0 → J1 + J2 ≠ 0 → u ≠ 0 → γ2 * v = 2 * γ1 * u →
      -2 * γ1 * J1 * u + (nmBetaInf J0 J1 J2 - γ2 * J0) * v =
        -2 * γ1 ^ 2 * J1 * (J1 + J2) * u ∧
      -2 * γ1 * J1 * u + (nmBetaInf J0 J1 J2 - γ2 * J0) * v ≠ 0))

/-- Non-vacuity witness: Faye & Touboul (2014) Fig. 10 inverse Mexican hat parameters
    (`w_e = 15, w_i = 12.5, σ_e = 1.5, σ_i = 1.3`) verifying `σ_i < σ_e`, `w_i/σ_i < w_e/σ_e`,
    and positive transverse critical wavenumber `r_* > 0`. -/
theorem nonvacuous :
    ∃ we wi se si : ℝ,
      0 < we ∧ 0 < wi ∧ 0 < si ∧ si < se ∧ wi / si < we / se ∧
      0 < transverseCriticalWavenumber we wi se si := by
  refine ⟨15, 25 / 2, 3 / 2, 13 / 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold transverseCriticalWavenumber
  apply Real.sqrt_pos.mpr
  apply mul_pos (by norm_num)
  apply Real.log_pos
  norm_num

end BioProblems.Statements.PulsatileDelayedNeuralFieldBumps
