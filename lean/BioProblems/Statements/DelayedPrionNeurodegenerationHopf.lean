import Mathlib

/-!
# Delayed Stochastic & Deterministic Prion-Like Neurodegeneration, Hopf Bifurcation & Appendix D Audit

Source: Boregowda G, Sharif O, Gutierrez D III, Simmons A, Pujo-Menjouet L, Oraby T,
Lindstrom MR (2026), *Theory and simulations of delayed stochastic and deterministic models of
prion diseases*, Journal of Mathematical Biology 92(5):75 (`PMC13106245`, `PMID:42026378`,
DOI `10.1007/s00285-026-02390-6`).

This model describes prion-like misfolded protein spreading across brain connectome networks—
applicable to prion diseases, Alzheimer's disease (amyloid-β / tau), and Parkinson's disease
(α-synuclein)—coupled with delayed proteostatic feedback inhibiting monomer synthesis. We
formalize the core theorems (Eqs. 1–19, 39–48, Lemma 9, Theorem 10) and prove exact corrections
for two published errata (Appendix D Eq. D3 and Section 4.4 synthetic connectome matrix `ω`):

1. **QSS Nondimensionalization, Unique Endemic Toxic Equilibrium, Positivity Lyapunov Function &
   Extinction/Persistence Threshold** (`TargetEndemicEquilibriumLyapunovAndExtinctionThreshold`):
   Eliminating healthy monomer `X` via quasi-steady state `X_qss = A / ((1 + Y/Y_c)(γ Y + α))`
   and rescaling `U = Y / (A / β)`, `η = (A / β) / Y_c`, `ζ = α β / (γ A)` (Eqs. 1–5) yields the
   dimensionless drift `f(U) = U / ((1 + η U)(U + ζ)) - U`. For `η > 0, ζ > 0`:
   - When `ζ ≥ 1`, `f(U) < 0` for all `U > 0` (unique nonnegative steady state `U = 0`).
   - When `0 < ζ < 1`, there exists a unique positive equilibrium
     `U⁺ = (-(1 + η ζ) + √((1 + η ζ)² + 4 η (1 - ζ))) / (2 η) > 0` satisfying
     `(1 + η U⁺)(U⁺ + ζ) = 1`, with `f(U) > 0` on `(0, U⁺)` and `f(U) < 0` on `(U⁺, ∞)`.
   The positivity-preserving Lyapunov function `V(U) = U - 1 - log U` (Theorem 1, Eq. 18)
   satisfies `V(U) ≥ 0` (`V(U) = 0 ↔ U = 1`) and exact Itô generator upper bound
   `(1 - 1 / U) f(U) + σ² / 2 < 2 + σ² / 2` for all `U > 0`. The Itô log-drift
   `1 / ((1 + η U)(U + ζ)) - 1 - σ² / 2` is strictly bounded above by `1 / ζ - 1 - σ² / 2`,
   which flips sign at the exact Theorem 5 threshold `ζ = 1 / (1 + σ² / 2)` (Eqs. 47–48).
2. **Exact Linearization, Lemma 9 Criterion & Theorem 10 Delay-Induced Hopf Bifurcation**
   (`TargetLemma9AndTheorem10HopfBifurcation`):
   Linearizing the delayed model `f_del(U, U_τ) = U / ((1 + η U_τ)(U + ζ)) - U` around `(U⁺, U⁺)`
   gives exact `HasDerivAt` coefficients `B = -U⁺ (1 + η U⁺) < 0` and `C = -η U⁺ (ζ + U⁺) < 0`.
   Their squared difference admits the exact factorization
   `C² - B² = (U⁺)² (η ζ - 1) (η (ζ + U⁺) + (1 + η U⁺))`, proving **Lemma 9**:
   `0 < ζ ≤ 1 / η ↔ C² ≤ B²` (delay-independent stability) and `1 / η < ζ < 1 ↔ C² > B²`.
   For `1 / η < ζ < 1`, setting `ω = √(C² - B²) > 0` and `τ* = arccos(-B / C) / ω > 0`
   (**Theorem 10**) gives `π / 2 < ω τ* < π` and satisfies both characteristic equations
   `B = -C cos(ω τ*)` and `ω = -C sin(ω τ*)` (Eqs. 44–45), hence `tan(ω τ*) = ω / B`.
3. **Appendix D Partial-Fraction Erratum Correction & Brain Connectome Laplacian Audit**
   (`TargetAppendixDPartialFractionCorrectionAndConnectomeAudit`):
   For the scalar deterministic ODE `dU/dt = f(U)` (`0 < ζ < 1`) with roots `U⁺ > 0 > U⁻` of
   `η U² + (1 + η ζ) U + (ζ - 1) = 0`, the **true** partial-fraction coefficients of `1 / f(U)`
   are `C₁ = ζ / (1 - ζ) > 0`, `C₂ = -1 / (η U⁺ (U⁺ - U⁻)) < 0`, and
   `C₃ = 1 / (η U⁻ (U⁺ - U⁻)) < 0`, satisfying `C₁ + C₂ + C₃ = -1` identically and exact
   `HasDerivAt` derivative matching `1 / f(U)` for all `U > 0, U ≠ U⁺`. In contrast, the
   published **Appendix D (Eq. D3)** formulas omit `-η` from the denominators (`C₁_paper = -η C₁ < 0`
   and `C₂_paper = -η C₂ > 0`), inverting the signs of both `C₁` and `C₂` and breaking the
   antiderivative identity. Finally, we prove exact mass conservation and nonpositive Dirichlet
   dissipation for any symmetric graph-Laplacian connectome (Eq. 6), and explicitly audit the
   Section 4.4 printed `3 × 3` matrix `ω` whose rows 2 and 3 violate Eq. (6)
   (`0.1 + 0.5 = 0.6 ≠ 0.3`, `0.3 + 0.1 = 0.4 ≠ 0.7`).
-/

namespace BioProblems.Statements.DelayedPrionNeurodegenerationHopf

/-- Dimensionless delayed prion/toxic-protein drift `f_del(U, U_τ) = U / ((1 + η U_τ)(U + ζ)) - U`
(Eqs. 4, 39). -/
noncomputable def prionDelayDrift (η ζ U Uτ : ℝ) : ℝ :=
  U / ((1 + η * Uτ) * (U + ζ)) - U

/-- Nondelayed scalar drift `f(U) = f_del(U, U)` (Eq. 10). -/
noncomputable def prionDrift (η ζ U : ℝ) : ℝ :=
  prionDelayDrift η ζ U U

/-- Discriminant `Δ(η, ζ) = (1 + η ζ)² + 4 η (1 - ζ)` of the endemic quadratic
`η U² + (1 + η ζ) U + (ζ - 1) = 0`. -/
def quadDisc (η ζ : ℝ) : ℝ :=
  (1 + η * ζ) ^ 2 + 4 * η * (1 - ζ)

/-- Positive endemic toxic-protein equilibrium `U⁺(η, ζ)` (Eq. 35 / Appendix D). -/
noncomputable def uPlus (η ζ : ℝ) : ℝ :=
  (-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) / (2 * η)

/-- Negative companion root `U⁻(η, ζ)` (Appendix D). -/
noncomputable def uMinus (η ζ : ℝ) : ℝ :=
  (-(1 + η * ζ) - Real.sqrt (quadDisc η ζ)) / (2 * η)

/-- Positivity-preserving Lyapunov function `V(U) = U - 1 - log U` (Eq. 18). -/
noncomputable def lyapunovLog (U : ℝ) : ℝ :=
  U - 1 - Real.log U

/-- Linearization coefficients `B = ∂f_del/∂U|_{(U⁺, U⁺)}` and `C = ∂f_del/∂U_τ|_{(U⁺, U⁺)}`
(Eq. 41, Lemma 9). -/
noncomputable def coeffB (η ζ : ℝ) : ℝ :=
  let u := uPlus η ζ
  ζ / ((1 + η * u) * (ζ + u) ^ 2) - 1

noncomputable def coeffC (η ζ : ℝ) : ℝ :=
  let u := uPlus η ζ;
  -(u * η) / ((1 + η * u) ^ 2 * (u + ζ))

/-- Hopf angular frequency `ω = √(C² - B²)` and critical delay `τ* = arccos(-B / C) / ω`
(Theorem 10). -/
noncomputable def hopfOmega (η ζ : ℝ) : ℝ :=
  Real.sqrt ((coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2)

noncomputable def hopfTauStar (η ζ : ℝ) : ℝ :=
  Real.arccos (-(coeffB η ζ) / coeffC η ζ) / hopfOmega η ζ

/-- Corrected Appendix D partial-fraction coefficients `C₁, C₂, C₃` of `1 / f(U)`. -/
noncomputable def trueC1 (ζ : ℝ) : ℝ :=
  ζ / (1 - ζ)

noncomputable def trueC2 (η ζ : ℝ) : ℝ :=
  -1 / (η * uPlus η ζ * (uPlus η ζ - uMinus η ζ))

noncomputable def trueC3 (η ζ : ℝ) : ℝ :=
  1 / (η * uMinus η ζ * (uPlus η ζ - uMinus η ζ))

/-- Published (erroneous) Appendix D coefficients `C₁_paper, C₂_paper` (missing `-η` factor). -/
noncomputable def paperC1 (η ζ : ℝ) : ℝ :=
  ζ / (uPlus η ζ * uMinus η ζ)

noncomputable def paperC2 (η ζ : ℝ) : ℝ :=
  (1 + η * uPlus η ζ) * (uPlus η ζ + ζ) / (uPlus η ζ * (uPlus η ζ - uMinus η ζ))

/-- Exact implicit integral `F_true(U) = C₁ log U + C₂ log |U - U⁺| + C₃ log (U - U⁻)`. -/
noncomputable def exactImplicitF (η ζ U : ℝ) : ℝ :=
  trueC1 ζ * Real.log U + trueC2 η ζ * Real.log |U - uPlus η ζ| +
    trueC3 η ζ * Real.log (U - uMinus η ζ)

/-- Target 1: QSS nondimensionalization, unique positive endemic equilibrium for `0 < ζ < 1`,
Lyapunov positivity & Itô generator upper bound `2 + σ² / 2`, and Theorem 5 extinction /
persistence threshold `ζ ≷ 1 / (1 + σ² / 2)`. -/
def TargetEndemicEquilibriumLyapunovAndExtinctionThreshold : Prop :=
  (∀ (A Yc γ α β Y : ℝ), 0 < A → 0 < Yc → 0 < γ → 0 < α → 0 < β → 0 < Y →
    let Xqss := A / ((1 + Y / Yc) * (γ * Y + α))
    let Ybar := A / β
    let η := Ybar / Yc
    let ζ := α * β / (γ * A)
    let U := Y / Ybar
    A / (1 + Y / Yc) - γ * Xqss * Y - α * Xqss = 0 ∧
    (γ * Xqss * Y - β * Y) / (β * Ybar) = prionDrift η ζ U) ∧
  (∀ (η ζ : ℝ), 0 < η → 1 ≤ ζ → ∀ U : ℝ, 0 < U → prionDrift η ζ U < 0) ∧
  (∀ (η ζ : ℝ), 0 < η → 0 < ζ → ζ < 1 →
    0 < uPlus η ζ ∧
    (1 + η * uPlus η ζ) * (uPlus η ζ + ζ) = 1 ∧
    (∀ U : ℝ, 0 < U → (prionDrift η ζ U = 0 ↔ U = uPlus η ζ)) ∧
    (∀ U : ℝ, 0 < U → U < uPlus η ζ → 0 < prionDrift η ζ U) ∧
    (∀ U : ℝ, uPlus η ζ < U → prionDrift η ζ U < 0)) ∧
  (∀ (η ζ σ U : ℝ), 0 < η → 0 < ζ → 0 < U →
    0 ≤ lyapunovLog U ∧ (lyapunovLog U = 0 ↔ U = 1) ∧
    (1 - 1 / U) * prionDrift η ζ U + σ ^ 2 / 2 < 2 + σ ^ 2 / 2 ∧
    1 / ((1 + η * U) * (U + ζ)) - 1 - σ ^ 2 / 2 < 1 / ζ - 1 - σ ^ 2 / 2) ∧
  (∀ (ζ σ : ℝ), 0 < ζ →
    (1 / ζ - 1 - σ ^ 2 / 2 < 0 ↔ 1 / (1 + σ ^ 2 / 2) < ζ) ∧
    (0 < 1 / ζ - 1 - σ ^ 2 / 2 ↔ ζ < 1 / (1 + σ ^ 2 / 2)))

/-- Target 2: Exact `HasDerivAt` linearization `(B, C)` around `(U⁺, U⁺)`, exact Lemma 9
criterion `C² > B² ↔ 1 / η < ζ < 1`, and exact Theorem 10 Hopf critical delay `τ*` solving
Eqs. (44)–(45). -/
def TargetLemma9AndTheorem10HopfBifurcation : Prop :=
  (∀ (η ζ : ℝ), 0 < η → 0 < ζ → ζ < 1 →
    let u := uPlus η ζ
    HasDerivAt (fun x => prionDelayDrift η ζ x u) (coeffB η ζ) u ∧
    HasDerivAt (fun y => prionDelayDrift η ζ u y) (coeffC η ζ) u ∧
    coeffB η ζ = -(u * (1 + η * u)) ∧ coeffB η ζ < 0 ∧
    coeffC η ζ = -(η * u * (ζ + u)) ∧ coeffC η ζ < 0 ∧
    (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 =
      u ^ 2 * (η * ζ - 1) * (η * (ζ + u) + (1 + η * u)) ∧
    ((coeffC η ζ) ^ 2 ≤ (coeffB η ζ) ^ 2 ↔ ζ ≤ 1 / η) ∧
    ((coeffB η ζ) ^ 2 < (coeffC η ζ) ^ 2 ↔ 1 / η < ζ)) ∧
  (∀ (η ζ : ℝ), 0 < η → 1 / η < ζ → ζ < 1 →
    let B := coeffB η ζ
    let C := coeffC η ζ
    let ω := hopfOmega η ζ
    let τs := hopfTauStar η ζ
    0 < ω ∧ 0 < τs ∧ Real.pi / 2 < ω * τs ∧ ω * τs < Real.pi ∧
    B = -C * Real.cos (ω * τs) ∧
    ω = -C * Real.sin (ω * τs) ∧
    Real.tan (ω * τs) = ω / B)

/-- Target 3: Exact proof & correction of Appendix D (Eq. D3) partial-fraction coefficients
(`HasDerivAt exactImplicitF = 1 / prionDrift`), proof that published `paperC1`/`paperC2` have
inverted signs and miss `-η`, plus symmetric connectome graph-Laplacian conservation &
dissipation and Section 4.4 `ω` row-sum audit. -/
def TargetAppendixDPartialFractionCorrectionAndConnectomeAudit : Prop :=
  (∀ (η ζ : ℝ), 0 < η → 0 < ζ → ζ < 1 →
    uMinus η ζ < 0 ∧
    0 < trueC1 ζ ∧ trueC2 η ζ < 0 ∧ trueC3 η ζ < 0 ∧
    trueC1 ζ + trueC2 η ζ + trueC3 η ζ = -1 ∧
    paperC1 η ζ = -(η * trueC1 ζ) ∧ paperC1 η ζ < 0 ∧
    paperC2 η ζ = -(η * trueC2 η ζ) ∧ 0 < paperC2 η ζ ∧
    (∀ U : ℝ, 0 < U → U ≠ uPlus η ζ →
      HasDerivAt (exactImplicitF η ζ) (1 / prionDrift η ζ U) U)) ∧
  (∀ {N : ℕ} (w : Fin N → Fin N → ℝ) (U : Fin N → ℝ),
    (∀ i j, 0 ≤ w i j) → (∀ i j, w i j = w j i) →
    (∑ i : Fin N, ∑ j : Fin N, w i j * (U j - U i)) = 0 ∧
    (∑ i : Fin N, U i * ∑ j : Fin N, w i j * (U j - U i)) ≤ 0) ∧
  ((0.2 : ℝ) + 0.2 = 0.4 ∧ (0.1 : ℝ) + 0.5 ≠ 0.3 ∧ (0.3 : ℝ) + 0.1 ≠ 0.7)

/-- Non-vacuity witness using the paper's exact Hopf bifurcation benchmark (`η = 10`, `ζ = 21/100`,
Fig. 5a) plus the Appendix D sign-error witness (`η = 10`, `ζ = 1/5` where `trueC1 = 1/4 > 0`
versus `paperC1 = -5/2 < 0`). -/
theorem nonvacuous :
    let η : ℝ := 10
    let ζHopf : ℝ := 21 / 100
    let ζErr : ℝ := 1 / 5
    0 < η ∧ 1 / η < ζHopf ∧ ζHopf < 1 ∧
    0 < ζErr ∧ ζErr < 1 ∧
    trueC1 ζErr = 1 / 4 ∧
    -(η * trueC1 ζErr) = -(5 / 2) := by
  dsimp only
  unfold trueC1
  norm_num

end BioProblems.Statements.DelayedPrionNeurodegenerationHopf
