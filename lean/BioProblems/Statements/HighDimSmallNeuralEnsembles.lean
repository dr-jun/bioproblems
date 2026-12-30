import Mathlib

/-!
# The Unreasonable Effectiveness of Small Neural Ensembles in High-Dimensional Brain

Formal specification for A. N. Gorban, V. A. Makarov, and I. Y. Tyukin (2019),
*Physics of Life Reviews* 29:55–88 (DOI: 10.1016/j.plrev.2018.09.005), arXiv:1809.07656.

Encodes five core mathematical pillars and audits four verbatim published errata anchored
to `GorbMkTyukinArXiv2018.tex`:
1. Fisher linear separability excluded-ball characterization (Eqs. (1)–(3), Prop. 1, Thm. 1,
   L387–L440), selective detection (Thm. 7, L878–L884), and verbatim audit of Theorem 8
   (L889–L898): missing inner target-detection ball `‖w‖ ≥ (α*ξ/(1-α))*ρ`, false interval
   `ξ < 1 - 1/(2*α)` yielding probability 0 for every `α ∈ (3/4, 1)` and `ξ ∈ ((1-α)/α, 1-1/(2*α))`,
   proof-sketch layer-thickness typo (`ξ/ρ` vs `ξ*ρ`), and corrected capacity condition.
2. Exponential stochastic separation capacity bounds in `𝔹_n` (Thm. 2 Eqs. (7)–(8), Cor. 1
   Eqs. (10)–(11), L543–L587), exact verification of the Introduction `n = 100, M = 2.7×10^6,
   r = 1/√2` benchmark (`p > 0.99`, L277–L280), finite-set Fisher separability implication, and
   exact isotropic Gaussian strong log-concavity constant `c = 1/8` (Eq. (14), Remark 1, L618–L640).
3. SMeared Absolute Continuity (SmAC) density-ratio sufficient condition (Def. 3, Prop. 2,
   Eqs. (15)–(17), Examples 1–3, L655–L710) and verbatim audit of Remark 2 (uniform cube in ball,
   L711–L719): `Γ(n/2+1) > Γ(n/2)` fails for `n = 1, 2`, Stirling simplification drops `√n` and
   violates the printed `≤` for all `n ≥ 2`, printed final RHS fails at `n = 1, 2`, and proof of
   the corrected universal Robbins-Stirling bound `< (1/√(πn)) * (√(πe/2))^n` for all `n ≥ 1`.
4. Cluster half-ball cap enclosure and exponential false-positive decay (Eqs. (25)–(26),
   L925–L936), orthonormal cluster average-weight margin `1/√k` (Eq. (27), L940–L945), and
   verbatim audit of the Gaussian tail Eq. (29) (L955–L958): printed `1/(2π)` misses a square root
   relative to `1/√(2π)` (off by `√(2π) > 2.5` everywhere; gives `1/(2√(2π)) < 1/4` instead of `1/2`
   at `z = 0`), together with the exact Mill's-ratio upper bound.
5. Modified Hebbian/Oja synaptic plasticity rule (Eqs. (21)–(22), (31), L861–L872, L977–L985)
   closed-form norm evolution in neuronal-response time `T_n.r.`, geodesic arc coefficient bounds
   with verbatim audit of L987–L989 (claim `a0, aBar ≤ 1` for `β < π` fails at obtuse angle
   `β = 2π/3` with `a0 = 2/√3 > 1`, but is rescued by acute angle `β ≤ π/2`), associative learning
   Conditions 1–3 (L994–L1011), and sharp transient false-positive elimination via Conditions 4'–5'
   with `γ = √((1 + ⟨w0, wBar⟩)/2)` (L1013–L1019).
-/

namespace BioProblems.HighDimSmallNeuralEnsembles

/-- Fisher linear discriminant inequality `(x, y) ≤ α * (x, x)` (Eq. (1), L387). -/
def fisherSeparable {n : ℕ} (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  inner ℝ x y ≤ α * inner ℝ x x

/-- Open excluded ball `{z | ‖z - y/(2α)‖ < ‖y‖/(2α)}` (Eq. (2), L411). -/
def excludedBall {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ‖z - (1 / (2 * α)) • y‖ < ‖y‖ / (2 * α)}

/-- Neural firing threshold `θ = α * (w, w) + (w, c)` (Eqs. (23)–(24), L881, L892). -/
noncomputable def neuronThreshold {n : ℕ} (α : ℝ) (c w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * inner ℝ w w + inner ℝ w c

/-- Selective detection `(w, x) > θ` by threshold neuron `(w, θ)` (L855, L881–L883). -/
def neuronDetects {n : ℕ} (α : ℝ) (c w x : EuclideanSpace ℝ (Fin n)) : Prop :=
  neuronThreshold α c w < inner ℝ w x

/-- Stimulus rejection `(w, x) ≤ θ` by threshold neuron `(w, θ)` (L855, L881–L883). -/
def neuronRejects {n : ℕ} (α : ℝ) (c w x : EuclideanSpace ℝ (Fin n)) : Prop :=
  inner ℝ w x ≤ neuronThreshold α c w

/-- Single-point separation probability lower bound in `𝔹_n` (Thm. 2 Eq. (7), L549). -/
noncomputable def ballSingleBound (n : ℕ) (M r : ℝ) : ℝ :=
  1 - r ^ n - (1 / 2 : ℝ) * (M - 1) * (Real.sqrt (1 - r ^ 2)) ^ n

/-- All-pairs separation probability lower bound in `𝔹_n` (Thm. 2 Eq. (8), L554). -/
noncomputable def ballAllPairsBound (n : ℕ) (M r : ℝ) : ℝ :=
  1 - M * r ^ n - (1 / 2 : ℝ) * M * (M - 1) * (Real.sqrt (1 - r ^ 2)) ^ n

/-- Corollary 1 all-pairs cardinality upper bound `(r/ρ)^n * (-1 + √(1 + 2ϑρ^n/r^(2n)))` (Eq. (11), L582). -/
noncomputable def ballAllPairsCap (n : ℕ) (r ϑ : ℝ) : ℝ :=
  let ρ := Real.sqrt (1 - r ^ 2)
  (r / ρ) ^ n * (-1 + Real.sqrt (1 + 2 * ϑ * ρ ^ n / r ^ (2 * n)))

/-- Negative log-density `g(x) = (n/2) log(2π) + (1/2) ‖x‖^2` of the isotropic standard Gaussian (L618, L639). -/
noncomputable def gaussianPotential {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Exact volume-to-cube density ratio `V_n(𝔹_n) / (√(4/n))^n` in Remark 2 (L715 LHS). -/
noncomputable def cubeVolRatioExact (n : ℕ) : ℝ :=
  (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)) / ((4 / (n : ℝ)) ^ ((n : ℝ) / 2))

/-- Intermediate `Γ(n/2)` expression printed in Remark 2 (L715 middle). -/
noncomputable def cubeGammaMidPrinted (n : ℕ) : ℝ :=
  ((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) / Real.Gamma ((n : ℝ) / 2)

/-- Stirling expression printed in Remark 2 (L715 third term). -/
noncomputable def cubeStirlingPrinted (n : ℕ) : ℝ :=
  ((Real.pi / 4) ^ ((n : ℝ) / 2) * (n : ℝ) ^ ((n : ℝ) / 2)) /
    (Real.sqrt (4 * Real.pi / (n : ℝ)) * ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2))

/-- Final upper bound printed in Remark 2 (L715 RHS): `(1/(2√π)) * (√(πe/2))^n`. -/
noncomputable def cubeBoundPrinted (n : ℕ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * (Real.sqrt (Real.pi * Real.exp 1 / 2)) ^ n

/-- Corrected exact Robbins-Stirling upper bound `(1/√(πn)) * (√(πe/2))^n` valid for all `n ≥ 1`. -/
noncomputable def cubeBoundCorrected (n : ℕ) : ℝ :=
  (1 / Real.sqrt (Real.pi * (n : ℝ))) * (Real.sqrt (Real.pi * Real.exp 1 / 2)) ^ n

/-- True standard normal upper tail `Φ(-z) = (1/√(2π)) ∫_z^∞ exp(-x^2/2) dx`. -/
noncomputable def stdNormalTail (z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2)

/-- Printed Eq. (29) integral (L956): `(1/(2π)) ∫_z^∞ exp(-x^2/2) dx`, missing the square root on `2π`. -/
noncomputable def printedNormalTailL956 (z : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2)

/-- Transient false-positive gap factor `γ = √((1 + (w0, wBar))/2)` (L1018). -/
noncomputable def arcGapGamma {n : ℕ} (w0 wBar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt ((1 + inner ℝ w0 wBar) / 2)

/-- Statement 1: Fisher excluded-ball equivalence (L387, L410–L412), Theorem 1 density-bounded
    union bound (L431–L440), selective rejection robustness with true layer thickness `ξ*ρ`
    (Thm. 7–8, L878–L896), exact target-detection robustness characterization
    `‖w‖ ≥ (α*ξ/(1-α))*ρ`, verbatim refutation of Theorem 8 (L889–L895) for every `α ∈ (3/4, 1)`
    and `ξ ∈ ((1-α)/α, 1-1/(2*α))` (0% detection probability across the entire ball), and
    corrected capacity bound. -/
def StatementFisherExcludedBallAndRobustSelectivityAudit : Prop :=
  (∀ (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)), 0 < α →
    (fisherSeparable α x y ↔ x ∉ excludedBall α y)) ∧
  (∀ (n : ℕ) (α b r C V ρm Ycard : ℝ),
    1 / 2 < α → 0 < r → 1 < b → b < 2 * r * α → 0 < C → 0 < V → 0 ≤ ρm → 0 ≤ Ycard →
    ρm < C / (r ^ n * V) → Ycard < b ^ n →
    ρm * (Ycard / (2 * α) ^ n * V) < C * (b / (2 * r * α)) ^ n) ∧
  (∀ (n : ℕ) (α ρ ξ : ℝ) (c xM1 xi : EuclideanSpace ℝ (Fin n)),
    1 / 2 < α → α < 1 → 0 < ρ → 0 < ξ →
    let w := xM1 - c
    (‖xi - c‖ / (2 * α) + ξ * ρ ≤ ‖w - (1 / (2 * α)) • (xi - c)‖ →
      ∀ w' : EuclideanSpace ℝ (Fin n), ‖w' - w‖ / ρ < ξ → neuronRejects α c w' xi) ∧
    ((∀ w' : EuclideanSpace ℝ (Fin n), ‖w' - w‖ / ρ < ξ → neuronDetects α c w' xM1) ↔
      (α * ξ / (1 - α)) * ρ ≤ ‖w‖)) ∧
  (∀ (n : ℕ) (α ρ ξ : ℝ) (c xM1 : EuclideanSpace ℝ (Fin n)),
    3 / 4 < α → α < 1 → 0 < ρ → (1 - α) / α < ξ → ξ < 1 - 1 / (2 * α) →
    ‖xM1 - c‖ ≤ ρ →
    (0 < ξ ∧ ξ < 1 - 1 / (2 * α)) ∧
    ∃ w' : EuclideanSpace ℝ (Fin n), ‖w' - (xM1 - c)‖ / ρ < ξ ∧ ¬ neuronDetects α c w' xM1) ∧
  (∀ (n : ℕ) (α ξ M ψ : ℝ),
    1 / 2 < α → α < 1 → 0 < ξ → ξ < min (1 - 1 / (2 * α)) ((1 - α) / α) →
    0 ≤ M → 0 < ψ →
    M * (1 / (2 * α) + ξ) ^ n + (α * ξ / (1 - α)) ^ n < ψ →
    1 / (2 * α) + ξ < 1 ∧ α * ξ / (1 - α) < 1 ∧
    1 - ψ < 1 - M * (1 / (2 * α) + ξ) ^ n - (α * ξ / (1 - α)) ^ n)

/-- Statement 2: Corollary 1 single-point and all-pairs exponential cardinality bounds in `𝔹_n`
    (Eqs. (7)–(8), (10)–(11), L546–L587), finite-set Fisher-separability deduction (L586),
    Introduction `n = 100, M = 2.7×10^6, r = 1/√2` benchmark (`p > 0.99`, L277–L280), and
    exact isotropic Gaussian strong log-concavity constant `c = 1/8` (Eq. (14), Remark 1, L618–L640). -/
def StatementExponentialCapacityAndGaussianStrongLogConcavity : Prop :=
  (∀ (n : ℕ) (r ϑ M : ℝ),
    0 < r → r < 1 → 0 < ϑ → ϑ < 1 →
    M < 2 * (ϑ - r ^ n) / (Real.sqrt (1 - r ^ 2)) ^ n →
    1 - ϑ < ballSingleBound n M r) ∧
  (∀ (n : ℕ) (r ϑ M : ℝ),
    0 < r → r < 1 → 0 < ϑ → ϑ < 1 → 0 ≤ M →
    M < ballAllPairsCap n r ϑ →
    1 - ϑ < ballAllPairsBound n M r) ∧
  (∀ (n : ℕ) (r : ℝ) (F : Finset (EuclideanSpace ℝ (Fin n))),
    0 < r →
    (∀ x ∈ F, r < ‖x‖) →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → inner ℝ x y < r * ‖x‖) →
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → fisherSeparable α x y) ∧
  (99 / 100 < ballAllPairsBound 100 2700000 (1 / Real.sqrt 2)) ∧
  (∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)),
    (gaussianPotential x + gaussianPotential y) / 2 - gaussianPotential (((1 / 2 : ℝ)) • (x + y)) =
      (1 / 8 : ℝ) * ‖x - y‖ ^ 2)

/-- Statement 3: SmAC density-ratio sufficient condition (Prop. 2, Eqs. (15)–(17), L682–L694),
    cube-in-ball embedding for side length `√(4/n)` (Example 3, L709), verbatim audit of
    Remark 2 (L715) refuting all three errors (`Γ(n/2+1) > Γ(n/2)` fails for `n = 1, 2`;
    Stirling term equals `√n * cubeBoundPrinted n`, refuting `≤` for all `n ≥ 2`; printed RHS
    fails at `n = 1, 2`), and proof of the corrected universal bound `cubeBoundCorrected n` for all `n ≥ 1`. -/
def StatementSmACSufficientConditionAndCubeRemarkAudit : Prop :=
  (∀ (n : ℕ) (C r V ρ VS B : ℝ),
    0 < C → 0 < r → 0 < V → 0 < B → B < 1 → 0 ≤ ρ → 0 ≤ VS →
    ρ ≤ C / (r ^ n * V) → VS / V ≤ (B * r) ^ n →
    1 - C * B ^ n ≤ 1 - ρ * VS) ∧
  (∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)), 1 ≤ n →
    (∀ i : Fin n, |x i| ≤ 1 / Real.sqrt (n : ℝ)) → ‖x‖ ≤ 1) ∧
  (∀ n : ℕ, 1 ≤ n →
    cubeVolRatioExact n = (2 / (n : ℝ)) * cubeGammaMidPrinted n ∧
    (cubeVolRatioExact n < cubeGammaMidPrinted n ↔ 3 ≤ n) ∧
    cubeStirlingPrinted n = Real.sqrt (n : ℝ) * cubeBoundPrinted n) ∧
  (∀ n : ℕ, 2 ≤ n → cubeBoundPrinted n < cubeStirlingPrinted n) ∧
  (cubeBoundPrinted 1 < cubeVolRatioExact 1 ∧ cubeBoundPrinted 2 < cubeVolRatioExact 2) ∧
  (∀ n : ℕ, 1 ≤ n →
    cubeVolRatioExact n < cubeBoundCorrected n ∧
    cubeBoundCorrected n ≤ (1 / Real.sqrt Real.pi) * (Real.sqrt (Real.pi * Real.exp 1 / 2)) ^ n)

/-- Statement 4: Half-ball cap enclosure and exponential volume decay (Eqs. (25)–(26), L925–L935),
    orthonormal cluster average-weight margin `1/√k` (Eq. (27), L940–L945), and verbatim audit of
    Eq. (29) (L956) proving the printed `1/(2π)` integral is smaller than the true standard normal
    tail by `√(2π)` everywhere and gives `< 1/4` instead of `1/2` at `z = 0`, plus Mill's ratio. -/
def StatementClusterCapVolumeOrthonormalMarginAndNormalTailAudit : Prop :=
  (∀ (n : ℕ) (c w x : EuclideanSpace ℝ (Fin n)) (ρ h : ℝ),
    ‖w‖ = 1 → 0 < h → h < ρ → ‖x - c‖ ≤ ρ → h < inner ℝ w (x - c) →
    ‖x - (c + h • w)‖ < Real.sqrt (ρ ^ 2 - h ^ 2) ∧
    0 < inner ℝ w (x - (c + h • w))) ∧
  (∀ (n : ℕ) (ρ h : ℝ), 0 < h → h < ρ →
    (1 / 2 : ℝ) * (Real.sqrt (ρ ^ 2 - h ^ 2) / ρ) ^ n =
      (1 / 2 : ℝ) * (1 - h ^ 2 / ρ ^ 2) ^ ((n : ℝ) / 2) ∧
    (1 / 2 : ℝ) * (1 - h ^ 2 / ρ ^ 2) ^ ((n : ℝ) / 2) ≤
      (1 / 2 : ℝ) * Real.exp (-(h ^ 2 / (2 * ρ ^ 2)) * (n : ℝ))) ∧
  (∀ (n k : ℕ) (xs : Fin k → EuclideanSpace ℝ (Fin n)),
    1 ≤ k →
    (∀ i : Fin k, ‖xs i‖ = 1) →
    (∀ i j : Fin k, i ≠ j → inner ℝ (xs i) (xs j) = 0) →
    let S := ∑ j : Fin k, xs j
    let w := (1 / ‖S‖) • S
    ‖S‖ = Real.sqrt (k : ℝ) ∧ ‖w‖ = 1 ∧
    (∀ i : Fin k, inner ℝ w (xs i) = 1 / Real.sqrt (k : ℝ)) ∧
    (∀ (γ : ℝ), 0 < γ → γ < 1 → ∀ i : Fin k, γ / Real.sqrt (k : ℝ) < inner ℝ w (xs i))) ∧
  (∀ z : ℝ,
    printedNormalTailL956 z = (1 / Real.sqrt (2 * Real.pi)) * stdNormalTail z ∧
    printedNormalTailL956 z < stdNormalTail z) ∧
  (stdNormalTail 0 = 1 / 2 ∧
    printedNormalTailL956 0 = 1 / (2 * Real.sqrt (2 * Real.pi)) ∧
    printedNormalTailL956 0 < 1 / 4) ∧
  (∀ z : ℝ, 0 < z →
    stdNormalTail z ≤ Real.exp (-(z ^ 2) / 2) / (z * Real.sqrt (2 * Real.pi)))

/-- Statement 5: Modified Hebbian/Oja synaptic plasticity norm ODE and exact closed-form
    invariant-manifold solution in neuronal-response time `T_n.r.` (Eqs. (21)–(22), (31),
    L861–L872, L977–L985), geodesic arc coefficient bounds with verbatim obtuse-angle refutation
    of L987–L989 (`β = 2π/3` gives `a0 = 2/√3 > 1`), associative-learning Conditions 1–3 with
    automatic acute angle (L994–L1011), and sharp transient false-positive elimination under
    Conditions 4'–5' with `γ = √((1 + (w0, wBar))/2)` (L1013–L1019). -/
def StatementOjaNormInvarianceGeodesicArcAndTransientGap : Prop :=
  (∀ (n : ℕ) (α : ℝ) (w S : ℝ → EuclideanSpace ℝ (Fin n)) (v Tnr : ℝ → ℝ),
    0 < α → Tnr 0 = 0 →
    (∀ t : ℝ,
      let y := inner ℝ (w t) (S t)
      HasDerivAt w ((α * v t * y) • (S t - y • w t)) t ∧
      HasDerivAt Tnr (v t * y ^ 2) t) →
    ∀ t : ℝ,
      HasDerivAt (fun s => (1 / 2 : ℝ) * ‖w s‖ ^ 2)
        (α * v t * (inner ℝ (w t) (S t)) ^ 2 * (1 - ‖w t‖ ^ 2)) t ∧
      ‖w t‖ ^ 2 - 1 = (‖w 0‖ ^ 2 - 1) * Real.exp (-2 * α * Tnr t) ∧
      (‖w 0‖ = 1 → ‖w t‖ = 1) ∧
      (1 ≤ ‖w 0‖ → 0 ≤ Tnr t → 1 ≤ ‖w t‖ ^ 2 ∧ ‖w t‖ ^ 2 ≤ ‖w 0‖ ^ 2)) ∧
  (∀ (n : ℕ) (w0 wBar : EuclideanSpace ℝ (Fin n)) (a0 aBar : ℝ),
    ‖w0‖ = 1 → ‖wBar‖ = 1 → -1 < inner ℝ w0 wBar →
    0 ≤ a0 → 0 ≤ aBar → ‖a0 • w0 + aBar • wBar‖ = 1 →
    1 ≤ a0 + aBar ∧ a0 + aBar ≤ 1 / arcGapGamma w0 wBar ∧
    (0 ≤ inner ℝ w0 wBar → a0 ≤ 1 ∧ aBar ≤ 1)) ∧
  (∃ (w0 wBar : EuclideanSpace ℝ (Fin 2)) (a0 aBar : ℝ),
    ‖w0‖ = 1 ∧ ‖wBar‖ = 1 ∧ inner ℝ w0 wBar = -(1 / 2 : ℝ) ∧
    0 < a0 ∧ 0 < aBar ∧ ‖a0 • w0 + aBar • wBar‖ = 1 ∧ 1 < a0) ∧
  (∀ (n : ℕ) (Y : Finset (EuclideanSpace ℝ (Fin n))) (x0 w0 wBar : EuclideanSpace ℝ (Fin n))
      (θ0 θ : ℝ),
    2 ≤ Y.card → x0 ∈ Y → 0 < θ → θ < θ0 → ‖w0‖ = 1 →
    wBar = (1 / ‖∑ x ∈ Y, x‖) • (∑ x ∈ Y, x) →
    θ0 < inner ℝ w0 x0 →
    (∀ x ∈ Y, x ≠ x0 → -((θ0 - θ) / ((Y.card : ℝ) - 1)) < inner ℝ w0 x) →
    (∀ x ∈ Y, θ < inner ℝ wBar x) →
    (θ < inner ℝ w0 (∑ x ∈ Y, x) ∧ ∑ x ∈ Y, x ≠ 0 ∧ ‖wBar‖ = 1 ∧ 0 < inner ℝ w0 wBar) ∧
    (∀ a0 aBar : ℝ, 0 ≤ a0 → 0 ≤ aBar → 1 ≤ a0 + aBar →
      θ < inner ℝ (a0 • w0 + aBar • wBar) x0 ∧
      θ < inner ℝ (a0 • w0 + aBar • wBar) (∑ x ∈ Y, x))) ∧
  (∀ (n : ℕ) (w0 wBar : EuclideanSpace ℝ (Fin n)) (θ : ℝ),
    ‖w0‖ = 1 → ‖wBar‖ = 1 → -1 < inner ℝ w0 wBar → 0 < θ →
    (∀ (x : EuclideanSpace ℝ (Fin n)),
      inner ℝ w0 x < arcGapGamma w0 wBar * θ →
      inner ℝ wBar x < arcGapGamma w0 wBar * θ →
      ∀ a0 aBar : ℝ, 0 ≤ a0 → 0 ≤ aBar → ‖a0 • w0 + aBar • wBar‖ = 1 →
      inner ℝ (a0 • w0 + aBar • wBar) x < θ) ∧
    (w0 ≠ wBar → arcGapGamma w0 wBar < 1 ∧ ∀ c : ℝ, arcGapGamma w0 wBar < c → c < 1 →
      let wMid := (1 / (2 * arcGapGamma w0 wBar)) • (w0 + wBar)
      let x := (θ / c) • wMid
      ‖wMid‖ = 1 ∧ inner ℝ w0 x < θ ∧ inner ℝ wBar x < θ ∧ θ < inner ℝ wMid x))

theorem nonvacuous :
    ∃ (α ξ : ℝ), 3 / 4 < α ∧ α < 1 ∧ (1 - α) / α < ξ ∧ ξ < 1 - 1 / (2 * α) ∧
      99 / 100 < ballAllPairsBound 100 2700000 (1 / Real.sqrt 2) := by
  refine ⟨4 / 5, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold ballAllPairsBound
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1 : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [hsq]
    norm_num [Real.sqrt_div]
  rw [h1]
  have hpow : (1 / Real.sqrt 2) ^ (100 : ℕ) = (1 / 2 : ℝ) ^ (50 : ℕ) := by
    rw [show (100 : ℕ) = 2 * 50 by norm_num, pow_mul, hsq]
  rw [hpow]
  norm_num

end BioProblems.HighDimSmallNeuralEnsembles
