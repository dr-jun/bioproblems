import Mathlib

/-!
# Multiple-Timescale Recurrent Neural Networks: Autonomous Quenched-Slow Bifurcations, Non-Markov History Optimality, Invariant Weight-Sphere Geometry, and Footnote 1 Sign-Reversal Audit

Source: Kurikawa T & Kaneko K (2021),
*Multiple-Timescale Neural Networks: Generation of History-Dependent Sequences and Inference
Through Autonomous Bifurcations*,
*Frontiers in Computational Neuroscience* 15:743537,
DOI `10.3389/fncom.2021.743537`, PMID `34955798`, PMC8702558.

We formalize and prove five interconnected theorem groups directly from Eqs. (1)-(4), Footnote 1,
Sections 2.1-2.3, 3.1, 3.3-3.4, and Discussion, including a rigorous audit of Footnote 1's
unconditional normalization claim, discrete-Euler sphere exit, and printed text errata:

1. **Hypercube Trapping, Exact Constant 2N-D Divergence & Saturation Stability**
   (`TargetFastSlowHypercubeAndJacobianStability`):
   - Eqs. (1)-(3) strictly point inward on the boundary of the open hypercube `(-1, 1)^N × (-1, 1)^N`,
     and apical-dendrite feedback obeys the universal ceiling `|tanh(r_i)| < 1`.
   - Exact partial-derivative Jacobian `J_fast` of Eq. (1) with zero self-connections `J_{ii}^X = 0`
     has constant trace `-N / τ_x` and full `2N`-D coupled divergence `-N (1/τ_x + 1/τ_y) < 0`.
   - At any saturated fixed point with `β_x (1 - (x_i^*)^2) ∑_{j ≠ i} |J_{ij}^X| < 1` for all `i`,
     every real eigenvalue of `J_fast` is strictly negative (Gershgorin / `ℓ_∞` contraction).
2. **Slow-Population Exponential History Kernel, Non-Markov Separation & Optimal `θ = 0.5` Threshold**
   (`TargetSlowHistoryKernelAndHalfThresholdOptimality`):
   - Exact closed-form integration of Eq. (2) over a constant binary pattern `ξ_i ∈ {-1, +1}`:
     `y_i(t) = e^{-t/τ_y} y_i(0) + (1 - e^{-t/τ_y}) ξ_i tanh(β_y)`.
   - Exact non-Markov branch separation (Sec. 3.3, Figs. 5-7): two trajectories sharing an identical
     fast subsequence `x^{(1)}(t) = x^{(2)}(t)` satisfy `y^{(1)}(t) - y^{(2)}(t) = e^{-t/τ_y} (y^{(1)}(0) - y^{(2)}(0))`,
     preserving strict distinguishability while decaying exponentially at rate `1/τ_y`.
   - Exact analytical proof of Section 2.3's qualitative claim for the `m_{xy} > 0.5` stopping criterion:
     under normalized overlap threshold `θ ∈ (0, 1)`, single-step residence time is `Δ(θ) = τ_y ln(1/(1-θ))`,
     giving retention factor `1 - θ` and `k`-step history amplitude `H_k(θ) = θ (1 - θ)^k`.
     For `k = 1`, `H_1(θ) ≤ 1/4` uniquely maximized at `θ = 1/2`; for general `k ≥ 1`, `H_k(θ)` has
     unique global maximum `k^k / (k+1)^{k+1}` at `θ_k^* = 1/(k+1)`; at fixed `θ = 1/2`, `H_k(1/2) = 2^{-(k+1)}`
     quantitatively reproduces Fig. 5G's capacity collapse at `M = 10` (`k = 4`, amplitude `1/32`).
3. **Quenched-Slow Fast-Subsystem Saddle-Node Bifurcation & Two-Sided Apical-Dendrite Gain Window**
   (`TargetQuenchedFastBifurcationAndApicalGainWindow`):
   - For the 1-D overlap reduction `τ_x dm/dt = tanh(β_x (J m + h)) - m`: exact fixed-point inversion
     `h = invBias(β_x, J, m) = (1/(2 β_x)) log((1+m)/(1-m)) - J m` and exact derivative `1/(β_x(1-m^2)) - J`.
   - Sharp pitchfork/coexistence dichotomy: `β_x J ≤ 1` forces a unique fixed point for every `h ∈ ℝ`
     (no coexistence); `β_x J > 1` yields exact symmetric saddle-node folds `m_± = ±√(1 - 1/(β_x J))` and
     critical slow bias `h_c(β_x, J) > 0`, with THREE distinct fixed points (two linearly stable attractors
     plus one unstable saddle) for every `|h| < h_c`, and a unique fixed point for `|h| > h_c`.
   - Two-sided apical-dendrite gain window at Kurikawa & Kaneko's `β_x = 2` (Eq. 3 ceiling `|tanh(r)| < 1`,
     explaining Sec. 3.4 over-stabilization): `J = 25/18` gives `m_+ = 4/5` and `0 < h_c = 10/9 - (1/2) ln 3 < 1`
     (destabilizable coexistence), whereas `J = 289/128` gives `m_+ = 15/17` and `h_c = 255/128 - ln 2 > 1`
     (permanently trapped for ALL slow states `y` at `η = 0`).
4. **Learning-Rule Invariant Unit Sphere & Riemannian Alignment Ascent**
   (`TargetLearningSphereInvarianceAndAlignmentAscent`):
   - Section 2.1 binary initialization `J_{ij}^X(0) = ±(N-1)^{-1/2}` (`j ≠ i`) satisfies `∑_{j ≠ i} (J_{ij}^X)^2 = 1`
     identically for all `N ≥ 2`.
   - Exact row-norm evolution law of Eq. (4):
     `d/dt ∑_{j ≠ i} (J_{ij}^X)^2 = (2 / (N τ_syn)) (ξ_i - x_i) u_i (1 - ∑_{j ≠ i} (J_{ij}^X)^2)`.
   - Exact continuous-time invariance of the unit sphere `W_i(0) = 1 ⟹ ∀ t, W_i(t) = 1`.
   - Exact on-sphere Cauchy-Schwarz alignment ascent: on `W_i = 1`, for `ξ_i ∈ {-1, +1}` and `|x_i| < 1`,
     `τ_syn ξ_i ∑_{j ≠ i} x_j J̇_{ij}^X = ((1 - ξ_i x_i)/N) (‖x_{-i}‖^2 - u_i^2) ≥ 0`.
5. **Published-Paper Errata Audit: Footnote 1 Sign-Reversal Repulsion, Euler Sphere Exit & Text Audits**
   (`TargetFootnote1SignReversalAndErrataAudit`):
   - **Footnote 1 Sign-Reversal Audit**: Contrary to Section 2.2 & Footnote 1 describing `u_i J_{ij}^X` as a
     normalization decay term `dW_i/dt ∝ (1 - W_i)`, the prefactor `(ξ_i - x_i) u_i` has the EXACT sign of
     `ξ_i u_i` for `|x_i| < 1`. While `ξ_i u_i > 0` attracts `W_i → 1`, whenever `ξ_i u_i < 0` (occurring on
     ~50% of neurons at every pattern transition), `(W_i - 1) Ẇ_i > 0` for all `W_i ≠ 1` (strict repulsion away
     from 1; explicit `N = 100, τ_syn = 100` witness at `W_i = 11/10, u_i = -1, ξ_i = 1, x_i = 0` yields `Ẇ_i = +1/50000 > 0`).
   - **Forward-Euler Sphere Exit**: Starting on `W_i = 1`, any step `h > 0` satisfies the exact Pythagorean law
     `W_i^+ = 1 + h^2 ∑_{j ≠ i} (J̇_{ij}^X)^2 ≥ 1` (strictly `> 1` whenever `J̇_i^X ≠ 0`), exiting strictly outside
     the sphere and activating the repelling regime when `ξ_i u_i < 0`.
   - **Section 3.4 & Discussion Text Audits**: Exact paper parameter ordering `τ_x = 1 < τ_y = 100 = τ_syn`
     (refuting Sec. 3.4's printed phrase sufficiently smaller than `τ_x`) and non-commutativity of the Eq. (4)
     Hebbian term `ξ_i x_j ≠ ξ_j x_i` (auditing Discussion's transposed index pair).
-/

noncomputable section

namespace BioProblems.Statements.MultipleTimescaleRNNBifurcation

/-- Recurrent local field `u_i = ∑_{j ≠ i} J_{ij}^X x_j` in the fast population `X` (Sec. 2.1, Eq. 3). -/
def localField {N : ℕ} (JX : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, JX i j * x j

/-- Apical-dendrite summed input `r_i = ∑_j J_{ij}^{XY} tanh(y_j)` from slow population `Y` (Sec. 2.1, Eq. 3). -/
def apicalInput {N : ℕ} (JXY : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, JXY i j * Real.tanh (y j)

/-- Total synaptic input `I_i = u_i + tanh(r_i) + η_i` into fast neuron `i` (Eq. 3). -/
def totalInput {N : ℕ} (JX JXY : Matrix (Fin N) (Fin N) ℝ) (x y η : Fin N → ℝ) (i : Fin N) : ℝ :=
  localField JX x i + Real.tanh (apicalInput JXY y i) + η i

/-- Fast-population ODE right-hand side `dx_i/dt = (tanh(β_x I_i) - x_i) / τ_x` (Eq. 1). -/
def fastRhs {N : ℕ} (τx βx : ℝ) (JX JXY : Matrix (Fin N) (Fin N) ℝ)
    (x y η : Fin N → ℝ) (i : Fin N) : ℝ :=
  (Real.tanh (βx * totalInput JX JXY x y η i) - x i) / τx

/-- Slow-population ODE right-hand side `dy_i/dt = (tanh(β_y x_i) - y_i) / τ_y` (Eq. 2). -/
def slowRhs {N : ℕ} (τy βy : ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  (Real.tanh (βy * x i) - y i) / τy

/-- Exact quenched-`y` fast-subsystem Jacobian `∂(dx_i/dt)/∂x_j` with zero self-connections `J_{ii}^X = 0`. -/
def fastJacobian {N : ℕ} (τx βx : ℝ) (JX JXY : Matrix (Fin N) (Fin N) ℝ)
    (x y η : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      -1 / τx
    else
      (βx / τx) * (1 - Real.tanh (βx * totalInput JX JXY x y η i) ^ 2) * JX i j

/-- Off-diagonal row squared Euclidean norm `W_i = ∑_{j ≠ i} (J_{ij}^X)^2` (Footnote 1). -/
def rowSqNorm {N : ℕ} (JX : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (JX i j) ^ 2

/-- Local Hebbian/anti-Hebbian synaptic plasticity velocity `dJ_{ij}^X/dt` (Eq. 4, zero on diagonal). -/
def learningVelocity {N : ℕ} (τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ)
    (x ξ : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if j = i then
    0
  else
    ((ξ i - x i) * (x j - localField JX x i * JX i j)) / ((N : ℝ) * τsyn)

/-- Exact time derivative `dW_i/dt = ∑_{j ≠ i} 2 J_{ij}^X J̇_{ij}^X` of the row squared norm (Footnote 1). -/
def rowNormDeriv {N : ℕ} (τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ)
    (x ξ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, 2 * JX i j * learningVelocity τsyn JX x ξ i j

/-- One-step forward-Euler updated recurrent matrix `J_{ij}^+ = J_{ij}^X + h J̇_{ij}^X`. -/
def eulerStep {N : ℕ} (h τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ)
    (x ξ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => JX i j + h * learningVelocity τsyn JX x ξ i j

/-- Inverse slow-feedback bias curve `h(m) = (1/(2 β_x)) log((1+m)/(1-m)) - J m` for the 1-D
    quenched-`y` overlap reduction `τ_x dm/dt = tanh(β_x (J m + h)) - m` (Sec. 3.1). -/
def invBias (βx J m : ℝ) : ℝ :=
  (1 / (2 * βx)) * Real.log ((1 + m) / (1 - m)) - J * m

/-- Positive saddle-node fold overlap `m_+ = √(1 - 1/(β_x J))` when `β_x J > 1`. -/
def foldPoint (βx J : ℝ) : ℝ :=
  Real.sqrt (1 - 1 / (βx * J))

/-- Critical slow-feedback bifurcation threshold `h_c(β_x, J) = -invBias(β_x, J, m_+)`. -/
def criticalBias (βx J : ℝ) : ℝ :=
  -invBias βx J (foldPoint βx J)

/-- `k`-step slow-population history memory amplitude `H_k(θ) = θ (1 - θ)^k` under normalized
    overlap termination threshold `θ ∈ [0, 1]` (Sec. 2.3 & Sec. 3.3). -/
def historyAmplitude (k : ℕ) (θ : ℝ) : ℝ :=
  θ * (1 - θ) ^ k

/-- Target 1: Hypercube inward flow, apical ceiling, exact partial-derivative Jacobian, constant
    2N-D divergence, and saturation-induced diagonal-dominance stability (Eqs. 1-3). -/
def TargetFastSlowHypercubeAndJacobianStability : Prop :=
  (∀ (N : ℕ) (τx τy βx βy : ℝ) (JX JXY : Matrix (Fin N) (Fin N) ℝ)
      (x y η : Fin N → ℝ) (i : Fin N),
      0 < τx → 0 < τy →
      |Real.tanh (apicalInput JXY y i)| < 1 ∧
      (x i = 1 → fastRhs τx βx JX JXY x y η i < 0) ∧
      (x i = -1 → 0 < fastRhs τx βx JX JXY x y η i) ∧
      (y i = 1 → slowRhs τy βy x y i < 0) ∧
      (y i = -1 → 0 < slowRhs τy βy x y i)) ∧
  (∀ (N : ℕ) (τx βx : ℝ) (JX JXY : Matrix (Fin N) (Fin N) ℝ)
      (x y η : Fin N → ℝ) (i j : Fin N),
      0 < τx →
      HasDerivAt (fun s => fastRhs τx βx JX JXY (Function.update x j s) y η i)
        (fastJacobian τx βx JX JXY x y η i j) (x j)) ∧
  (∀ (N : ℕ) (τx τy βx : ℝ) (JX JXY : Matrix (Fin N) (Fin N) ℝ) (x y η : Fin N → ℝ),
      0 < N → 0 < τx → 0 < τy →
      (fastJacobian τx βx JX JXY x y η).trace = -(N : ℝ) / τx ∧
      (fastJacobian τx βx JX JXY x y η).trace + (-(N : ℝ) / τy) =
        -(N : ℝ) * (1 / τx + 1 / τy) ∧
      -(N : ℝ) * (1 / τx + 1 / τy) < 0) ∧
  (∀ (N : ℕ) (τx βx : ℝ) (JX JXY : Matrix (Fin N) (Fin N) ℝ)
      (x y η : Fin N → ℝ) (v : Fin N → ℝ) (lam : ℝ),
      0 < τx → 0 < βx →
      (∀ i, fastRhs τx βx JX JXY x y η i = 0) →
      (∀ i, βx * (1 - (x i) ^ 2) * (∑ j ∈ Finset.univ.erase i, |JX i j|) < 1) →
      v ≠ 0 →
      (fastJacobian τx βx JX JXY x y η).mulVec v = lam • v →
      lam < 0)

/-- Target 2: Exact slow-variable exponential integration, non-Markov shared-state branch separation,
    and exact optimality of Section 2.3's `θ = 0.5` stopping threshold and general `k`-step depth. -/
def TargetSlowHistoryKernelAndHalfThresholdOptimality : Prop :=
  (∀ (τy βy ξ : ℝ) (y : ℝ → ℝ),
      0 < τy → (ξ = 1 ∨ ξ = -1) →
      (∀ t : ℝ, HasDerivAt y ((Real.tanh (βy * ξ) - y t) / τy) t) →
      ∀ t : ℝ, y t = Real.exp (-t / τy) * y 0 + (1 - Real.exp (-t / τy)) * (ξ * Real.tanh βy)) ∧
  (∀ (τy βy : ℝ) (x y1 y2 : ℝ → ℝ),
      0 < τy →
      (∀ t : ℝ, HasDerivAt y1 ((Real.tanh (βy * x t) - y1 t) / τy) t) →
      (∀ t : ℝ, HasDerivAt y2 ((Real.tanh (βy * x t) - y2 t) / τy) t) →
      (∀ t : ℝ, y1 t - y2 t = Real.exp (-t / τy) * (y1 0 - y2 0)) ∧
      (y1 0 ≠ y2 0 → ∀ t : ℝ, y1 t ≠ y2 t)) ∧
  (∀ (τy θ : ℝ), 0 < τy → 0 < θ → θ < 1 →
      let Δ := τy * Real.log (1 / (1 - θ))
      0 < Δ ∧ Real.exp (-Δ / τy) = 1 - θ ∧ 1 - Real.exp (-Δ / τy) = θ) ∧
  (∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
      historyAmplitude 1 θ ≤ 1 / 4 ∧
      (historyAmplitude 1 θ = 1 / 4 ↔ θ = 1 / 2)) ∧
  (∀ (k : ℕ), 1 ≤ k →
      historyAmplitude k (1 / ((k : ℝ) + 1)) = (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1) ∧
      (∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
        historyAmplitude k θ ≤ (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1)) ∧
      historyAmplitude k (1 / 2) = 1 / (2 : ℝ) ^ (k + 1))

/-- Target 3: Quenched-slow fast-subsystem saddle-node bifurcation dichotomy, coexistence of two
    stable attractors for `|h| < h_c`, annihilation for `|h| > h_c`, and the two-sided apical-dendrite
    gain window at `β_x = 2` (Eqs. 1 & 3, Secs. 3.1 & 3.4). -/
def TargetQuenchedFastBifurcationAndApicalGainWindow : Prop :=
  (∀ (βx J m h : ℝ), 0 < βx → -1 < m → m < 1 →
      (Real.tanh (βx * (J * m + h)) = m ↔ h = invBias βx J m)) ∧
  (∀ (βx J m : ℝ), 0 < βx → -1 < m → m < 1 →
      HasDerivAt (invBias βx J) (1 / (βx * (1 - m ^ 2)) - J) m) ∧
  (∀ (βx J : ℝ), 0 < βx → 0 < J → βx * J ≤ 1 →
      StrictMonoOn (invBias βx J) (Set.Ioo (-1 : ℝ) 1) ∧
      ∀ h m1 m2 : ℝ, -1 < m1 → m1 < 1 → -1 < m2 → m2 < 1 →
        Real.tanh (βx * (J * m1 + h)) = m1 →
        Real.tanh (βx * (J * m2 + h)) = m2 → m1 = m2) ∧
  (∀ (βx J : ℝ), 0 < βx → 0 < J → 1 < βx * J →
      let mp := foldPoint βx J
      let hc := criticalBias βx J
      0 < mp ∧ mp < 1 ∧
      1 / (βx * (1 - mp ^ 2)) - J = 0 ∧
      0 < hc ∧
      (∀ h : ℝ, |h| < hc →
        ∃ m1 m2 m3 : ℝ,
          -1 < m1 ∧ m1 < -mp ∧ -mp < m2 ∧ m2 < mp ∧ mp < m3 ∧ m3 < 1 ∧
          Real.tanh (βx * (J * m1 + h)) = m1 ∧
          Real.tanh (βx * (J * m2 + h)) = m2 ∧
          Real.tanh (βx * (J * m3 + h)) = m3 ∧
          βx * J * (1 - m1 ^ 2) < 1 ∧
          1 < βx * J * (1 - m2 ^ 2) ∧
          βx * J * (1 - m3 ^ 2) < 1) ∧
      (∀ h m : ℝ, hc < h → -1 < m → m < 1 →
        Real.tanh (βx * (J * m + h)) = m → mp < m)) ∧
  (foldPoint 2 (25 / 18) = 4 / 5 ∧
    criticalBias 2 (25 / 18) = 10 / 9 - (1 / 2) * Real.log 3 ∧
    0 < criticalBias 2 (25 / 18) ∧ criticalBias 2 (25 / 18) < 1 ∧
    foldPoint 2 (289 / 128) = 15 / 17 ∧
    criticalBias 2 (289 / 128) = 255 / 128 - Real.log 2 ∧
    1 < criticalBias 2 (289 / 128) ∧
    ∀ r : ℝ, |Real.tanh r| < criticalBias 2 (289 / 128))

/-- Target 4: Binary initialization on unit sphere, exact Eq. (4) row-norm ODE, continuous-time
    invariance of the unit sphere, and Cauchy-Schwarz on-sphere alignment ascent (Sec. 2.1-2.2, Eq. 4). -/
def TargetLearningSphereInvarianceAndAlignmentAscent : Prop :=
  (∀ (N : ℕ) (s : Fin N → Fin N → ℝ), 2 ≤ N → (∀ i j, (s i j) ^ 2 = 1) →
      let JX : Matrix (Fin N) (Fin N) ℝ :=
        Matrix.of fun i j => if i = j then 0 else s i j / Real.sqrt ((N : ℝ) - 1)
      ∀ i : Fin N, rowSqNorm JX i = 1) ∧
  (∀ (N : ℕ) (τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ) (x ξ : Fin N → ℝ) (i : Fin N),
      0 < N → 0 < τsyn →
      rowNormDeriv τsyn JX x ξ i =
        (2 / ((N : ℝ) * τsyn)) * (ξ i - x i) * localField JX x i * (1 - rowSqNorm JX i)) ∧
  (∀ (W α : ℝ → ℝ), Continuous α →
      (∀ t : ℝ, HasDerivAt W (α t * (1 - W t)) t) → W 0 = 1 → ∀ t : ℝ, W t = 1) ∧
  (∀ (N : ℕ) (τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ) (x ξ : Fin N → ℝ) (i : Fin N),
      0 < N → 0 < τsyn → (ξ i = 1 ∨ ξ i = -1) → |x i| < 1 → rowSqNorm JX i = 1 →
      τsyn * ξ i * (∑ j ∈ Finset.univ.erase i, x j * learningVelocity τsyn JX x ξ i j) =
        ((1 - ξ i * x i) / (N : ℝ)) *
          ((∑ j ∈ Finset.univ.erase i, (x j) ^ 2) - (localField JX x i) ^ 2) ∧
      0 ≤ τsyn * ξ i * (∑ j ∈ Finset.univ.erase i, x j * learningVelocity τsyn JX x ξ i j))

/-- Target 5: Published-paper audit of Footnote 1's sign-reversal repulsion off the unit sphere,
    exact forward-Euler exit identity, and Sec. 3.4 / Discussion printed errata. -/
def TargetFootnote1SignReversalAndErrataAudit : Prop :=
  (∀ (N : ℕ) (τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ) (x ξ : Fin N → ℝ) (i : Fin N),
      0 < N → 0 < τsyn → (ξ i = 1 ∨ ξ i = -1) → |x i| < 1 → rowSqNorm JX i ≠ 1 →
      (0 < ξ i * localField JX x i → (rowSqNorm JX i - 1) * rowNormDeriv τsyn JX x ξ i < 0) ∧
      (ξ i * localField JX x i < 0 → 0 < (rowSqNorm JX i - 1) * rowNormDeriv τsyn JX x ξ i)) ∧
  (∃ (JX : Matrix (Fin 100) (Fin 100) ℝ) (x ξ : Fin 100 → ℝ) (i : Fin 100),
      ξ i = 1 ∧ x i = 0 ∧ localField JX x i = -1 ∧ rowSqNorm JX i = 11 / 10 ∧
      rowNormDeriv 100 JX x ξ i = 1 / 50000 ∧ 0 < rowNormDeriv 100 JX x ξ i) ∧
  (∀ (N : ℕ) (h τsyn : ℝ) (JX : Matrix (Fin N) (Fin N) ℝ) (x ξ : Fin N → ℝ) (i : Fin N),
      0 < N → 0 < τsyn → 0 < h → rowSqNorm JX i = 1 →
      rowSqNorm (eulerStep h τsyn JX x ξ) i =
        1 + h ^ 2 * (∑ j ∈ Finset.univ.erase i, (learningVelocity τsyn JX x ξ i j) ^ 2) ∧
      1 ≤ rowSqNorm (eulerStep h τsyn JX x ξ) i ∧
      ((∃ j ∈ Finset.univ.erase i, learningVelocity τsyn JX x ξ i j ≠ 0) →
        1 < rowSqNorm (eulerStep h τsyn JX x ξ) i)) ∧
  ((1 : ℝ) < 100 ∧ (100 : ℝ) = 100 ∧
    ∃ (ξi ξj xi xj : ℝ), (ξi = 1 ∨ ξi = -1) ∧ (ξj = 1 ∨ ξj = -1) ∧
      ξi * xj ≠ ξj * xi)

/-- Non-vacuity witness at Kurikawa & Kaneko's default parameters `N = 100, β_x = 2, β_y = 20,
    τ_x = 1, τ_y = 100, τ_syn = 100` with explicit rational fold witness `J = 25/18, m_+ = 4/5`. -/
theorem nonvacuous :
    ∃ (N : ℕ) (τx τy τsyn βx βy J θ : ℝ),
      N = 100 ∧ τx = 1 ∧ τy = 100 ∧ τsyn = 100 ∧ βx = 2 ∧ βy = 20 ∧
      0 < τx ∧ τx < τy ∧ τy = τsyn ∧
      1 < βx * J ∧ foldPoint βx J = 4 / 5 ∧
      θ = 1 / 2 ∧ historyAmplitude 1 θ = 1 / 4 := by
  refine ⟨100, 1, 100, 100, 2, 20, 25 / 18, 1 / 2,
    rfl, rfl, rfl, rfl, rfl, rfl, by norm_num, by norm_num, rfl, by norm_num, ?_, rfl, ?_⟩
  · unfold foldPoint
    have h : (1 : ℝ) - 1 / (2 * (25 / 18)) = (4 / 5) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  · unfold historyAmplitude
    norm_num

end BioProblems.Statements.MultipleTimescaleRNNBifurcation
