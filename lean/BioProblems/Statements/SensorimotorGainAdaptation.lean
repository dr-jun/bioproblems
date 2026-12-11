import Mathlib

/-!
# Zebrafish Closed-Loop Visuomotor Feedback Gain Adaptation

Source: Ahrens MB, Li JM, Orger MB, Robson DN, Schier AF, Engert F, Portugues R (2012),
*Brain-wide neuronal dynamics during motor adaptation in zebrafish*,
Nature 485(7399):471–477 (`PMC3618960`, DOI `10.1038/nature11057`, PMID `22622571`).

We formalize the closed-loop fictive virtual-reality visuomotor adaptation model from
Methods 1 ("Fictively-driven virtual environment"), Results ("Fictive motor adaptation",
Fig. 1b–h; "Four classes of neural correlates of adaptive motor control", Fig. 3–4), and
Discussion:
1. **Closed-Loop Optic Flow & Exact Zero-Drift Motor Recalibration** (Methods 1 & Fig. 1b,c,g):
   In the virtual-reality optomotor assay, square gratings (`12 mm` spatial period) move from tail
   to head at baseline flow `v₀ = 1 cm/s` (`−1 cm/s` virtual fish velocity without motor nerve
   signals). Fictive locomotor drive `m` with experimental feedback gain `g > 0` sets virtual fish
   velocity to `v_fish = -v₀ + g * m` (at `60 Hz`, decaying back at `15 cm/s²`), equivalently
   yielding closed-loop visual stimulus velocity `v_stim = v₀ - g * m`. Zero-drift stabilization
   uniquely requires `m*(g) = v₀ / g`, which is positive, strictly decreasing in `g`, strictly
   sensitive with derivative `-v₀ / g²`, and convex on `(0, ∞)`.
2. **Proportional Visual-Error Adaptation & Exponential Convergence** (Results Fig. 1f–g &
   Discussion):
   Under proportional error-driven adaptation `dm/dt = k * v_stim(m) = k * (v₀ - g * m)` (`k > 0`),
   the motor drive trajectory `m(t) = v₀ / g + (m₀ - v₀ / g) * exp(-k * g * t)` starts at the
   unadapted first-bout value `m₀`, solves the ODE everywhere, decays closed-loop retinal slip
   exponentially (`v_stim(t) = v_stim(0) * exp(-k * g * t)`), converges monotonically to `m*(g)`
   as `t → ∞`, and contracts squared motor error at rate `2 * k * g`.
3. **Exact Gain-Switch Transient Asymmetry Ratio `g_high / g_low` & Cycle Drift Conservation**
   (Methods 1 gain ratio `2 ≤ g_high / g_low ≤ 5`, Fig. 1f–g, Fig. 3c–d, Fig. 4h–k):
   Switching between fully adapted low-gain (`g_low`) and high-gain (`g_high > g_low`) states
   produces opposite-sign instantaneous retinal-slip transients whose magnitude ratio,
   equilibrium motor drive ratio, and adaptation time-constant ratio all equal `g_high / g_low`
   exactly. Across a full periodic `g_low → g_high → g_low` cycle, the larger gain-up slip
   exactly cancels the faster high-gain time constant `τ(g) = 1 / (k * g)`, yielding zero net
   integrated spatial drift.
-/

namespace BioProblems.Statements.SensorimotorGainAdaptation

/-- Closed-loop visual stimulus (optic-flow) velocity `v_stim = v₀ - g * m` from tail to head
in the larval zebrafish fictive virtual-reality simulator (Methods 1: baseline grating speed
`v₀ = 1 cm/s`, feedback gain `g > 0`, instantaneous locomotor drive `m`). -/
def stimulusVelocity (v0 g m : ℝ) : ℝ :=
  v0 - g * m

/-- Instantaneous virtual fish velocity `v_fish = -v₀ + g * m` updated at `60 Hz` in the
fictive virtual environment (Methods 1 literal formula `−1 cm/s + [gain] × [locomotor drive]`). -/
def virtualFishVelocity (v0 g m : ℝ) : ℝ :=
  -v0 + g * m

/-- Exact zero-drift recalibrated motor drive `m*(g) = v₀ / g` stabilizing virtual position
against baseline optic flow `v₀` at feedback gain `g` (Results, Fictive motor adaptation). -/
noncomputable def optimalMotorDrive (v0 g : ℝ) : ℝ :=
  v0 / g

/-- Exact closed-loop motor drive trajectory `m(t) = v₀ / g + (m₀ - v₀ / g) * exp(-k * g * t)`
solving proportional visual-error adaptation `dm/dt = k * (v₀ - g * m)` from initial
pre-adaptation motor drive `m₀` with error-feedback rate `k > 0`. -/
noncomputable def adaptedMotorTrajectory (v0 g k m0 t : ℝ) : ℝ :=
  optimalMotorDrive v0 g + (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t)

/-- Instantaneous closed-loop stimulus velocity (retinal-slip error) along the proportional
error adaptation trajectory. -/
noncomputable def adaptedStimulusError (v0 g k m0 t : ℝ) : ℝ :=
  stimulusVelocity v0 g (adaptedMotorTrajectory v0 g k m0 t)

/-- Instantaneous closed-loop stimulus velocity on the first unadapted swim bout immediately
after switching feedback gain from `gPrev` (adapted at `m*(gPrev)`) to `gNew` (Results Fig. 1f). -/
noncomputable def gainSwitchStimulusError (v0 gPrev gNew : ℝ) : ℝ :=
  stimulusVelocity v0 gNew (optimalMotorDrive v0 gPrev)

/-- Exponential adaptation relaxation time constant `τ(g) = 1 / (k * g)` under proportional
visual-error feedback rate `k > 0` and virtual-reality feedback gain `g > 0`. -/
noncomputable def adaptationTimeConstant (g k : ℝ) : ℝ :=
  1 / (k * g)

/-- Target 1: Closed-loop visuomotor velocity sign duality, unique positive zero-drift motor
recalibration `m*(g) = v₀ / g`, overshoot/undershoot sign law, strict monotonic decrease in
feedback gain `g`, exact gain-sensitivity derivative `-v₀ / g²`, and convexity on `(0, ∞)`. -/
def TargetZeroDriftMotorRecalibration : Prop :=
  (∀ (v0 g m : ℝ), virtualFishVelocity v0 g m = -stimulusVelocity v0 g m) ∧
  (∀ (v0 g : ℝ), 0 < v0 → 0 < g →
    0 < optimalMotorDrive v0 g ∧
    (∀ (m : ℝ), stimulusVelocity v0 g m = 0 ↔ m = optimalMotorDrive v0 g)) ∧
  (∀ (v0 g m : ℝ), 0 < g →
    (m < optimalMotorDrive v0 g ↔ 0 < stimulusVelocity v0 g m) ∧
    (optimalMotorDrive v0 g < m ↔ stimulusVelocity v0 g m < 0)) ∧
  (∀ (v0 gLow gHigh : ℝ), 0 < v0 → 0 < gLow → gLow < gHigh →
    optimalMotorDrive v0 gHigh < optimalMotorDrive v0 gLow) ∧
  (∀ (v0 g : ℝ), 0 < g →
    HasDerivAt (fun u => optimalMotorDrive v0 u) (-v0 / g ^ 2) g) ∧
  (∀ (v0 g1 g2 t : ℝ), 0 < v0 → 0 < g1 → 0 < g2 → 0 ≤ t → t ≤ 1 →
    optimalMotorDrive v0 (t * g1 + (1 - t) * g2) ≤
      t * optimalMotorDrive v0 g1 + (1 - t) * optimalMotorDrive v0 g2)

/-- Target 2: Proportional visual-error adaptation dynamics `dm/dt = k * v_stim(m)`:
initial unadapted state `m(0) = m₀`, exact ODE satisfaction via `HasDerivAt`, exact exponential
retinal-slip decay, asymptotic convergence `m(t) → v₀ / g` and `v_stim(t) → 0` as `t → ∞`,
strictly monotonic invariant approach from above or below, and quadratic error contraction at
rate `2 * k * g`. -/
def TargetExponentialAdaptationConvergence : Prop :=
  (∀ (v0 g k m0 : ℝ), adaptedMotorTrajectory v0 g k m0 0 = m0) ∧
  (∀ (v0 g k m0 t : ℝ), 0 < g →
    HasDerivAt (fun s => adaptedMotorTrajectory v0 g k m0 s)
      (k * adaptedStimulusError v0 g k m0 t) t) ∧
  (∀ (v0 g k m0 t : ℝ), 0 < g →
    adaptedStimulusError v0 g k m0 t =
      stimulusVelocity v0 g m0 * Real.exp (-(k * g) * t)) ∧
  (∀ (v0 g k m0 : ℝ), 0 < g → 0 < k →
    Filter.Tendsto (fun t => adaptedMotorTrajectory v0 g k m0 t)
      Filter.atTop (nhds (optimalMotorDrive v0 g)) ∧
    Filter.Tendsto (fun t => adaptedStimulusError v0 g k m0 t)
      Filter.atTop (nhds 0)) ∧
  (∀ (v0 g k m0 : ℝ), 0 < g → 0 < k →
    (m0 < optimalMotorDrive v0 g →
      StrictMono (fun t => adaptedMotorTrajectory v0 g k m0 t) ∧
      ∀ (t : ℝ), 0 < t →
        m0 < adaptedMotorTrajectory v0 g k m0 t ∧
        adaptedMotorTrajectory v0 g k m0 t < optimalMotorDrive v0 g) ∧
    (optimalMotorDrive v0 g < m0 →
      StrictAnti (fun t => adaptedMotorTrajectory v0 g k m0 t) ∧
      ∀ (t : ℝ), 0 < t →
        optimalMotorDrive v0 g < adaptedMotorTrajectory v0 g k m0 t ∧
        adaptedMotorTrajectory v0 g k m0 t < m0)) ∧
  (∀ (v0 g k m0 t : ℝ),
    (adaptedMotorTrajectory v0 g k m0 t - optimalMotorDrive v0 g) ^ 2 =
      (m0 - optimalMotorDrive v0 g) ^ 2 * Real.exp (-(2 * k * g) * t))

/-- Target 3: Exact gain-switch transient asymmetry ratio `g_high / g_low`, equilibrium motor
ratio and relaxation time-constant ratio both equal to `g_high / g_low`, opposite-sign overshoot
and undershoot transients, exact zero net integrated drift across a periodic `g_low → g_high → g_low`
cycle, and quantitative bounds under the Methods 1 gain-ratio range `2 ≤ g_high / g_low ≤ 5`. -/
def TargetGainSwitchTransientRatio : Prop :=
  (∀ (v0 gLow gHigh k : ℝ), 0 < v0 → 0 < gLow → gLow < gHigh → 0 < k →
    optimalMotorDrive v0 gLow / optimalMotorDrive v0 gHigh = gHigh / gLow ∧
    adaptationTimeConstant gLow k / adaptationTimeConstant gHigh k = gHigh / gLow ∧
    adaptationTimeConstant gHigh k < adaptationTimeConstant gLow k) ∧
  (∀ (v0 gLow gHigh : ℝ), 0 < v0 → 0 < gLow → gLow < gHigh →
    gainSwitchStimulusError v0 gLow gHigh = -v0 * (gHigh / gLow - 1) ∧
    gainSwitchStimulusError v0 gLow gHigh < 0 ∧
    gainSwitchStimulusError v0 gHigh gLow = v0 * (1 - gLow / gHigh) ∧
    0 < gainSwitchStimulusError v0 gHigh gLow) ∧
  (∀ (v0 gLow gHigh : ℝ), 0 < v0 → 0 < gLow → gLow < gHigh →
    |gainSwitchStimulusError v0 gLow gHigh| / |gainSwitchStimulusError v0 gHigh gLow| =
      gHigh / gLow ∧
    |gainSwitchStimulusError v0 gHigh gLow| < |gainSwitchStimulusError v0 gLow gHigh|) ∧
  (∀ (v0 gLow gHigh k : ℝ), 0 < gLow → 0 < gHigh → 0 < k →
    gainSwitchStimulusError v0 gLow gHigh * adaptationTimeConstant gHigh k +
      gainSwitchStimulusError v0 gHigh gLow * adaptationTimeConstant gLow k = 0) ∧
  (∀ (v0 gLow gHigh : ℝ), 0 < v0 → 0 < gLow → 2 * gLow ≤ gHigh → gHigh ≤ 5 * gLow →
    2 ≤ |gainSwitchStimulusError v0 gLow gHigh| / |gainSwitchStimulusError v0 gHigh gLow| ∧
    |gainSwitchStimulusError v0 gLow gHigh| / |gainSwitchStimulusError v0 gHigh gLow| ≤ 5 ∧
    v0 ≤ |gainSwitchStimulusError v0 gLow gHigh| ∧
    |gainSwitchStimulusError v0 gLow gHigh| ≤ 4 * v0 ∧
    v0 / 2 ≤ |gainSwitchStimulusError v0 gHigh gLow| ∧
    |gainSwitchStimulusError v0 gHigh gLow| ≤ 4 * v0 / 5)

/-- Non-vacuity witness using Ahrens et al. (2012) Methods 1 parameters: baseline grating
velocity `v₀ = 1 cm/s`, low gain `g_low = 1/2` and high gain `g_high = 2` bracketing the
natural gain `1` with ratio `g_high / g_low = 4 ∈ [2, 5]`, and error rate `k = 1/2` giving
relaxation time constants `τ_low = 4 s` and `τ_high = 1 s`. -/
theorem nonvacuous :
    optimalMotorDrive 1 (1 / 2) = 2 ∧
    optimalMotorDrive 1 2 = 1 / 2 ∧
    stimulusVelocity 1 (1 / 2) 2 = 0 ∧
    gainSwitchStimulusError 1 (1 / 2) 2 = -3 ∧
    gainSwitchStimulusError 1 2 (1 / 2) = 3 / 4 ∧
    |gainSwitchStimulusError 1 (1 / 2) 2| / |gainSwitchStimulusError 1 2 (1 / 2)| = 4 ∧
    gainSwitchStimulusError 1 (1 / 2) 2 * adaptationTimeConstant 2 (1 / 2) +
      gainSwitchStimulusError 1 2 (1 / 2) * adaptationTimeConstant (1 / 2) (1 / 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold optimalMotorDrive; norm_num
  · unfold optimalMotorDrive; norm_num
  · unfold stimulusVelocity; norm_num
  · unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive; norm_num
  · unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive; norm_num
  · unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive; norm_num
  · unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive adaptationTimeConstant
    norm_num

end BioProblems.Statements.SensorimotorGainAdaptation
