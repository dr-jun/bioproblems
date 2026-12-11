import Mathlib

/-!
# Chronic Adaptive Deep Brain Stimulation (aDBS): Dual-Threshold Feedback Control, Ramp-Rate Safety Invariance, and Duty-Cycle Energy Scaling

Source: Oehrn CR, Cernera S, Hammer LH, Shcherbakova M, Yao J, Hahn A, Wang S,
Ostrem JL, Little S, Starr PA (2024),
*Chronic adaptive deep brain stimulation versus conventional stimulation in Parkinson's disease:
a blinded randomized feasibility trial*, Nature Medicine 30:3345–3356 (`PMC11826929`,
DOI `10.1038/s41591-024-03196-z`, PMID `39160351`).

We formalize the closed-loop adaptive DBS (aDBS) feedback controller from Methods
(Steps 5–6: Optimization of adaptive parameters, Thresholds for state transitions,
Mitigating noise and artifact effects; Extended Data Fig. 2c–e; Fig. 6a–f) and
Total Electrical Energy Delivered (TEED) evaluation (Methods, Procedure and outcome
measures, assuming `R = 1000 Ω` per McAuley 2020; Results, Secondary outcomes:
algorithm performance):

1. **Three-State Dual-Threshold Hysteresis Policy (`θ_low < θ_high`)**:
   The linear detector (LD) tracks stimulation-entrained gamma oscillations at half the
   stimulation frequency (e.g., `65 Hz` during `130 Hz` STN DBS), a high-dopaminergic
   (on-medication) neural biomarker. Two thresholds `θ_low < θ_high` partition the
   biomarker space into three regions:
   - `lowDopamine` (`x < θ_low`): target stimulation amplitude `I_high` (alleviating
     hypokinetic symptoms such as bradykinesia or off-medication dystonia),
   - `noiseBuffer` (`θ_low ≤ x ≤ θ_high`): middle hysteresis deadband holding the
     previous amplitude constant (Extended Data Fig. 2e, Fig. 6c),
   - `highDopamine` (`x > θ_high`): target stimulation amplitude `I_low` (preventing
     hyperkinetic / stimulation-induced adverse effects such as dyskinesia or dysarthria).
2. **Discrete Ramp-Rate Clamped Amplitude Update & Clinical Safety Invariant**:
   To avoid stimulation-induced paresthesias (Methods Steps 5–6, e.g., `0.1 mA/s` ramp
   rate for a `2.0 mA` increase = `20 s`), amplitude updates apply a symmetric slew
   clamp `slewClamp r Δ = max (-r) (min r Δ)` with per-step slew limit `r ≥ 0`:
   `I_{t+1} = I_t + slewClamp r (I_target - I_t)`.
   We prove the exact slew bound `|I_{t+1} - I_t| ≤ r`, exact no-overshoot target
   contraction `|I_{t+1} - I_target| = max 0 (|I_t - I_target| - r)`, inductive
   forward invariance inside the clinician-determined safety window `[I_low, I_high]`
   for arbitrary biomarker sequences, noise-buffer zero drift, and exact finite-step
   upward/downward ramp trajectories.
3. **Exact aDBS vs cDBS Duty-Cycle TEED Energy Savings & Quadratic Variance Excess**:
   Because stimulation contact, frequency `f`, pulse width `pw`, and assumed impedance
   `R = 1000 Ω` are identical between aDBS and cDBS (Methods), per-second TEED scales
   as `TEED(I) = I^2 * f * pw * R`. For duty cycle `p ∈ [0, 1]` spent at `I_high` and
   `1 - p` at `I_low`, we prove exact `(f, pw, R)` cancellation in fractional energy
   savings, exact savings in the upper-capped (`I_high = I_c`) and on/off (`I_low = 0`)
   regimes, the exact break-even duty cycle `p* = (I_c^2 - I_low^2) / (I_high^2 - I_low^2)`
   in the bidirectional regime `0 ≤ I_low < I_c < I_high` with `0 < p* < p_mean < 1`
   (explaining Oehrn et al.'s observed `+15.4%` daytime and `+38.8%` nighttime TEED
   increases at `p = 70.22%` and `p = 96.0%`), linear monotonicity bounds in `p`, and
   the exact quadratic variance excess (Jensen gap).
-/

namespace BioProblems.Statements.AdaptiveDBSFeedbackControl

/-- Three discrete detector states induced by dual thresholds `θ_low < θ_high` on the
high-dopaminergic entrained-gamma linear detector (Methods Steps 5–6, Extended Data Fig. 2e). -/
inductive DetectorRegion
  | lowDopamine
  | noiseBuffer
  | highDopamine
  deriving DecidableEq, Repr

/-- Classifies a neural biomarker reading `x` (linear detector power) against lower threshold
`θ_low` and upper threshold `θ_high` (Methods, Thresholds for state transitions & Mitigating
noise and artifact effects; Extended Data Fig. 2e). -/
noncomputable def classifyBiomarker (θ_low θ_high x : ℝ) : DetectorRegion :=
  if x < θ_low then DetectorRegion.lowDopamine
  else if θ_high < x then DetectorRegion.highDopamine
  else DetectorRegion.noiseBuffer

/-- Dual-threshold hysteresis target policy with middle noise buffer (Extended Data Fig. 2e,
Fig. 6c): low biomarker requests `I_high`, high biomarker requests `I_low`, and readings inside
`[θ_low, θ_high]` hold the previous amplitude `I_prev` constant. -/
noncomputable def hysteresisTarget (θ_low θ_high I_low I_high I_prev x : ℝ) : ℝ :=
  match classifyBiomarker θ_low θ_high x with
  | DetectorRegion.lowDopamine => I_high
  | DetectorRegion.noiseBuffer => I_prev
  | DetectorRegion.highDopamine => I_low

/-- Symmetric slew-rate clamp restricting a requested amplitude step `Δ` to `[-r, r]`. -/
def slewClamp (r Δ : ℝ) : ℝ :=
  max (-r) (min r Δ)

/-- Discrete ramp-rate clamped amplitude update toward target `I_target` with per-step slew
bound `r ≥ 0` (Methods Steps 5–6, e.g., `0.1 mA/s` ramp rate). -/
def rampUpdate (I_curr I_target r : ℝ) : ℝ :=
  I_curr + slewClamp r (I_target - I_curr)

/-- One closed-loop adaptive DBS update combining the dual-threshold hysteresis policy with
ramp-rate clamped amplitude stepping (Methods Steps 5–6, Extended Data Fig. 2e). -/
noncomputable def aDBSStep (θ_low θ_high I_low I_high r I_curr x : ℝ) : ℝ :=
  rampUpdate I_curr (hysteresisTarget θ_low θ_high I_low I_high I_curr x) r

/-- Discrete-time closed-loop aDBS amplitude trajectory driven by an arbitrary biomarker
time series `xs : ℕ → ℝ` starting from initial stimulation amplitude `I0`. -/
noncomputable def aDBSTrajectory (θ_low θ_high I_low I_high r I0 : ℝ) (xs : ℕ → ℝ) : ℕ → ℝ
  | 0 => I0
  | t + 1 =>
      aDBSStep θ_low θ_high I_low I_high r
        (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs t) (xs t)

/-- Per-second Total Electrical Energy Delivered (TEED) for constant-current DBS at amplitude `I`,
frequency `f`, pulse width `pw`, and electrode impedance `R` (`R = 1000 Ω` in Methods,
Procedure and outcome measures, Ref. 67 McAuley 2020): `TEED = I^2 * f * pw * R`. -/
def teedConst (f pw R I : ℝ) : ℝ :=
  I ^ 2 * f * pw * R

/-- Time-averaged per-second TEED for two-level aDBS spending duty-cycle fraction `p` at
`I_high` and `1 - p` at `I_low` (Results, Secondary outcomes: algorithm performance; Fig. 6e–f). -/
def teedADBS (f pw R I_low I_high p : ℝ) : ℝ :=
  p * teedConst f pw R I_high + (1 - p) * teedConst f pw R I_low

/-- Exact fractional TEED energy savings of aDBS relative to cDBS at constant amplitude `I_c`:
positive values indicate energy reduction, negative values indicate higher energy delivery. -/
noncomputable def energySavings (f pw R I_c I_low I_high p : ℝ) : ℝ :=
  (teedConst f pw R I_c - teedADBS f pw R I_low I_high p) / teedConst f pw R I_c

/-- Time-averaged stimulation current amplitude at high-amplitude duty cycle `p`. -/
def meanAmp (I_low I_high p : ℝ) : ℝ :=
  p * I_high + (1 - p) * I_low

/-- Exact break-even high-amplitude duty cycle `p*` at which `teedADBS = teedConst(I_c)` in the
bidirectional window `0 ≤ I_low < I_c < I_high`. -/
noncomputable def breakEvenDuty (I_c I_low I_high : ℝ) : ℝ :=
  (I_c ^ 2 - I_low ^ 2) / (I_high ^ 2 - I_low ^ 2)

/-- Duty cycle `p_mean` at which the mean stimulation amplitude of aDBS equals `I_c`. -/
noncomputable def meanMatchDuty (I_c I_low I_high : ℝ) : ℝ :=
  (I_c - I_low) / (I_high - I_low)

/-- Target 1: Three-state dual-threshold hysteresis policy (`θ_low < θ_high`) properties:
exact state partitioning, inverse-polarity anti-monotonicity for high-dopamine entrained-gamma
control, clinical window preservation, idempotence, path-dependent deadband memory,
chattering immunity under bounded noise `|η| ≤ (θ_high - θ_low) / 2`, and minimum reversal
swing `|x₁ - x₂| > θ_high - θ_low`. -/
def TargetDualThresholdHysteresis : Prop :=
  (∀ (θ_low θ_high x : ℝ), θ_low < θ_high →
    (classifyBiomarker θ_low θ_high x = DetectorRegion.lowDopamine ↔ x < θ_low) ∧
    (classifyBiomarker θ_low θ_high x = DetectorRegion.noiseBuffer ↔ θ_low ≤ x ∧ x ≤ θ_high) ∧
    (classifyBiomarker θ_low θ_high x = DetectorRegion.highDopamine ↔ θ_high < x)) ∧
  (∀ (θ_low θ_high I_low I_high I_prev x1 x2 : ℝ),
    θ_low < θ_high → I_low ≤ I_prev → I_prev ≤ I_high → x1 ≤ x2 →
    hysteresisTarget θ_low θ_high I_low I_high I_prev x2 ≤
      hysteresisTarget θ_low θ_high I_low I_high I_prev x1) ∧
  (∀ (θ_low θ_high I_low I_high I_prev x : ℝ),
    θ_low < θ_high → I_low ≤ I_prev → I_prev ≤ I_high →
    I_low ≤ hysteresisTarget θ_low θ_high I_low I_high I_prev x ∧
    hysteresisTarget θ_low θ_high I_low I_high I_prev x ≤ I_high ∧
    hysteresisTarget θ_low θ_high I_low I_high
      (hysteresisTarget θ_low θ_high I_low I_high I_prev x) x =
      hysteresisTarget θ_low θ_high I_low I_high I_prev x) ∧
  (∀ (θ_low θ_high I_low I_high : ℝ),
    θ_low < θ_high → I_low < I_high →
    (∀ (x : ℝ), θ_low ≤ x → x ≤ θ_high →
      hysteresisTarget θ_low θ_high I_low I_high I_high x = I_high ∧
      hysteresisTarget θ_low θ_high I_low I_high I_low x = I_low ∧
      hysteresisTarget θ_low θ_high I_low I_high I_high x -
        hysteresisTarget θ_low θ_high I_low I_high I_low x = I_high - I_low) ∧
    (∀ (I_prev η : ℝ), |η| ≤ (θ_high - θ_low) / 2 →
      hysteresisTarget θ_low θ_high I_low I_high I_prev ((θ_low + θ_high) / 2 + η) = I_prev) ∧
    (∀ (x1 x2 : ℝ),
      classifyBiomarker θ_low θ_high x1 = DetectorRegion.highDopamine →
      classifyBiomarker θ_low θ_high x2 = DetectorRegion.lowDopamine →
      θ_high - θ_low < |x1 - x2|))

/-- Target 2: Discrete ramp-rate clamped amplitude update properties:
exact single-step slew bound `|I_{t+1} - I_t| ≤ r`, exact no-overshoot target contraction
`|I_{t+1} - I_target| = max 0 (|I_t - I_target| - r)`, inductive clinical safety window
invariance `I_low ≤ I_t ≤ I_high` and stepwise slew bound across arbitrary biomarker
sequences, zero drift in the noise buffer, and exact finite-step upward/downward ramp
trajectories reaching `I_high` or `I_low`. -/
def TargetRampClampedSafetyInvariant : Prop :=
  (∀ (I_curr I_target r : ℝ), 0 ≤ r →
    |rampUpdate I_curr I_target r - I_curr| ≤ r ∧
    |rampUpdate I_curr I_target r - I_target| = max 0 (|I_curr - I_target| - r)) ∧
  (∀ (θ_low θ_high I_low I_high r I0 : ℝ) (xs : ℕ → ℝ),
    θ_low < θ_high → I_low ≤ I0 → I0 ≤ I_high → 0 ≤ r →
    ∀ (t : ℕ),
      let I := aDBSTrajectory θ_low θ_high I_low I_high r I0 xs
      I_low ≤ I t ∧ I t ≤ I_high ∧ |I (t + 1) - I t| ≤ r ∧
      (θ_low ≤ xs t ∧ xs t ≤ θ_high → I (t + 1) = I t)) ∧
  (∀ (θ_low θ_high I_low I_high r I0 : ℝ) (xs : ℕ → ℝ),
    θ_low < θ_high → I_low ≤ I0 → I0 ≤ I_high → 0 ≤ r →
    ((∀ (t : ℕ), xs t < θ_low) →
      ∀ (n : ℕ),
        aDBSTrajectory θ_low θ_high I_low I_high r I0 xs n = min I_high (I0 + (n : ℝ) * r) ∧
        (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs n = I_high ↔
          I_high - I0 ≤ (n : ℝ) * r)) ∧
    ((∀ (t : ℕ), θ_high < xs t) →
      ∀ (n : ℕ),
        aDBSTrajectory θ_low θ_high I_low I_high r I0 xs n = max I_low (I0 - (n : ℝ) * r) ∧
        (aDBSTrajectory θ_low θ_high I_low I_high r I0 xs n = I_low ↔
          I0 - I_low ≤ (n : ℝ) * r)))

/-- Target 3: Exact aDBS vs cDBS duty-cycle TEED energy savings:
exact `(f, pw, R)` cancellation, upper-capped and on/off energy-saving closed forms,
exact break-even duty cycle `0 < p* < p_mean < 1` and sign/monotonicity characterization
in the bidirectional window `0 ≤ I_low < I_c < I_high`, and the exact quadratic variance
excess (Jensen gap) showing that dynamic aDBS exceeds constant-amplitude TEED at the same
mean current. -/
def TargetDutyCycleEnergySavings : Prop :=
  (∀ (f pw R I_c I_low I_high p : ℝ),
    0 < f → 0 < pw → 0 < R → 0 < I_c →
    energySavings f pw R I_c I_low I_high p =
      1 - (p * I_high ^ 2 + (1 - p) * I_low ^ 2) / I_c ^ 2) ∧
  (∀ (f pw R I_c I_low p : ℝ),
    0 < f → 0 < pw → 0 < R → 0 ≤ I_low → I_low ≤ I_c → 0 < I_c → 0 ≤ p → p ≤ 1 →
    energySavings f pw R I_c I_low I_c p = (1 - p) * (1 - I_low ^ 2 / I_c ^ 2) ∧
    0 ≤ energySavings f pw R I_c I_low I_c p ∧
    energySavings f pw R I_c 0 I_c p = 1 - p) ∧
  (∀ (f pw R I_c I_low I_high : ℝ),
    0 < f → 0 < pw → 0 < R → 0 ≤ I_low → I_low < I_c → I_c < I_high →
    0 < breakEvenDuty I_c I_low I_high ∧
    breakEvenDuty I_c I_low I_high < meanMatchDuty I_c I_low I_high ∧
    meanMatchDuty I_c I_low I_high < 1 ∧
    (∀ (p : ℝ),
      (0 < energySavings f pw R I_c I_low I_high p ↔ p < breakEvenDuty I_c I_low I_high) ∧
      (energySavings f pw R I_c I_low I_high p = 0 ↔ p = breakEvenDuty I_c I_low I_high) ∧
      (energySavings f pw R I_c I_low I_high p < 0 ↔ breakEvenDuty I_c I_low I_high < p)) ∧
    (∀ (p1 p2 : ℝ), p1 ≤ p2 →
      energySavings f pw R I_c I_low I_high p2 ≤ energySavings f pw R I_c I_low I_high p1) ∧
    (∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      1 - I_high ^ 2 / I_c ^ 2 ≤ energySavings f pw R I_c I_low I_high p ∧
      energySavings f pw R I_c I_low I_high p ≤ 1 - I_low ^ 2 / I_c ^ 2)) ∧
  (∀ (f pw R I_low I_high p : ℝ),
    teedADBS f pw R I_low I_high p - teedConst f pw R (meanAmp I_low I_high p) =
      p * (1 - p) * (I_high - I_low) ^ 2 * f * pw * R) ∧
  (∀ (f pw R I_c I_low I_high p : ℝ),
    0 < f → 0 < pw → 0 < R → 0 ≤ I_low → I_low < I_c → I_c < I_high →
    breakEvenDuty I_c I_low I_high < p → p < meanMatchDuty I_c I_low I_high →
    meanAmp I_low I_high p < I_c ∧
    teedConst f pw R I_c < teedADBS f pw R I_low I_high p)

/-- Non-vacuity witness using Oehrn et al. (2024) concrete parameters:
1. Extended Data Fig. 2d–e amplitude window `[2, 4] mA` with `I_c = 3 mA`, dual thresholds
   `θ_low = 10 < θ_high = 20`, ramp step `r = 0.1 mA` (`0.1 mA/s` for `2.0 mA = 20 s` in Methods),
   exhibiting path-dependent hysteresis at `x = 15` and exact `0.1 mA` upward ramp step.
2. Exact break-even duty cycle `p* = 5/12 < 1/2 = p_mean`, with `energySavings = -1/9 < 0`
   at `50%` duty cycle (`f = 130 Hz`, `pw = 60 μs`, `R = 1000 Ω`) despite equal mean amplitude.
3. Cohort median/mean clinical regime (`I_c = 2.85 mA`, `I_high = 3.40 mA`, `I_low = 2.28 mA`,
   daytime high-amplitude duty `p_day = 70.22%`, nighttime `p_night = 96.0%`), where
   `energySavings < 0` (higher TEED than cDBS, matching Results & Extended Data Fig. 7).
4. Upper-capped energy-saving witness (`I_low = 2 mA`, `I_high = I_c = 4 mA`, `p = 1/2`)
   yielding exact `3/8` (`37.5%`) energy savings. -/
theorem nonvacuous :
    hysteresisTarget 10 20 2 4 4 15 = 4 ∧
    hysteresisTarget 10 20 2 4 2 15 = 2 ∧
    aDBSStep 10 20 2 4 (1 / 10) 2 5 = 21 / 10 ∧
    breakEvenDuty 3 2 4 = 5 / 12 ∧
    energySavings 130 (6 / 100000) 1000 3 2 4 (1 / 2) = -(1 / 9) ∧
    energySavings 130 (6 / 100000) 1000 (57 / 20) (57 / 25) (17 / 5) (3511 / 5000) < 0 ∧
    energySavings 130 (6 / 100000) 1000 (57 / 20) (57 / 25) (17 / 5) (24 / 25) < 0 ∧
    energySavings 130 (6 / 100000) 1000 4 2 4 (1 / 2) = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hysteresisTarget classifyBiomarker; norm_num
  · unfold hysteresisTarget classifyBiomarker; norm_num
  · unfold aDBSStep rampUpdate slewClamp hysteresisTarget classifyBiomarker; norm_num
  · unfold breakEvenDuty; norm_num
  · unfold energySavings teedADBS teedConst; norm_num
  · unfold energySavings teedADBS teedConst; norm_num
  · unfold energySavings teedADBS teedConst; norm_num
  · unfold energySavings teedADBS teedConst; norm_num

end BioProblems.Statements.AdaptiveDBSFeedbackControl
