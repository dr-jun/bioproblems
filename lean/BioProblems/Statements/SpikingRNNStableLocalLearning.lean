import Mathlib

/-!
# Predicting Non-Linear Dynamics by Stable Local Learning in a Recurrent Spiking Neural Network

Formal specification for Aditya Gilra and Wulfram Gerstner (2017),
*eLife* 6:e28295 (DOI:10.7554/eLife.28295), arXiv:1702.06463 (q-bio.NC, cs.LG).

Anchored verbatim to `learningNLDinSpikingNets.tex`:
1. LIF membrane dynamics & synaptic exponential filter (L360, L555-L566, L767), exact static LIF
   firing rate, and formal audit of the verbatim published sign erratum at L388 (`static_lif_equation`:
   printed `1 / (tau_r + tau_m * ln(1 - 1/z))` yields negative rates for `1 < z < z*`, blows up at
   `z* = 1 / (1 - exp(-tau_r/tau_m))`, and violates the refractory cap `1/tau_r` for `z > z*`).
2. Compressive vs. expansive auto-encoder squared-error loss equivalence (L397, L404-L410),
   FOLLOW error-feedback fast-timescale fixed point & high-gain tracking bound including noisy
   decoder gain `k(1 + xi)` (L297, L595-L597, L624-L629), and fast-timescale Jacobian stability
   via diagonal dominance (L632-L637).
3. FOLLOW error dynamics (L647-L654), candidate Lyapunov function `V(eTilde, psi, phi)` positive
   definiteness, radial unboundedness & decrescence bounds (L661-L672), exact time-derivative
   `dV/dt = -(k+1)/tau_s * sum eTilde_i^2 <= 0` under the local FOLLOW rule (L680-L699), and
   uniform global Lyapunov stability (L703).
4. Exact L2 energy integral `(tau_s / (k+1)) * (V(0) - V_inf)` and asymptotic convergence
   `eTilde_i(t) -> 0` via first-principles Barbalat lemma (L699, L725-L741), together with formal
   refutation of the verbatim published missing-`tau_s` erratum at L722 and L731 (a 50-fold
   overestimate at `tau_s = 0.02 s`).
5. Formal refutation of the verbatim published Supplementary SGD sign erratum at L833 (printed
   `-eta` yields strict gradient ascent `+2 eta sum (eps_j a_i)^2 >= 0` opposite to L825 descent),
   plus exact dynamical invariants of the shifted Lorenz system (L448-L454) and two-link planar
   arm under gravity (L483-L532: global positive definiteness of inertia matrix `M(theta_2)`,
   Coriolis zero-work passivity `1/2 omega^T M_dot omega = omega^T C`, mechanical energy balance
   `dE/dt = omega^T tau - omega^T B omega`, and piecewise-linear torque limiter bounds).
-/

namespace BioProblems.SpikingRNNStableLocalLearning

/-! ### Section 1: Synaptic exponential kernel and deterministic LIF neuron (L360, L388, L767) -/

/-- Normalized exponential synaptic filter kernel kappa(t) = exp(-t / tau_s) / tau_s (L360, L767). -/
noncomputable def synapticKernel (tauS t : ℝ) : ℝ :=
  Real.exp (-t / tauS) / tauS

/-- Subthreshold LIF membrane voltage trajectory from reset V(0) = 0 under constant input z (L360). -/
noncomputable def lifVoltage (tauM z t : ℝ) : ℝ :=
  z * (1 - Real.exp (-t / tauM))

/-- Exact static LIF firing rate derived from tau_m dV/dt = -V + z, threshold theta = 1,
    reset 0, refractory period tau_r (L360): a_i = 1 / (tau_r - tau_m * ln(1 - 1/z)). -/
noncomputable def lifRateTrue (tauR tauM z : ℝ) : ℝ :=
  1 / (tauR - tauM * Real.log (1 - 1 / z))

/-- Verbatim printed static LIF firing-rate formula at L388 (`static_lif_equation`):
    a_i = 1 / (tau_r + tau_m * ln(1 - 1/z)), which has a sign error on the logarithm term. -/
noncomputable def lifRatePrintedL388 (tauR tauM z : ℝ) : ℝ :=
  1 / (tauR + tauM * Real.log (1 - 1 / z))

/-- Pole input current z* = 1 / (1 - exp(-tau_r / tau_m)) where the printed L388 denominator vanishes. -/
noncomputable def lifPrintedPole (tauR tauM : ℝ) : ℝ :=
  1 / (1 - Real.exp (-tauR / tauM))

/-! ### Section 2: Auto-encoder losses and fast-timescale error feedback (L397, L404-L410, L624-L637) -/

/-- Expansive auto-encoder squared-error loss L (L397) given low-dimensional residuals r_{p,beta}. -/
def expansiveLoss {P Nd : ℕ} (r : Fin P → Fin Nd → ℝ) : ℝ :=
  ∑ p : Fin P, ∑ β : Fin Nd, (r p β) ^ 2

/-- Compressive auto-encoder squared-error loss L' (L404) with error encoder matrix E_{j,beta}. -/
def compressiveLoss {P N Nd : ℕ} (E : Fin N → Fin Nd → ℝ) (r : Fin P → Fin Nd → ℝ) : ℝ :=
  ∑ p : Fin P, ∑ j : Fin N, (∑ β : Fin Nd, E j β * r p β) ^ 2

/-- Momentary fast-timescale fixed point y^dagger = (k/(k+1)) y* + (1/(k+1)) drive (L627). -/
noncomputable def fastFixedPoint (k yStar drive : ℝ) : ℝ :=
  (k / (k + 1)) * yStar + (1 / (k + 1)) * drive

/-- Fast-timescale Jacobian J_{il} = -(k+1) delta_{il} + A_{il} (L634-L635). -/
def fastJacobian {N : ℕ} (k : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i l => -(k + 1) * (if i = l then (1 : ℝ) else 0) + A i l

/-! ### Section 3: FOLLOW Lyapunov function and L2 error integral (L661-L731) -/

/-- Candidate Lyapunov function V(eTilde, psi, phi) (L661). -/
noncomputable def lyapunovV {N M : ℕ} (eta1 eta2 : ℝ)
    (eTilde : Fin N → ℝ) (psi : Fin N → Fin N → ℝ) (phi : Fin N → Fin M → ℝ) : ℝ :=
  (1 / 2) * (∑ i : Fin N, (eTilde i) ^ 2) +
  (1 / (2 * eta1)) * (∑ i : Fin N, ∑ j : Fin N, (psi i j) ^ 2) +
  (1 / (2 * eta2)) * (∑ i : Fin N, ∑ l : Fin M, (phi i l) ^ 2)

/-- Squared Euclidean state norm |(eTilde, psi, phi)|^2 (L672). -/
def stateNormSq {N M : ℕ}
    (eTilde : Fin N → ℝ) (psi : Fin N → Fin N → ℝ) (phi : Fin N → Fin M → ℝ) : ℝ :=
  (∑ i : Fin N, (eTilde i) ^ 2) +
  (∑ i : Fin N, ∑ j : Fin N, (psi i j) ^ 2) +
  (∑ i : Fin N, ∑ l : Fin M, (phi i l) ^ 2)

/-- Exact total L2 squared-error integral derived from L699: (tau_s / (k + 1)) * (V0 - Vinf). -/
noncomputable def l2IntegralTrue (tauS k V0 Vinf : ℝ) : ℝ :=
  (tauS / (k + 1)) * (V0 - Vinf)

/-- Verbatim printed L2 squared-error integral at L731: (1 / (k + 1)) * (V0 - Vinf),
    missing the synaptic time constant factor tau_s. -/
noncomputable def l2IntegralPrintedL731 (k V0 Vinf : ℝ) : ℝ :=
  (1 / (k + 1)) * (V0 - Vinf)

/-! ### Section 4: Supplementary SGD loss, shifted Lorenz, and two-link arm (L448-L532, L809-L835) -/

/-- Instantaneous projected recurrent target error eps^(f~)_j = target_j - sum_i w_{ji} a_i (L835). -/
def sgdRecError {N : ℕ} (target a : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (j : Fin N) : ℝ :=
  target j - ∑ i : Fin N, w j i * a i

/-- Instantaneous recurrent loss L_rec(w) = sum_j (target_j - sum_i w_{ji} a_i)^2 (L809). -/
def sgdRecLoss {N : ℕ} (target a : Fin N → ℝ) (w : Fin N → Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (sgdRecError target a w j) ^ 2

/-- Classic autonomous Lorenz vector field (sigma = 10, rho = 28, beta = 8/3). -/
noncomputable def lorenzClassic (x1 x2 x3 : ℝ) : ℝ × ℝ × ℝ :=
  (10 * (x2 - x1), x1 * (28 - x3) - x2, x1 * x2 - (8 / 3) * x3)

/-- Zero-centered Lorenz vector field used in L448-L450 (u = 0, x3_tilde = x3 - 28). -/
noncomputable def lorenzShiftedL448 (x1 x2 x3 : ℝ) : ℝ × ℝ × ℝ :=
  (10 * (x2 - x1), -x1 * x3 - x2, x1 * x2 - (8 / 3) * (x3 + 28))

/-- Two-link planar arm inertia matrix M(theta_2) (L488-L491, L509). -/
noncomputable def armInertia (m1 m2 l1 s1 s2 I1 I2 theta2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d1 := I1 + I2 + m2 * l1 ^ 2
  let d2 := m2 * l1 * s2
  let d3 := I2
  !![d1 + 2 * d2 * Real.cos theta2 + m1 * s1 ^ 2 + m2 * s2 ^ 2,
     d3 + d2 * Real.cos theta2 + m2 * s2 ^ 2;
     d3 + d2 * Real.cos theta2 + m2 * s2 ^ 2,
     d3 + m2 * s2 ^ 2]

/-- Two-link planar arm Coriolis/centripetal torque vector C(theta_2, omega_1, omega_2) (L494-L497). -/
noncomputable def armCoriolis (m2 l1 s2 theta2 omega1 omega2 : ℝ) : Fin 2 → ℝ :=
  let d2 := m2 * l1 * s2
  ![-omega2 * (2 * omega1 + omega2) * (d2 * Real.sin theta2),
    omega1 ^ 2 * (d2 * Real.sin theta2)]

/-- Two-link planar arm gravitational torque vector D(theta_1, theta_2) (L504-L507). -/
noncomputable def armGravity (m1 m2 l1 s1 s2 theta1 theta2 : ℝ) : Fin 2 → ℝ :=
  ![(m1 * s1 + m2 * l1) * Real.sin theta1 + m2 * s2 * Real.sin (theta1 + theta2),
    m2 * s2 * Real.sin (theta1 + theta2)]

/-- Gravitational potential energy U(theta_1, theta_2) whose gradient is g * D(theta_1, theta_2). -/
noncomputable def armPotential (m1 m2 l1 s1 s2 g theta1 theta2 : ℝ) : ℝ :=
  -g * ((m1 * s1 + m2 * l1) * Real.cos theta1 + m2 * s2 * Real.cos (theta1 + theta2))

/-- Joint damping matrix B with Li (2006) parameters b11 = b22 = 0.05, b12 = b21 = 0.025 (L498-L501, L532). -/
noncomputable def armDampingLi : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 20 : ℝ), 1 / 40; 1 / 40, 1 / 20]

/-- Piecewise-linear joint-limit ramp sigma_tilde(theta) (L523-L528). -/
noncomputable def armSigmaTilde (theta : ℝ) : ℝ :=
  if theta ≤ Real.pi / 2 then 0
  else if theta < 3 * Real.pi / 4 then (theta - Real.pi / 2) / (Real.pi / 4)
  else 1

/-- Effective limited torque tau_alpha(u, theta) preventing 360-degree link rotations (L515-L520). -/
noncomputable def armEffectiveTorque (u theta : ℝ) : ℝ :=
  if 0 < u then u - u * armSigmaTilde theta
  else if u = 0 then u
  else u - u * armSigmaTilde (-theta)

/-! ### Five Substantive Statements -/

/-- Statement 1: Exponential synaptic filter ODE and normalization (L360, L561, L767), exact
    LIF first-passage firing rate (L360), and formal refutation of the verbatim L388 sign erratum. -/
def StatementLIFRateAndSynapticFilter : Prop :=
  (∀ tauS : ℝ, 0 < tauS →
    (∀ t : ℝ, 0 < synapticKernel tauS t ∧
      HasDerivAt (synapticKernel tauS) (-synapticKernel tauS t / tauS) t) ∧
    (∀ T : ℝ, ∫ t in (0 : ℝ)..T, synapticKernel tauS t = 1 - Real.exp (-T / tauS)) ∧
    Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, synapticKernel tauS t) Filter.atTop (nhds 1)) ∧
  (∀ tauR tauM z : ℝ, 0 < tauR → 0 < tauM → 1 < z →
    (∀ t : ℝ, HasDerivAt (lifVoltage tauM z) ((z - lifVoltage tauM z t) / tauM) t) ∧
    lifVoltage tauM z 0 = 0 ∧
    lifVoltage tauM z (-tauM * Real.log (1 - 1 / z)) = 1 ∧
    0 < -tauM * Real.log (1 - 1 / z) ∧
    lifRateTrue tauR tauM z = 1 / (tauR + tauM * Real.log (z / (z - 1))) ∧
    0 < lifRateTrue tauR tauM z ∧
    lifRateTrue tauR tauM z < 1 / tauR) ∧
  (∀ tauR tauM z1 z2 : ℝ, 0 < tauR → 0 < tauM → 1 < z1 → z1 < z2 →
    lifRateTrue tauR tauM z1 < lifRateTrue tauR tauM z2) ∧
  (∀ tauR tauM : ℝ, 0 < tauR → 0 < tauM →
    1 < lifPrintedPole tauR tauM ∧
    tauR + tauM * Real.log (1 - 1 / lifPrintedPole tauR tauM) = 0 ∧
    (∀ z : ℝ, 1 < z → lifRatePrintedL388 tauR tauM z ≠ lifRateTrue tauR tauM z) ∧
    (∀ z : ℝ, 1 < z → z < lifPrintedPole tauR tauM → lifRatePrintedL388 tauR tauM z < 0) ∧
    (∀ z : ℝ, lifPrintedPole tauR tauM < z → 1 / tauR < lifRatePrintedL388 tauR tauM z)) ∧
  (lifRatePrintedL388 (2 / 1000) (20 / 1000) 2 < 0 ∧
    0 < lifRateTrue (2 / 1000) (20 / 1000) 2)

/-- Statement 2: Exact compressive-vs-expansive auto-encoder loss decomposition and equivalence
    (L397, L404-L410), fast-timescale error-feedback fixed point and high-gain tracking bound
    (L297, L624-L629), and fast-timescale Jacobian negative definiteness via diagonal dominance
    (L632-L637). -/
def StatementAutoencoderEquivalenceAndFastFixedPoint : Prop :=
  (∀ (P N Nd : ℕ) (E : Fin N → Fin Nd → ℝ) (r : Fin P → Fin Nd → ℝ),
    compressiveLoss E r =
      (∑ p : Fin P, ∑ β : Fin Nd, (∑ j : Fin N, (E j β) ^ 2) * (r p β) ^ 2) +
      (∑ p : Fin P, ∑ β : Fin Nd, ∑ γ ∈ Finset.univ.erase β,
        (∑ j : Fin N, E j β * E j γ) * r p β * r p γ)) ∧
  (∀ (P N Nd : ℕ) (c : ℝ) (E : Fin N → Fin Nd → ℝ) (r : Fin P → Fin Nd → ℝ),
    (∀ β γ : Fin Nd, ∑ j : Fin N, E j β * E j γ = if β = γ then c else 0) →
    compressiveLoss E r = c * expansiveLoss r) ∧
  (∀ k yStar drive yDag : ℝ, -1 < k →
    (-yDag + drive + k * (yStar - yDag) = 0 ↔ yDag = fastFixedPoint k yStar drive)) ∧
  (∀ k xi yStar drive B1 Mx : ℝ, 0 < k → -1 < xi → |drive| ≤ B1 → |yStar| ≤ Mx →
    let kEff := k * (1 + xi)
    |fastFixedPoint kEff yStar drive - yStar| = |drive - yStar| / (kEff + 1) ∧
    |fastFixedPoint kEff yStar drive - yStar| ≤ (B1 + Mx) / (kEff + 1)) ∧
  (∀ (N : ℕ) (k B2 : ℝ) (A : Matrix (Fin N) (Fin N) ℝ),
    0 ≤ B2 → (N : ℝ) * B2 < k + 1 →
    (∀ i l : Fin N, |A i l| ≤ B2) →
    (∀ v : Fin N → ℝ,
      dotProduct v ((fastJacobian k A).mulVec v) ≤
        -((k + 1) - (N : ℝ) * B2) * (∑ i : Fin N, (v i) ^ 2)) ∧
    (∀ (lam : ℝ) (v : Fin N → ℝ), v ≠ 0 →
      (fastJacobian k A).mulVec v = lam • v → lam ≤ -((k + 1) - (N : ℝ) * B2) ∧ lam < 0))

/-- Statement 3: Positive definiteness, sharp & verbatim L669/L671 radial-unboundedness and
    decrescence bounds of V(eTilde, psi, phi) (L661-L672), exact negative-semidefinite time
    derivative dV/dt = -(k+1)/tau_s * sum eTilde_i^2 <= 0 under FOLLOW learning (L647-L699),
    and uniform global Lyapunov stability bound (L703). -/
def StatementLyapunovStabilityAndFOLLOWDerivation : Prop :=
  (∀ (N M : ℕ) (eta1 eta2 : ℝ)
      (eTilde : Fin N → ℝ) (psi : Fin N → Fin N → ℝ) (phi : Fin N → Fin M → ℝ),
    0 < eta1 → 0 < eta2 →
    let cMax := max 1 (max eta1 eta2)
    let cMin := min 1 (min eta1 eta2)
    0 ≤ lyapunovV eta1 eta2 eTilde psi phi ∧
    (lyapunovV eta1 eta2 eTilde psi phi = 0 ↔ eTilde = 0 ∧ psi = 0 ∧ phi = 0) ∧
    stateNormSq eTilde psi phi / (2 * cMax) ≤ lyapunovV eta1 eta2 eTilde psi phi ∧
    lyapunovV eta1 eta2 eTilde psi phi ≤ stateNormSq eTilde psi phi / (2 * cMin) ∧
    (¬ (eTilde = 0 ∧ psi = 0 ∧ phi = 0) →
      stateNormSq eTilde psi phi / (4 * cMax) < lyapunovV eta1 eta2 eTilde psi phi ∧
      lyapunovV eta1 eta2 eTilde psi phi < stateNormSq eTilde psi phi / cMin)) ∧
  (∀ (N M : ℕ) (tauS eta1 eta2 k : ℝ)
      (eTilde : Fin N → ℝ → ℝ) (psi : Fin N → Fin N → ℝ → ℝ) (phi : Fin N → Fin M → ℝ → ℝ)
      (r : Fin N → ℝ → ℝ) (rff : Fin M → ℝ → ℝ),
    0 < tauS → 0 < eta1 → 0 < eta2 → -1 < k →
    (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (eTilde i)
        (-(∑ j : Fin N, psi i j t * r j t) -
          (∑ l : Fin M, phi i l t * rff l t) -
          ((k + 1) / tauS) * eTilde i t) t) →
    (∀ i j : Fin N, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (psi i j) (eta1 * eTilde i t * r j t) t) →
    (∀ i : Fin N, ∀ l : Fin M, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (phi i l) (eta2 * eTilde i t * rff l t) t) →
    let Vt : ℝ → ℝ := fun t => lyapunovV eta1 eta2 (fun i => eTilde i t)
      (fun i j => psi i j t) (fun i l => phi i l t)
    let cMax := max 1 (max eta1 eta2)
    let cMin := min 1 (min eta1 eta2)
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt Vt (-((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2)) t ∧
      -((k + 1) / tauS) * (∑ i : Fin N, (eTilde i t) ^ 2) ≤ 0) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → Vt t ≤ Vt s) ∧
    (∀ t : ℝ, 0 ≤ t →
      stateNormSq (fun i => eTilde i t) (fun i j => psi i j t) (fun i l => phi i l t) ≤
        (cMax / cMin) *
          stateNormSq (fun i => eTilde i 0) (fun i j => psi i j 0) (fun i l => phi i l 0)))

/-- Statement 4: Exact L2 energy integral with tau_s, first-principles Barbalat asymptotic error
    convergence eTilde_i(t) -> 0 (L699, L725-L741), and formal refutation of the verbatim
    published missing-tau_s erratum at L722 and L731 (50x overestimate at tau_s = 0.02 s). -/
def StatementBarbalatConvergenceAndL731Erratum : Prop :=
  (∀ (N M : ℕ) (tauS eta1 eta2 k Mpsi Mphi Rmax : ℝ)
      (eTilde : Fin N → ℝ → ℝ) (psi : Fin N → Fin N → ℝ → ℝ) (phi : Fin N → Fin M → ℝ → ℝ)
      (r : Fin N → ℝ → ℝ) (rff : Fin M → ℝ → ℝ),
    0 < tauS → 0 < eta1 → 0 < eta2 → -1 < k →
    0 ≤ Mpsi → 0 ≤ Mphi → 0 ≤ Rmax →
    (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (eTilde i)
        (-(∑ j : Fin N, psi i j t * r j t) -
          (∑ l : Fin M, phi i l t * rff l t) -
          ((k + 1) / tauS) * eTilde i t) t) →
    (∀ i j : Fin N, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (psi i j) (eta1 * eTilde i t * r j t) t) →
    (∀ i : Fin N, ∀ l : Fin M, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (phi i l) (eta2 * eTilde i t * rff l t) t) →
    (∀ i j : Fin N, ∀ t : ℝ, 0 ≤ t → |psi i j t| ≤ Mpsi) →
    (∀ i : Fin N, ∀ l : Fin M, ∀ t : ℝ, 0 ≤ t → |phi i l t| ≤ Mphi) →
    (∀ j : Fin N, ∀ t : ℝ, 0 ≤ t → |r j t| ≤ Rmax) →
    (∀ l : Fin M, ∀ t : ℝ, 0 ≤ t → |rff l t| ≤ Rmax) →
    let Vt : ℝ → ℝ := fun t => lyapunovV eta1 eta2 (fun i => eTilde i t)
      (fun i j => psi i j t) (fun i l => phi i l t)
    ∃ Vinf : ℝ,
      0 ≤ Vinf ∧ Vinf ≤ Vt 0 ∧
      Filter.Tendsto Vt Filter.atTop (nhds Vinf) ∧
      (∀ T : ℝ, 0 ≤ T →
        (∑ i : Fin N, ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2) =
          l2IntegralTrue tauS k (Vt 0) (Vt T)) ∧
      Filter.Tendsto (fun T : ℝ => ∑ i : Fin N, ∫ s in (0 : ℝ)..T, (eTilde i s) ^ 2)
        Filter.atTop (nhds (l2IntegralTrue tauS k (Vt 0) Vinf)) ∧
      (∀ i : Fin N, Filter.Tendsto (eTilde i) Filter.atTop (nhds 0))) ∧
  (∀ tauS k V0 Vinf : ℝ, 0 < tauS → -1 < k → Vinf < V0 →
    l2IntegralPrintedL731 k V0 Vinf - l2IntegralTrue tauS k V0 Vinf =
      ((1 - tauS) / (k + 1)) * (V0 - Vinf) ∧
    (tauS ≠ 1 → l2IntegralPrintedL731 k V0 Vinf ≠ l2IntegralTrue tauS k V0 Vinf) ∧
    l2IntegralPrintedL731 k V0 Vinf = 50 * l2IntegralTrue (2 / 100) k V0 Vinf) ∧
  (∀ tauS k S : ℝ, 0 < tauS → tauS ≠ 1 → -1 < k → 0 < S →
    -(k + 1) * S ≠ -((k + 1) / tauS) * S)

/-- Statement 5: Refutation of the verbatim Supplementary SGD sign erratum at L833 (strict ascent
    vs. L825 descent), shifted Lorenz exact conjugacy (L448-L454), and two-link planar arm
    inertia positive definiteness, Coriolis passivity, energy balance, and torque limiter bounds
    (L483-L532). -/
def StatementSGDSignErratumAndBenchmarkSystems : Prop :=
  (∀ (N : ℕ) (eta : ℝ) (target a : Fin N → ℝ) (w : Fin N → Fin N → ℝ → ℝ) (t : ℝ),
    0 < eta →
    ((∀ j i : Fin N, HasDerivAt (w j i) (eta * sgdRecError target a (fun p q => w p q t) j * a i) t) →
      HasDerivAt (fun s => sgdRecLoss target a (fun p q => w p q s))
        (-2 * eta * ∑ j : Fin N, ∑ i : Fin N,
          (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2) t ∧
      -2 * eta * ∑ j : Fin N, ∑ i : Fin N,
        (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2 ≤ 0) ∧
    ((∀ j i : Fin N, HasDerivAt (w j i) (-eta * sgdRecError target a (fun p q => w p q t) j * a i) t) →
      HasDerivAt (fun s => sgdRecLoss target a (fun p q => w p q s))
        (2 * eta * ∑ j : Fin N, ∑ i : Fin N,
          (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2) t ∧
      0 ≤ 2 * eta * ∑ j : Fin N, ∑ i : Fin N,
        (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2 ∧
      ((∃ j i : Fin N, sgdRecError target a (fun p q => w p q t) j * a i ≠ 0) →
        0 < 2 * eta * ∑ j : Fin N, ∑ i : Fin N,
          (sgdRecError target a (fun p q => w p q t) j * a i) ^ 2))) ∧
  (∀ x1 x2 x3 : ℝ, lorenzShiftedL448 x1 x2 (x3 - 28) = lorenzClassic x1 x2 x3) ∧
  (∀ m1 m2 l1 s1 s2 I1 I2 theta2 : ℝ,
    0 < m1 → 0 < m2 → 0 < l1 → 0 < s1 → 0 < s2 → 0 < I1 → 0 < I2 →
    (armInertia m1 m2 l1 s1 s2 I1 I2 theta2).det =
      (I1 + m1 * s1 ^ 2 + m2 * l1 ^ 2) * (I2 + m2 * s2 ^ 2) -
        (m2 * l1 * s2 * Real.cos theta2) ^ 2 ∧
    0 < (armInertia m1 m2 l1 s1 s2 I1 I2 theta2).det ∧
    (∀ w1 w2 : ℝ, (w1 ≠ 0 ∨ w2 ≠ 0) →
      0 < dotProduct ![w1, w2] ((armInertia m1 m2 l1 s1 s2 I1 I2 theta2).mulVec ![w1, w2]))) ∧
  (∀ (m1 m2 l1 s1 s2 I1 I2 g : ℝ)
      (theta1 theta2 omega1 omega2 tau1 tau2 : ℝ → ℝ) (t : ℝ),
    HasDerivAt theta1 (omega1 t) t →
    HasDerivAt theta2 (omega2 t) t →
    (∃ a1 a2 : ℝ, HasDerivAt omega1 a1 t ∧ HasDerivAt omega2 a2 t ∧
      (armInertia m1 m2 l1 s1 s2 I1 I2 (theta2 t)).mulVec ![a1, a2] =
        ![tau1 t, tau2 t] -
        armCoriolis m2 l1 s2 (theta2 t) (omega1 t) (omega2 t) -
        armDampingLi.mulVec ![omega1 t, omega2 t] -
        g • armGravity m1 m2 l1 s1 s2 (theta1 t) (theta2 t)) →
    HasDerivAt
      (fun s => (1 / 2) * dotProduct ![omega1 s, omega2 s]
          ((armInertia m1 m2 l1 s1 s2 I1 I2 (theta2 s)).mulVec ![omega1 s, omega2 s]) +
        armPotential m1 m2 l1 s1 s2 g (theta1 s) (theta2 s))
      (dotProduct ![omega1 t, omega2 t] ![tau1 t, tau2 t] -
        dotProduct ![omega1 t, omega2 t] (armDampingLi.mulVec ![omega1 t, omega2 t])) t ∧
    0 ≤ dotProduct ![omega1 t, omega2 t] (armDampingLi.mulVec ![omega1 t, omega2 t])) ∧
  (∀ u theta : ℝ,
    0 ≤ armSigmaTilde theta ∧ armSigmaTilde theta ≤ 1 ∧
    |armEffectiveTorque u theta| ≤ |u| ∧
    0 ≤ u * armEffectiveTorque u theta)

theorem nonvacuous :
    ∃ tauS k V0 Vinf : ℝ,
      0 < tauS ∧ -1 < k ∧ Vinf < V0 ∧
      l2IntegralPrintedL731 k V0 Vinf = 50 * l2IntegralTrue tauS k V0 Vinf := by
  refine ⟨2 / 100, 10, 1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold l2IntegralPrintedL731 l2IntegralTrue
  norm_num

end BioProblems.SpikingRNNStableLocalLearning
