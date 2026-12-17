import Mathlib

/-!
# Firing Rate Homeostasis and Linear Stability of Recurrent Neural Networks under Alzheimer's Synapse Loss

Source: Bachmann C, Tetzlaff T, Duarte R, Morrison A (2020),
*Firing rate homeostasis counteracts changes in stability of recurrent neural networks caused by
synapse loss in Alzheimer's disease*,
*PLoS Computational Biology* 16(8):e1007790, DOI `10.1371/journal.pcbi.1007790`, `PMC7505475`.

We formalize the mean-field LIF recurrent neural network stability model (Eqs. 1–2, 7, 12, 14–18)
and prove three main theorem groups, including a published-formula audit:

1. **Exact Gaussian Structural-Plasticity Homeostasis Curve** (`TargetStructuralPlasticityHomeostasis`):
   For Eq. (1) `dz/dt = κ_lh [2 exp(-((C - ξ_lh) / ζ_lh)²) - 1]` with `ξ_lh = (η_lh + ε_lh)/2`,
   `ζ_lh = (ε_lh - η_lh) / (2 √(ln 2))`, `κ_lh > 0`, and `η_lh < ε_lh`:
   - `dz/dt = 0` iff `C = η_lh` or `C = ε_lh`;
   - `dz/dt > 0` iff `η_lh < C < ε_lh`, and `dz/dt < 0` iff `C < η_lh` or `C > ε_lh`;
   - `dz/dt` achieves its unique strict global maximum `κ_lh` at the midpoint `C = ξ_lh`.
2. **Exact Spectral Radius Decomposition, External-Noise Bound & Synapse-Loss Variance Amplification**
   (`TargetSpectralRadiusAndHomeostaticAmplification`):
   For Eqs. (7), (15), (17)–(18) at equal homeostatic firing rate `ν_E* = ν_I* = ν* > 0`:
   - `ρ² = (η² / (ν* τ_m)) · [(N_E/N) σ_{rec,E}² / (σ_{rec,E}² + σ_X²) + (N_I/N) σ_{rec,I}² / (σ_{rec,I}² + σ_X²)]`;
   - `ρ² ≤ η² / (ν* τ_m)` for all `σ_X² ≥ 0`, with exact equality (Eq. 18) **iff** `σ_X² = 0`;
   - Under Alzheimer's EE synapse loss `K_EE ↦ s K_EE` (`0 < s < 1`) with TSCA-preserving homeostatic
     upscaling `J_EE ↦ J_EE / s` (Eq. 2: `K_EE' J_EE' = K_EE J_EE`), the recurrent excitatory variance
     amplifies by `1/s > 1` (`K_EE' J_EE'² = (1/s) K_EE J_EE² > K_EE J_EE²`), so whenever external
     Poisson drive variance `σ_X² > 0`, `ρ²(s)` **strictly increases** toward `η² / (ν* τ_m)`.
3. **Published Eq. (15) Text Audit on Excitatory Connectivity Variance `v_E`**
   (`TargetPublishedVarianceDenominatorAudit`):
   Immediately below Eq. (15), the paper defines
   `v_E = w_EE² K_EE N_E / (N N_E) + w_IE² K_IE N_I / (N N_I)` and
   `v_I = w_EI² K_EI N_E / (N N_I) + w_II² K_II N_I / (N N_I)` and asserts `ρ² = N_E v_E + N_I v_I`.
   Because the second denominator of `v_E` prints `N N_I` instead of `N N_E`,
   `N_E v_E^{printed} + N_I v_I - ρ²_{Eq.(15)} = K_IE w_IE² (N_E - N_I) / (N_E + N_I)`,
   which equals `(3/5) K_IE w_IE² > 0` at the paper's cortical parameters `N_E = 1000, N_I = 250`
   (a `4×` inflation of the `IE` contribution in `N_E v_E`). Replacing `N N_I` with `N N_E` in the
   second term of `v_E` restores `N_E v_E^{corr} + N_I v_I = ρ²_{Eq.(15)}` identically.
-/

noncomputable section

namespace BioProblems.Statements.AlzheimerHomeostasisRNNStability

/-- Gaussian structural-plasticity growth curve `dz/dt` (Eq. 1). -/
def zDot (kappa eta_lh eps_lh ca : ℝ) : ℝ :=
  let xi := (eta_lh + eps_lh) / 2
  let zeta := (eps_lh - eta_lh) / (2 * Real.sqrt (Real.log 2))
  kappa * (2 * Real.exp (-((ca - xi) / zeta) ^ 2) - 1)

/-- Recurrent excitatory and inhibitory input current variances (Eq. 7, at `ν_E = ν_I = ν`). -/
def sigRecE2 (K_EE K_EI J_EE J_EI nu tau_m : ℝ) : ℝ :=
  (K_EE * J_EE ^ 2 + K_EI * J_EI ^ 2) * nu * tau_m

def sigRecI2 (K_IE K_II J_IE J_II nu tau_m : ℝ) : ℝ :=
  (K_IE * J_IE ^ 2 + K_II * J_II ^ 2) * nu * tau_m

/-- Exact mean-field squared spectral radius `ρ²` from Eq. (17) at `ν_E* = ν_I* = ν*`. -/
def rhoSqExact (N_E N_I K_EE K_EI K_IE K_II J_EE J_EI J_IE J_II nu tau_m eta sigX2 : ℝ) : ℝ :=
  let sE := sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2
  let sI := sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2
  (1 / (N_E + N_I)) *
    (eta ^ 2 * N_E * (K_EE * J_EE ^ 2 + K_EI * J_EI ^ 2) / sE +
     eta ^ 2 * N_I * (K_IE * J_IE ^ 2 + K_II * J_II ^ 2) / sI)

/-- Eq. (15) squared spectral radius in terms of effective weights `w_pq`. -/
def rhoSqEq15 (N_E N_I K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II : ℝ) : ℝ :=
  (1 / (N_E + N_I)) *
    (K_EE * N_E * w_EE ^ 2 + K_IE * N_I * w_IE ^ 2 +
     K_EI * N_E * w_EI ^ 2 + K_II * N_I * w_II ^ 2)

/-- Printed excitatory/inhibitory connectivity variances below Eq. (15). -/
def vE_printed (N_E N_I K_EE K_IE w_EE w_IE : ℝ) : ℝ :=
  w_EE ^ 2 * (K_EE * N_E / ((N_E + N_I) * N_E)) +
  w_IE ^ 2 * (K_IE * N_I / ((N_E + N_I) * N_I))

def vI_formula (N_E N_I K_EI K_II w_EI w_II : ℝ) : ℝ :=
  w_EI ^ 2 * (K_EI * N_E / ((N_E + N_I) * N_I)) +
  w_II ^ 2 * (K_II * N_I / ((N_E + N_I) * N_I))

/-- Corrected excitatory connectivity variance `v_E^{corr}` with denominator `N N_E`. -/
def vE_corr (N_E N_I K_EE K_IE w_EE w_IE : ℝ) : ℝ :=
  w_EE ^ 2 * (K_EE * N_E / ((N_E + N_I) * N_E)) +
  w_IE ^ 2 * (K_IE * N_I / ((N_E + N_I) * N_E))

/-- Target 1: Exact equilibria, sign regions, and strict global maximum of Eq. (1). -/
def TargetStructuralPlasticityHomeostasis : Prop :=
  ∀ kappa eta_lh eps_lh ca : ℝ,
    0 < kappa → eta_lh < eps_lh →
    (zDot kappa eta_lh eps_lh ca = 0 ↔ (ca = eta_lh ∨ ca = eps_lh)) ∧
    (0 < zDot kappa eta_lh eps_lh ca ↔ (eta_lh < ca ∧ ca < eps_lh)) ∧
    (zDot kappa eta_lh eps_lh ca < 0 ↔ (ca < eta_lh ∨ eps_lh < ca)) ∧
    zDot kappa eta_lh eps_lh ((eta_lh + eps_lh) / 2) = kappa ∧
    (ca ≠ (eta_lh + eps_lh) / 2 → zDot kappa eta_lh eps_lh ca < kappa)

/-- Target 2: Exact external-noise decomposition, Eq. (18) iff condition, and TSCA-preserving
    synapse-loss variance amplification theorem. -/
def TargetSpectralRadiusAndHomeostaticAmplification : Prop :=
  ∀ N_E N_I K_EE K_EI K_IE K_II J_EE J_EI J_IE J_II nu tau_m eta sigX2 : ℝ,
    0 < N_E → 0 < N_I → 0 < K_EE → 0 < K_EI → 0 < K_IE → 0 < K_II →
    J_EE ≠ 0 → J_EI ≠ 0 → J_IE ≠ 0 → J_II ≠ 0 →
    0 < nu → 0 < tau_m → 0 < eta → 0 ≤ sigX2 →
    let sE := sigRecE2 K_EE K_EI J_EE J_EI nu tau_m
    let sI := sigRecI2 K_IE K_II J_IE J_II nu tau_m
    let rho2 := rhoSqExact N_E N_I K_EE K_EI K_IE K_II J_EE J_EI J_IE J_II nu tau_m eta sigX2
    let bound := eta ^ 2 / (nu * tau_m)
    rho2 = bound * ((N_E / (N_E + N_I)) * (sE / (sE + sigX2)) +
                    (N_I / (N_E + N_I)) * (sI / (sI + sigX2))) ∧
    rho2 ≤ bound ∧
    (rho2 = bound ↔ sigX2 = 0) ∧
    (∀ s : ℝ, 0 < s → s < 1 →
      (s * K_EE) * (J_EE / s) = K_EE * J_EE ∧
      (s * K_EE) * (J_EE / s) ^ 2 = (1 / s) * (K_EE * J_EE ^ 2) ∧
      K_EE * J_EE ^ 2 < (s * K_EE) * (J_EE / s) ^ 2 ∧
      (0 < sigX2 →
        rho2 < rhoSqExact N_E N_I (s * K_EE) K_EI K_IE K_II (J_EE / s) J_EI J_IE J_II
                 nu tau_m eta sigX2))

/-- Target 3: Exact algebraic audit of the `v_E` denominator typo below Eq. (15) and its cortical
    4:1 (`N_E = 1000, N_I = 250`) consequence. -/
def TargetPublishedVarianceDenominatorAudit : Prop :=
  (∀ N_E N_I K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II : ℝ,
    0 < N_E → 0 < N_I →
    N_E * vE_corr N_E N_I K_EE K_IE w_EE w_IE +
      N_I * vI_formula N_E N_I K_EI K_II w_EI w_II =
      rhoSqEq15 N_E N_I K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II ∧
    N_E * vE_printed N_E N_I K_EE K_IE w_EE w_IE +
      N_I * vI_formula N_E N_I K_EI K_II w_EI w_II -
      rhoSqEq15 N_E N_I K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II =
      K_IE * w_IE ^ 2 * (N_E - N_I) / (N_E + N_I)) ∧
  (∀ K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II : ℝ,
    0 < K_IE → w_IE ≠ 0 →
    1000 * vE_printed 1000 250 K_EE K_IE w_EE w_IE +
      250 * vI_formula 1000 250 K_EI K_II w_EI w_II -
      rhoSqEq15 1000 250 K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II =
      (3 / 5) * K_IE * w_IE ^ 2 ∧
    0 < (3 / 5 : ℝ) * K_IE * w_IE ^ 2)

/-- Non-vacuity witness: Bachmann et al. (2020) cortical network (`N_E = 1000, N_I = 250`,
    `K_EE = K_IE = 100`, `K_EI = K_II = 25`, `g = 6`, `τ_m = 0.02 s`). -/
theorem nonvacuous :
    ∃ N_E N_I K_EE K_EI K_IE K_II J_EE J_EI J_IE J_II nu tau_m eta sigX2 : ℝ,
      0 < N_E ∧ 0 < N_I ∧ 0 < K_EE ∧ 0 < K_EI ∧ 0 < K_IE ∧ 0 < K_II ∧
      J_EE ≠ 0 ∧ J_EI ≠ 0 ∧ J_IE ≠ 0 ∧ J_II ≠ 0 ∧
      0 < nu ∧ 0 < tau_m ∧ 0 < eta ∧ 0 < sigX2 ∧
      N_E = 1000 ∧ N_I = 250 ∧ J_EI = -6 * J_EE := by
  refine ⟨1000, 250, 100, 25, 100, 25, 1, -6, 1, -6, 5, 1 / 50, 1 / 10, 1, ?_⟩
  norm_num

end BioProblems.Statements.AlzheimerHomeostasisRNNStability
