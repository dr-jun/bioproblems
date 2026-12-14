import Mathlib

/-!
# Critical Brain Dynamics, Baseline-Invariant Temporal Correlations & Heterogeneous Perturbations

Source: Müller PM, Miron G, Holtkamp M, Meisel C (2025), *Critical dynamics predicts cognitive
performance and provides a common framework for heterogeneous mechanisms impacting cognition*,
Proceedings of the National Academy of Sciences (PNAS) 122(14):e2417117122 (`PMC12002245`,
`PMID:40178891`, DOI `10.1073/pnas.2417117122`).

We formalize the core mathematical structure of the parsimonious branching neural network model
and temporal-correlation (TC) measure (Materials and Methods, *TCs Calculation* & *Neural Network
Modeling*):

1. **Gaussian Distance Coupling & Clipped Branching Mean-Field Phase Transition**
   (`TargetGaussianKernelAndClippedBranching`):
   The spatial Gaussian coupling profile `G(r; σ) = exp(-r² / (2 σ²))` (`σ = 4`) lies in `(0, 1]`,
   attains `G(0; σ) = 1`, has exact derivative `-(r / σ²) G(r; σ)`, and is strictly decreasing in
   distance `r ≥ 0`. The clipped branching activation probability
   `p(x) = max 0 (min 1 x)` maps `ℝ → [0, 1]`, is monotone and 1-Lipschitz nonexpansive, and drives
   the mean-field branching recursion `m_{t+1} = p(λ m_t)` with sharp phase transition at `λ = 1`:
   - Subcritical (`0 < λ < 1`): unique fixed point `m* = 0` on `[0, 1]`, exact geometric decay
     `m_t = λ^t m_0 → 0` (`Filter.Tendsto`).
   - Critical (`λ = 1`): continuum of neutral fixed points `m* ∈ [0, 1]`.
   - Supercritical (`λ > 1`): unique positive fixed point `m* = 1` on `[0, 1]`, reached in finite
     steps from any `m_0 > 0`.
2. **Baseline-Invariant Lag-1 Temporal Correlation & Critical Divergence**
   (`TargetTemporalCorrelationBaselineInvarianceAndDivergence`):
   For exponential autocorrelation decay `A(b, λ, k) = (1 - b) λ^k + b` with baseline `b ∈ [0, 1)`
   and subcritical control parameter `λ ∈ (0, 1)`, excluding lag 0 and measuring the time at which
   `A` drops below half the difference between the lag-1 value `A(1)` and baseline `b` gives
   `tcLag1(λ) = 1 - log 2 / log λ`, which solves `A(b, λ, tcLag1 λ) = b + (A(b, λ, 1) - b) / 2`
   **identically independent of baseline `b`**. Moreover, `tcLag1(λ) = tcLag0(λ) + 1 > 1`, is
   strictly increasing with exact derivative `log 2 / (λ (log λ)²) > 0`, and diverges to `+∞`
   (`Filter.Tendsto ... Filter.atTop`) as `λ → 1⁻`.
3. **Unified TC Shortening by Antiseizure Medications (ASMs) & Slow-Wave Sleep (SWS)**
   (`TargetPerturbationDisruptionASMAndSWS`):
   Reducing outgoing excitatory weights by factor `f_exc ∈ (0, 1)` (ASM mechanism) shifts the
   balanced E/I branching eigenvalue `λ_ASM(f_exc) = f_exc λ_E - λ_I` downward, pushing a critical
   network (`λ_E - λ_I = 1`) strictly subcritical with strictly shorter `tcLag1`. Introducing SWS
   quiescent off-periods with probability `p_Off ∈ (0, 1)` scales effective activity propagation to
   `λ_SWS = (1 - p_Off) λ < λ`, strictly shortening `tcLag1` for every `λ ∈ (0, 1)`. Combining ASM
   and SWS compounds strictly below either factor alone, mathematically explaining why heterogeneous
   clinical factors converge onto the single criticality-distance axis `tcLag1`.
-/

namespace BioProblems.Statements.CriticalBrainTemporalCorrelations

/-- Distance-dependent Gaussian synaptic coupling profile `G(r; σ) = exp(-r² / (2 σ²))`. -/
noncomputable def gaussianKernel (σ r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2) / (2 * σ ^ 2))

/-- Clipped linear activation probability `p(x) = 0` if `x < 0`, `1` if `x > 1`, else `x`. -/
def clip01 (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- Mean-field branching step `m ↦ clip01 (λ * m)`. -/
def branchingStep (lam m : ℝ) : ℝ :=
  clip01 (lam * m)

/-- Exponential autocorrelation function with additive baseline `b`: `A(b, λ, k) = (1 - b) λ^k + b`. -/
noncomputable def autocorr (b lam k : ℝ) : ℝ :=
  (1 - b) * Real.rpow lam k + b

/-- Lag-0 half-maximum temporal correlation `TC_0(λ) = -log 2 / log λ`. -/
noncomputable def tcLag0 (lam : ℝ) : ℝ :=
  -(Real.log 2) / Real.log lam

/-- Lag-1 half-maximum temporal correlation `TC_1(λ) = 1 - log 2 / log λ` (excluding lag 0 per
PNAS 2025 Methods *TCs Calculation*). -/
noncomputable def tcLag1 (lam : ℝ) : ℝ :=
  1 - Real.log 2 / Real.log lam

/-- Effective branching control parameter under ASM excitatory scaling `f_exc`:
`λ_ASM(λ_E, λ_I, f_exc) = f_exc λ_E - λ_I`. -/
def lambdaASM (lamE lamI fExc : ℝ) : ℝ :=
  fExc * lamE - lamI

/-- Effective branching control parameter under SWS off-period probability `p_Off`:
`λ_SWS(λ, p_Off) = (1 - p_Off) λ`. -/
def lambdaSWS (lam pOff : ℝ) : ℝ :=
  (1 - pOff) * lam

/-- Target 1: Gaussian spatial coupling properties, clipped activation properties (range,
piecewise characterization, monotonicity, 1-Lipschitz), and sharp mean-field phase transition
at `λ = 1`. -/
def TargetGaussianKernelAndClippedBranching : Prop :=
  (∀ (σ r : ℝ), 0 < σ →
    0 < gaussianKernel σ r ∧ gaussianKernel σ r ≤ 1 ∧ gaussianKernel σ 0 = 1 ∧
    HasDerivAt (gaussianKernel σ) (-(r / σ ^ 2) * gaussianKernel σ r) r) ∧
  (∀ (σ r1 r2 : ℝ), 0 < σ → 0 ≤ r1 → r1 < r2 →
    gaussianKernel σ r2 < gaussianKernel σ r1) ∧
  (∀ (x y : ℝ),
    0 ≤ clip01 x ∧ clip01 x ≤ 1 ∧
    (x ≤ 0 → clip01 x = 0) ∧
    (0 ≤ x → x ≤ 1 → clip01 x = x) ∧
    (1 ≤ x → clip01 x = 1) ∧
    (x ≤ y → clip01 x ≤ clip01 y) ∧
    |clip01 x - clip01 y| ≤ |x - y|) ∧
  (∀ (lam : ℝ), 0 < lam → lam < 1 →
    (∀ m : ℝ, 0 ≤ m → m ≤ 1 → (branchingStep lam m = m ↔ m = 0)) ∧
    (∀ m0 : ℝ, 0 ≤ m0 → m0 ≤ 1 →
      (∀ t : ℕ, (branchingStep lam)^[t] m0 = lam ^ t * m0) ∧
      Filter.Tendsto (fun t : ℕ => (branchingStep lam)^[t] m0) Filter.atTop (nhds 0))) ∧
  (∀ m : ℝ, 0 ≤ m → m ≤ 1 → branchingStep 1 m = m) ∧
  (∀ (lam : ℝ), 1 < lam →
    (∀ m : ℝ, 0 < m → m ≤ 1 → (branchingStep lam m = m ↔ m = 1)) ∧
    (∀ m0 : ℝ, 0 < m0 → m0 ≤ 1 → ∃ N : ℕ, 1 ≤ lam ^ N * m0))

/-- Target 2: Exact baseline-invariant lag-1 half-maximum temporal correlation `tcLag1(λ)`,
strict monotonicity, exact derivative, critical divergence `tcLag1(λ) → +∞` as `λ → 1⁻`,
and exact `+1` shift relative to lag-0 `tcLag0(λ)`. -/
def TargetTemporalCorrelationBaselineInvarianceAndDivergence : Prop :=
  (∀ (b lam : ℝ), 0 ≤ b → b < 1 → 0 < lam → lam < 1 →
    autocorr b lam (tcLag1 lam) = b + (autocorr b lam 1 - b) / 2 ∧
    tcLag1 lam = tcLag0 lam + 1 ∧
    1 < tcLag1 lam) ∧
  (∀ (lam : ℝ), 0 < lam → lam < 1 →
    HasDerivAt tcLag1 (Real.log 2 / (lam * (Real.log lam) ^ 2)) lam) ∧
  (∀ (lam1 lam2 : ℝ), 0 < lam1 → lam1 < lam2 → lam2 < 1 →
    tcLag1 lam1 < tcLag1 lam2) ∧
  Filter.Tendsto tcLag1 (nhdsWithin 1 (Set.Iio 1)) Filter.atTop

/-- Target 3: Unified disruption of critical dynamics and temporal correlations by ASMs
(excitatory scaling `f_exc`), SWS (off-periods `p_Off`), and their combined action. -/
def TargetPerturbationDisruptionASMAndSWS : Prop :=
  (∀ (lamE lamI f1 f2 : ℝ), 0 < lamE → 0 ≤ lamI → lamE - lamI = 1 →
    0 < lambdaASM lamE lamI f1 → f1 < f2 → f2 < 1 →
    lambdaASM lamE lamI f1 < lambdaASM lamE lamI f2 ∧
    lambdaASM lamE lamI f2 < 1 ∧
    tcLag1 (lambdaASM lamE lamI f1) < tcLag1 (lambdaASM lamE lamI f2)) ∧
  (∀ (lam pOff : ℝ), 0 < lam → lam < 1 → 0 < pOff → pOff < 1 →
    0 < lambdaSWS lam pOff ∧ lambdaSWS lam pOff < lam ∧
    tcLag1 (lambdaSWS lam pOff) < tcLag1 lam) ∧
  (∀ (lam p1 p2 : ℝ), 0 < lam → lam < 1 → 0 < p1 → p1 < p2 → p2 < 1 →
    tcLag1 (lambdaSWS lam p2) < tcLag1 (lambdaSWS lam p1)) ∧
  (∀ (lamE lamI fExc pOff : ℝ), 0 < lamE → 0 ≤ lamI → lamE - lamI = 1 →
    0 < lambdaASM lamE lamI fExc → fExc < 1 → 0 < pOff → pOff < 1 →
    0 < lambdaSWS (lambdaASM lamE lamI fExc) pOff ∧
    lambdaSWS (lambdaASM lamE lamI fExc) pOff < lambdaASM lamE lamI fExc ∧
    lambdaSWS (lambdaASM lamE lamI fExc) pOff < lambdaSWS 1 pOff ∧
    tcLag1 (lambdaSWS (lambdaASM lamE lamI fExc) pOff) < tcLag1 (lambdaASM lamE lamI fExc) ∧
    tcLag1 (lambdaSWS (lambdaASM lamE lamI fExc) pOff) < tcLag1 (lambdaSWS 1 pOff))

/-- Non-vacuity witness using the paper's exact spatial width `σ = 4`, 80%E/20%I balanced critical
network (`λ_E = 5/4`, `λ_I = 1/4`, `λ = λ_E - λ_I = 1`), ASM scaling `f_exc = 9/10`, and SWS
off-period probability `p_Off = 1/10`. -/
theorem nonvacuous :
    let σ : ℝ := 4
    let lamE : ℝ := 5 / 4
    let lamI : ℝ := 1 / 4
    let fExc : ℝ := 9 / 10
    let pOff : ℝ := 1 / 10
    0 < σ ∧ lamE - lamI = 1 ∧
    0 < lambdaASM lamE lamI fExc ∧ lambdaASM lamE lamI fExc < 1 ∧
    0 < lambdaSWS (lambdaASM lamE lamI fExc) pOff ∧
    lambdaSWS (lambdaASM lamE lamI fExc) pOff < lambdaASM lamE lamI fExc := by
  dsimp only
  unfold lambdaASM lambdaSWS
  norm_num

end BioProblems.Statements.CriticalBrainTemporalCorrelations
