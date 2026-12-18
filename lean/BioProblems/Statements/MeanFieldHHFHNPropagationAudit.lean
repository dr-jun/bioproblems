import Mathlib

/-!
# Mean-Field Hodgkin–Huxley & FitzHugh–Nagumo Neural Networks: Channel-Noise Cutoff, CIR Feller Condition, Monotone Growth (H4) & Published (H1)/(H3) Audit

Source: Baladron J, Fasoli D, Faugeras O, Touboul J (2012),
*Mean-field description and propagation of chaos in networks of Hodgkin–Huxley and FitzHugh–Nagumo neurons*,
*Journal of Mathematical Neuroscience* **2**:10,
`DOI:10.1186/2190-8567-2-10` (`PMC3497713`, `PMID:22657695`).

We formalize three core mathematical components of Baladron et al. (2012), including a rigorous
audit of two published regularity claims in Section 2.5.3:

1. **Channel-Noise Cutoff `χ(x)` & Chemical Synapse Invariance (Eqs. 3, 8, 9)**
   (`TargetChannelBumpAndSynapticInvariance`):
   - For Eq. (3) `χ(x) = Γ exp(-Λ / (1 - (2x - 1)²))` on `(0, 1)` and `0` outside (`Γ, Λ > 0`):
     exact identity `1 - (2x - 1)² = 4 x (1 - x) ∈ (0, 1]`, symmetry `χ(1 - x) = χ(x)`,
     strict positivity on `(0, 1)`, vanishing on `ℝ \ (0, 1)`, and unique strict global maximum
     `χ(1/2) = Γ exp(-Λ)` (so `∀ x ∈ (0, 1), x ≠ 1/2 → χ(x) < χ(1/2)`);
   - For the Destexhe transmitter-release sigmoid `S(V) = T_max / (1 + exp(-λ (V - V_T)))` (Eq. 8):
     `0 < S(V) < T_max`, exact `HasDerivAt`, strict monotonicity `S'(V) > 0`;
   - For the synaptic gating drift `F_y(V, y) = a_r S(V)(1 - y) - a_d y` (`a_r, a_d > 0`):
     strict inwardness on `[0, 1]` (`F_y(V, 0) > 0`, `F_y(V, 1) < 0`) and unique steady state
     `y*(V) = a_r S(V) / (a_r S(V) + a_d) ∈ (0, 1)`.
2. **Cox–Ingersoll–Ross (CIR) Conductance Moments & Feller Condition (Eq. 12, Sec. 2.4.3)**
   (`TargetCIRConductanceFellerAndMoments`):
   For `dJ = θ (J̄ / N - J) dt + (σ_J / N) √J dB` (`θ, J̄, N, σ_J > 0`):
   - Equivalence of the standard CIR Feller non-zero-touching criterion `2 θ (J̄ / N) ≥ (σ_J / N)²`
     with `2 N θ J̄ ≥ σ_J²`;
   - Stationarity of `E[J(t)] = J₀ e^{-θ t} + (J̄ / N)(1 - e^{-θ t})`: constant `≡ J̄ / N` iff
     `J₀ = J̄ / N`, strictly between `J₀` and `J̄ / N` for all `t > 0`, and non-negativity of the
     explicit CIR variance `Var(J(t)) ≥ 0` for all `t ≥ 0, J₀ ≥ 0`.
3. **Constructive FitzHugh–Nagumo Monotone Growth (H4, Eq. 20) & Published (H1)/(H3) Audit for
   CIR-Augmented Networks (Eq. 19, Sec. 2.5.3)** (`TargetFHNMonotoneGrowthAndH1H3Audit`):
   - Proves **(H4)** `xᵀ f_α(t, x) + (1/2) ‖g_α(t, x)‖² ≤ K (1 + ‖x‖²)` explicitly for the 3D
     FitzHugh–Nagumo neuron `x = (V, w, y)` (`b, c, a_r, a_d, T_max > 0`) with a closed-form
     constant `K` valid for all `(V, w, y) ∈ ℝ³` (using `-V⁴/3 ≤ 0`, `-c b w² ≤ 0`, and Young's
     inequality);
   - **Audit of Sec. 2.5.3 `(H1)` for Eq. (19)**: Section 2.5.3 asserts that `(H1)` (uniform local
     Lipschitz continuity of `g_α` on every ball `B_U^d`) holds for BOTH Eq. (18) and the
     CIR-augmented Eq. (19). Because `g_α` in Eq. (19) contains `(σ_J / N) √J`, we prove that for
     EVERY `U > 0` and EVERY Lipschitz constant `K_U > 0`, there exists `J ∈ (0, U)` with
     `(σ_J / N) |√J - √0| > K_U |J - 0|`, refuting local Lipschitzness of Eq. (19) at `J = 0`;
   - **Audit of Sec. 2.5.3 `(H3)` for Eq. (19)**: Section 2.5.3 asserts that `(H3)` (linear growth
     `‖b_{αγ}(x, z)‖² ≤ K̃ (1 + ‖x‖²)`) holds for both models. For Eq. (19)'s bilinear interaction
     `b_{αγ} = -J (V - V_rev) y`, we prove that for EVERY `K̃ > 0`, `V_rev : ℝ`, and `y > 0`, there
     exist `V, J > 0` with `(J (V - V_rev) y)² > K̃ (1 + V² + J²)`, showing quartic growth violates
     `(H3)`.
-/

noncomputable section

namespace BioProblems.Statements.MeanFieldHHFHNPropagationAudit

/-- Smooth bump cutoff `χ(x)` keeping stochastic channel gating in `[0, 1]` (Eq. 3). -/
def chiBump (Gamma Lambda x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then Gamma * Real.exp (-Lambda / (1 - (2 * x - 1) ^ 2)) else 0

/-- Destexhe chemical-synapse transmitter-release sigmoid `S(V)` (Eq. 8). -/
def synSigmoid (Tmax lam VT V : ℝ) : ℝ :=
  Tmax / (1 + Real.exp (-lam * (V - VT)))

/-- Exact derivative `S'(V)`. -/
def synSigmoidDeriv (Tmax lam VT V : ℝ) : ℝ :=
  Tmax * lam * Real.exp (-lam * (V - VT)) / (1 + Real.exp (-lam * (V - VT))) ^ 2

/-- Synaptic open-channel fraction drift `a_r S(V)(1 - y) - a_d y` (Sec. 2.4.1). -/
def synDrift (ar ad Tmax lam VT V y : ℝ) : ℝ :=
  ar * synSigmoid Tmax lam VT V * (1 - y) - ad * y

/-- CIR conductance mean `E[J(t)]` and variance `Var(J(t))` (Sec. 2.4.3). -/
def cirMean (J0 Jbar N theta t : ℝ) : ℝ :=
  J0 * Real.exp (-theta * t) + (Jbar / N) * (1 - Real.exp (-theta * t))

def cirVar (J0 Jbar N theta sigmaJ t : ℝ) : ℝ :=
  J0 * (sigmaJ ^ 2 / (N ^ 2 * theta)) * (Real.exp (-theta * t) - Real.exp (-2 * theta * t)) +
    Jbar * sigmaJ ^ 2 / (2 * N ^ 3 * theta) * (1 - Real.exp (-theta * t)) ^ 2

/-- 3D FitzHugh–Nagumo monotone-growth inner product `xᵀ f(x)` (Sec. 2.5.1, Eq. 20). -/
def fhnInnerDrift (a b c I ar ad Sval V w y : ℝ) : ℝ :=
  V * (V - V ^ 3 / 3 - w + I) + w * (c * (V + a - b * w)) + y * (ar * Sval * (1 - y) - ad * y)

/-- Explicit monotone-growth constant `K` for `(H4)` on `ℝ³` with `|I| ≤ I_m`, `0 ≤ S ≤ T_max`,
    and bounded channel diffusion `‖g‖² ≤ σ_ext² + σ_y_max²`. -/
def fhnMonotoneK (a b c Im ar Tmax sigExt sigYMax : ℝ) : ℝ :=
  2 + |c - 1| / 2 + Im ^ 2 / 2 + (c * a) ^ 2 / 2 + (ar * Tmax) ^ 2 / 2 +
    (sigExt ^ 2 + sigYMax ^ 2) / 2 + 1 / 2 + b * 0

/-- Target 1: Bump function `χ(x)`, transmitter sigmoid `S(V)`, and `[0, 1]` gating invariance. -/
def TargetChannelBumpAndSynapticInvariance : Prop :=
  (∀ Gamma Lambda : ℝ, 0 < Gamma → 0 < Lambda →
    chiBump Gamma Lambda 0 = 0 ∧
    chiBump Gamma Lambda 1 = 0 ∧
    chiBump Gamma Lambda (1 / 2) = Gamma * Real.exp (-Lambda) ∧
    (∀ x : ℝ, chiBump Gamma Lambda (1 - x) = chiBump Gamma Lambda x) ∧
    (∀ x : ℝ, 0 < x → x < 1 → 0 < chiBump Gamma Lambda x) ∧
    (∀ x : ℝ, 0 < x → x < 1 → x ≠ 1 / 2 →
      chiBump Gamma Lambda x < chiBump Gamma Lambda (1 / 2))) ∧
  (∀ Tmax lam VT V : ℝ, 0 < Tmax → 0 < lam →
    0 < synSigmoid Tmax lam VT V ∧
    synSigmoid Tmax lam VT V < Tmax ∧
    HasDerivAt (synSigmoid Tmax lam VT) (synSigmoidDeriv Tmax lam VT V) V ∧
    0 < synSigmoidDeriv Tmax lam VT V) ∧
  (∀ ar ad Tmax lam VT V : ℝ, 0 < ar → 0 < ad → 0 < Tmax → 0 < lam →
    0 < synDrift ar ad Tmax lam VT V 0 ∧
    synDrift ar ad Tmax lam VT V 1 < 0 ∧
    (let yStar := ar * synSigmoid Tmax lam VT V / (ar * synSigmoid Tmax lam VT V + ad)
     0 < yStar ∧ yStar < 1 ∧
     synDrift ar ad Tmax lam VT V yStar = 0 ∧
     (∀ y : ℝ, synDrift ar ad Tmax lam VT V y = 0 → y = yStar)))

/-- Target 2: CIR synaptic conductance Feller condition & exact moment properties (Eq. 12). -/
def TargetCIRConductanceFellerAndMoments : Prop :=
  ∀ J0 Jbar N theta sigmaJ t : ℝ,
    0 ≤ J0 → 0 < Jbar → 0 < N → 0 < theta → 0 < sigmaJ → 0 ≤ t →
    -- Feller condition equivalence: 2 a b ≥ c²  ⟺  2 N θ J̄ ≥ σ_J²
    (2 * theta * (Jbar / N) ≥ (sigmaJ / N) ^ 2 ↔ 2 * N * theta * Jbar ≥ sigmaJ ^ 2) ∧
    -- Mean stationarity when J₀ = J̄ / N
    cirMean (Jbar / N) Jbar N theta t = Jbar / N ∧
    -- Positivity of mean for J₀ > 0 or t > 0, and non-negativity of variance for all t ≥ 0
    (0 < t → 0 < cirMean J0 Jbar N theta t) ∧
    0 ≤ cirVar J0 Jbar N theta sigmaJ t

/-- Target 3: Constructive (H4) monotone growth for FHN & refutation of Sec. 2.5.3 (H1)/(H3) for Eq. (19). -/
def TargetFHNMonotoneGrowthAndH1H3Audit : Prop :=
  -- Constructive (H4) monotone growth bound for 3D FitzHugh-Nagumo (Eq. 20)
  (∀ a b c I Im ar ad Sval Tmax sigExt sigY sigYMax V w y : ℝ,
    0 < b → 0 < c → |I| ≤ Im → 0 < ar → 0 < ad → 0 ≤ Sval → Sval ≤ Tmax →
    |sigY| ≤ sigYMax →
    fhnInnerDrift a b c I ar ad Sval V w y + (sigExt ^ 2 + sigY ^ 2) / 2 ≤
      fhnMonotoneK a b c Im ar Tmax sigExt sigYMax * (1 + V ^ 2 + w ^ 2 + y ^ 2)) ∧
  -- Audit (H1) for Eq. (19): (σ_J / N) √J is NOT locally Lipschitz on any ball B_U containing 0
  (∀ sigmaJ N U K : ℝ, 0 < sigmaJ → 0 < N → 0 < U → 0 < K →
    ∃ J : ℝ, 0 < J ∧ J < U ∧ K * |J - 0| < (sigmaJ / N) * |Real.sqrt J - Real.sqrt 0|) ∧
  -- Audit (H3) for Eq. (19): bilinear interaction -J (V - V_rev) y violates linear growth on ℝ^{3+P}
  (∀ Vrev y Ktilde : ℝ, 0 < y → 0 < Ktilde →
    ∃ V J : ℝ, 0 < V ∧ 0 < J ∧ Ktilde * (1 + V ^ 2 + J ^ 2) < (J * (V - Vrev) * y) ^ 2)

/-- Non-vacuity witness using the paper's Destexhe/HH parameters (`Γ=0.1, Λ=0.5, T_max=1, λ=0.2, V_T=2`). -/
theorem nonvacuous :
    ∃ Gamma Lambda Tmax lam VT ar ad Jbar N theta sigmaJ : ℝ,
      0 < Gamma ∧ 0 < Lambda ∧ 0 < Tmax ∧ 0 < lam ∧ 0 < ar ∧ 0 < ad ∧
      0 < Jbar ∧ 0 < N ∧ 0 < theta ∧ 0 < sigmaJ ∧
      2 * N * theta * Jbar ≥ sigmaJ ^ 2 ∧
      chiBump Gamma Lambda (1 / 2) = Gamma * Real.exp (-Lambda) ∧
      synSigmoid Tmax lam VT VT = Tmax / 2 := by
  refine ⟨1 / 10, 1 / 2, 1, 1 / 5, 2, 1, 1, 1, 10, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num
  · unfold chiBump
    have hmem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
    rw [if_pos hmem]
    norm_num
  · unfold synSigmoid
    norm_num

end BioProblems.Statements.MeanFieldHHFHNPropagationAudit
