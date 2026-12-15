import Mathlib

/-!
# Metastable Spiking Networks in the Replica-Mean-Field (RMF) Limit

Source: Yu L, Taillefumier TO (2022), *Metastable spiking networks in the replica-mean-field limit*,
PLoS Computational Biology 18(6):e1010215 (`PMC9246178`, `PMID:35714155`,
DOI `10.1371/journal.pcbi.1010215`).

We formalize the core mathematical structure of Yu & Taillefumier's replica-mean-field (RMF)
framework for linear Hawkes and nonlinear linear-exponential-reset (LER) spiking networks
(Eqs. 1–24) and audit a typographical omission in Eq. (13):

1. **Linear Hawkes RMF Exact Stationary Rate, Spectral Stability & Finite-Size Variance**
   (`TargetLinearHawkesRMF`, Eqs. 3 & 5):
   For a homogeneous `K`-neuron (`K ≥ 2`) excitatory Hawkes network with relaxation time `τ > 0`,
   spontaneous rate `h > 0`, and synaptic weight `μ ≥ 0`, the stationary rate equation
   `β = h + τ (K - 1) μ β` admits a unique positive equilibrium
   `β* = h / (1 - τ (K - 1) μ)` if and only if the spectral stability condition `τ (K - 1) μ < 1`
   holds (and no nonnegative fixed point exists when `τ (K - 1) μ ≥ 1`). Moreover, `β*` strictly
   exceeds `h` for `μ > 0`, has positive derivative `τ (K - 1) h / (1 - τ (K - 1) μ)²`, diverges
   to `+∞` as `μ → (τ (K - 1))⁻¹⁻`, and yields strictly positive RMF intensity variance
   `V[λ] = (τ / 2)(K - 1) μ² β* > 0` (unlike the deterministic thermodynamic mean-field limit,
   which erroneously predicts zero intensity variance).
2. **LER MGF Delay-Differential Equation & Eq. (13) Erratum Audit**
   (`TargetLERMomentGeneratingAndEq13Audit`, Eqs. 6, 12–14):
   From the exponential rate `λ(t) = h exp(a x(t))` (Eq. 6), the spike-weighted MGF identity is
   `λ(t) exp(u x(t)) = h exp((u + a) x(t))`, formally exposing the missing baseline factor `h` in
   the published Eq. (13) (`E[λ e^{u x}] = E[e^{a x} e^{u x}] = L(u + a)` holds only when `h = 1`,
   while `h` is properly restored in Eqs. 12 and 14). We also verify the exact zero-input constant
   solution `L(u) ≡ 1` (`β = h`) and the exact zero-baseline (`h = 0`) homogeneous ODE solution
   `L(u) = q(u) / q(0)` of Eq. (14).
3. **Low-Baseline Self-Consistent Lambert-W Saddle-Node Metastability & Up/Down Contrast**
   (`TargetLowBaselineMetastabilityAndContrast`, Eqs. 22 & 24):
   For the low-baseline excitatory RMF fixed-point equation `β = h exp(w β)` (`w > 0`, Eq. 22),
   `g_w(β) = β exp(-w β)` attains its unique global maximum `h_c = 1 / (e w)` at `β_c = 1 / w`,
   has derivative `(1 - w β) exp(-w β)`, and decays to `0` as `β → +∞`. This establishes a sharp
   saddle-node bifurcation at `h_c = 1 / (e w)`: zero fixed points (runaway excitation) for
   `h > h_c`, a unique critical fixed point `β = 1 / w` at `h = h_c`, and **exactly two** positive
   fixed points `β_down ∈ (0, 1/w)` (locally stable Down state, multiplier `w β_down < 1`) and
   `β_up ∈ (1/w, ∞)` (unstable separatrix, multiplier `w β_up > 1`) for `0 < h < h_c`. Finally,
   the bistability contrast observable `Δ` (Eq. 24) lies strictly in `(-1, 1)`, vanishes iff up
   and down total rates coincide, and is positively scale-invariant.
-/

namespace BioProblems.Statements.ReplicaMeanFieldMetastableSpiking

/-- Right-hand side of the homogeneous linear Hawkes RMF rate equation (Eq. 3). -/
def hawkesRHS (h τ mu : ℝ) (K : ℕ) (β : ℝ) : ℝ :=
  h + τ * ((K : ℝ) - 1) * mu * β

/-- Closed-form stationary firing rate `β* = h / (1 - τ (K - 1) μ)` (Eq. 3). -/
noncomputable def hawkesRate (h τ mu : ℝ) (K : ℕ) : ℝ :=
  h / (1 - τ * ((K : ℝ) - 1) * mu)

/-- RMF stationary intensity variance `V[λ] = (τ / 2) (K - 1) μ² β*` (Eq. 5). -/
noncomputable def hawkesVariance (h τ mu : ℝ) (K : ℕ) : ℝ :=
  (τ / 2) * ((K : ℝ) - 1) * mu ^ 2 * hawkesRate h τ mu K

/-- Exponential firing intensity `λ(x) = h exp(a x)` of an LER neuron (Eq. 6). -/
noncomputable def lerIntensity (h a x : ℝ) : ℝ :=
  h * Real.exp (a * x)

/-- Residual of the stationary LER MGF delay-differential equation (Eq. 14). -/
noncomputable def mgfResidual (τ h a : ℝ) (V L L' : ℝ → ℝ) (u : ℝ) : ℝ :=
  L' u / τ - (V u / u) * L u + h * ((L (u + a) - L a) / u)

/-- Lambert-W kernel `g_w(β) = β exp(-w β)` governing the low-baseline RMF fixed-point equation
`β = h exp(w β)` (Eq. 22). -/
noncomputable def lambertKernel (w β : ℝ) : ℝ :=
  β * Real.exp (-(w * β))

/-- Critical baseline firing rate `h_c(w) = 1 / (e w)` at the saddle-node bifurcation. -/
noncomputable def criticalBaseline (w : ℝ) : ℝ :=
  1 / (Real.exp 1 * w)

/-- Bistability bifurcation contrast observable `Δ` (Eq. 24). -/
noncomputable def contrastDelta (bEu bIu bEd bId : ℝ) : ℝ :=
  ((bEu + bIu) - (bEd + bId)) / ((bEu + bIu) + (bEd + bId))

/-- Target 1: Homogeneous linear Hawkes RMF equilibrium, spectral stability threshold
`τ (K - 1) μ < 1`, exact weight sensitivity derivative, critical blow-up, and positive RMF
intensity variance (Eqs. 3 & 5). -/
def TargetLinearHawkesRMF : Prop :=
  (∀ (h τ mu : ℝ) (K : ℕ), 0 < h → 0 < τ → 2 ≤ K → 0 ≤ mu →
    τ * ((K : ℝ) - 1) * mu < 1 →
    0 < hawkesRate h τ mu K ∧
    (∀ β : ℝ, hawkesRHS h τ mu K β = β ↔ β = hawkesRate h τ mu K) ∧
    (0 < mu → h < hawkesRate h τ mu K ∧ 0 < hawkesVariance h τ mu K) ∧
    HasDerivAt (fun m => hawkesRate h τ m K)
      (τ * ((K : ℝ) - 1) * h / (1 - τ * ((K : ℝ) - 1) * mu) ^ 2) mu) ∧
  (∀ (h τ mu : ℝ) (K : ℕ), 0 < h → 0 < τ → 2 ≤ K → 0 ≤ mu →
    1 ≤ τ * ((K : ℝ) - 1) * mu →
    ∀ β : ℝ, 0 ≤ β → hawkesRHS h τ mu K β ≠ β) ∧
  (∀ (h τ : ℝ) (K : ℕ), 0 < h → 0 < τ → 2 ≤ K →
    let muCrit := 1 / (τ * ((K : ℝ) - 1))
    Filter.Tendsto (fun m => hawkesRate h τ m K)
      (nhdsWithin muCrit (Set.Iio muCrit)) Filter.atTop)

/-- Target 2: LER exponential intensity MGF shift identity exposing the Eq. (13) missing-`h`
erratum, exact zero-input constant solution `L ≡ 1`, and exact zero-baseline (`h = 0`) ODE
solution `L(u) = q(u) / q(0)` of Eq. (14). -/
def TargetLERMomentGeneratingAndEq13Audit : Prop :=
  (∀ (h a u x : ℝ),
    lerIntensity h a x * Real.exp (u * x) = h * Real.exp ((u + a) * x) ∧
    (lerIntensity h a x * Real.exp (u * x) = Real.exp ((u + a) * x) ↔ h = 1)) ∧
  (∀ (τ h a u : ℝ), τ ≠ 0 → u ≠ 0 →
    mgfResidual τ h a (fun _ => 0) (fun _ => 1) (fun _ => 0) u = 0) ∧
  (∀ (τ a u : ℝ) (V q : ℝ → ℝ), τ ≠ 0 → u ≠ 0 → q 0 ≠ 0 →
    HasDerivAt q ((τ * V u / u) * q u) u →
    HasDerivAt (fun x => q x / q 0) ((τ * V u / u) * (q u / q 0)) u ∧
    mgfResidual τ 0 a V (fun x => q x / q 0) (fun x => (τ * V x / x) * (q x / q 0)) u = 0)

/-- Target 3: Exact saddle-node metastability threshold `h_c = 1 / (e w)` for the low-baseline
RMF equation `β = h exp(w β)` (Eq. 22) and structural bounds of the contrast observable `Δ`
(Eq. 24). -/
def TargetLowBaselineMetastabilityAndContrast : Prop :=
  (∀ (w β : ℝ), 0 < w →
    HasDerivAt (lambertKernel w) ((1 - w * β) * Real.exp (-(w * β))) β) ∧
  (∀ (w : ℝ), 0 < w →
    lambertKernel w (1 / w) = criticalBaseline w ∧
    (∀ β : ℝ, 0 ≤ β → β ≠ 1 / w → lambertKernel w β < criticalBaseline w) ∧
    Filter.Tendsto (lambertKernel w) Filter.atTop (nhds 0)) ∧
  (∀ (w h : ℝ), 0 < w → criticalBaseline w < h →
    ∀ β : ℝ, 0 ≤ β → β < h * Real.exp (w * β)) ∧
  (∀ (w : ℝ), 0 < w →
    ∀ β : ℝ, 0 ≤ β → (β = criticalBaseline w * Real.exp (w * β) ↔ β = 1 / w)) ∧
  (∀ (w h : ℝ), 0 < w → 0 < h → h < criticalBaseline w →
    (∃! βd : ℝ, 0 < βd ∧ βd < 1 / w ∧ βd = h * Real.exp (w * βd)) ∧
    (∃! βu : ℝ, 1 / w < βu ∧ βu = h * Real.exp (w * βu)) ∧
    (∀ βd : ℝ, 0 < βd → βd < 1 / w → βd = h * Real.exp (w * βd) →
      h * w * Real.exp (w * βd) < 1) ∧
    (∀ βu : ℝ, 1 / w < βu → βu = h * Real.exp (w * βu) →
      1 < h * w * Real.exp (w * βu))) ∧
  (∀ (bEu bIu bEd bId c : ℝ),
    0 < bEu → 0 < bIu → 0 < bEd → 0 < bId → 0 < c →
    -1 < contrastDelta bEu bIu bEd bId ∧ contrastDelta bEu bIu bEd bId < 1 ∧
    (contrastDelta bEu bIu bEd bId = 0 ↔ bEu + bIu = bEd + bId) ∧
    (0 < contrastDelta bEu bIu bEd bId ↔ bEd + bId < bEu + bIu) ∧
    contrastDelta (c * bEu) (c * bIu) (c * bEd) (c * bId) = contrastDelta bEu bIu bEd bId)

/-- Non-vacuity witness using realistic biophysical parameters from Yu & Taillefumier (2022):
`K = 10` neurons, `τ = 1/10`, `h = 1/10`, `μ = 1/2` (giving `τ(K-1)μ = 9/20 < 1`,
`β* = 2/11 > h`, `V[λ] = 9/440 > 0`), and low-baseline bistable regime `w = 1`, `h = 1/5 < 1/e`. -/
theorem nonvacuous :
    let K : ℕ := 10
    let τ : ℝ := 1 / 10
    let h : ℝ := 1 / 10
    let mu : ℝ := 1 / 2
    let w : ℝ := 1
    let hLow : ℝ := 1 / 5
    2 ≤ K ∧ 0 < τ ∧ 0 < h ∧ 0 < mu ∧
    τ * ((K : ℝ) - 1) * mu < 1 ∧
    hawkesRate h τ mu K = 2 / 11 ∧
    hawkesVariance h τ mu K = 9 / 440 ∧
    0 < w ∧ 0 < hLow ∧ hLow < criticalBaseline w := by
  dsimp only
  unfold hawkesVariance hawkesRate criticalBaseline
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have he : Real.exp 1 < 3 := by
    have h1 := Real.exp_one_lt_d9
    linarith
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [mul_one, lt_div_iff₀ hepos]
  linarith

end BioProblems.Statements.ReplicaMeanFieldMetastableSpiking
