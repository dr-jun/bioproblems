import Mathlib

/-!
# Probabilistic Inference in Discrete Spaces in Networks of LIF Neurons

Formal specification for Dimitri Probst, Mihai A. Petrovici, Ilja Bytschok,
Johannes Bill, Dejan Pecevski, Johannes Schemmel, and Karlheinz Meier (2015),
*Frontiers in Computational Neuroscience* 9:13 (DOI:10.3389/fncom.2015.00013),
arXiv:1410.5212 (`q-bio.NC`).

Anchored verbatim to `paper.tex`:
1. Bayesian-network-to-Boltzmann-machine reduction (L128-L168, L309-L317): exact 2nd-order
   factor encoding, exact $n$-th-order auxiliary-variable MRF marginalization, finite-$M$
   Hamming-distance Boltzmann marginalization and $M \to \infty$ convergence, $\mu$-shifted
   log-domain positivity, and formal refutation of two verbatim published errata:
   - `L138`: printed $\Psi_k^{\mathbf{z}_k}(1) = \Phi_k(\mathbf{z}_k)$ shifts the marginal to
     $\Phi_k(\mathbf{Z}_k) + 1 \neq \Phi_k(\mathbf{Z}_k)$ (requires $\Phi_k - 1$, matching `L167`);
   - `L150` (`eq:boltzmann`): spurious factor $1/2$ in $\frac{1}{2}\mathbf{z}^T\mathbf{V}\mathbf{x}$
     leaves uncancelled $-\frac{1}{2} L^1(\mathbf{z}_k) M_{\mathrm{exc}}$, collapsing every nonzero
     configuration's auxiliary factor to $1 \neq \Phi_k(\mathbf{z}_k)$ as $M \to \infty$.
2. Abstract neural sampling (L199-L229, L285, L297-L300): logistic Neural Computability Condition
   (NCC), Boltzmann log-odds derivation, exact stationary distribution and strict detailed-balance
   violation for the non-reversible $\tau$-step refractory Markov chain ($\tau \ge 2$), renewal-reward
   LIF activation bounds, and formal refutation of the verbatim published 16-fold scaling-factor
   erratum at `L300` (printed $\alpha = 4 [\mathrm{d}\tilde\sigma/\mathrm{d}u_{\mathrm{eff}}]^{-1} = 16\alpha$
   vs. exact $\alpha = \frac{1}{4}[\mathrm{d}\tilde\sigma/\mathrm{d}u_{\mathrm{eff}}]^{-1}$).
3. Conductance-based LIF dynamics in the high-conductance state (L267, L274, L328, L335-L338):
   exact steady-state effective potential and leak-potential bias translation with formal refutation
   of verbatim printed `L328` (`bias_lif`, inverted ratio $g_l/\langle g^{\mathrm{tot}}\rangle$ and
   omitted background reversal offset, including concrete Table 1 noisy-parameter counterexample),
   exact ODE solution, positivity, peak time, and decay of the double-exponential HCS PSP kernel
   `L335-L338`, and formal refutation of the verbatim printed `L274` positive-exponent synaptic
   current $\exp(+(t-t_s)/\tau^{\mathrm{syn}})$ (which diverges to $+\infty$ and drives a blowing-up PSP).
4. PSP area-matching weight translation & synaptic shaping (L344, L349-L353, L366-L374, L379-L386,
   L399, Tab. 2): exact definite integral proving $w_{ki} = \beta W_{ki}$ matches rectangular PSP area,
   sign preservation and exact high-conductance limit $\tau_{\mathrm{eff}} \to 0^+$, Tsodyks-Markram
   renewing-synapse invariance $g_n = w$ across arbitrary spike trains, unimodality and boundary
   properties of the alpha-shaped PSP kernel, and exact tail cancellation for interneuron chains (mLIF).
5. Cognitive inference & sampling-quality metrics (L455-L487, L563-L574): Knill-Kersten Bayesian
   network normalization, marginal independence $Z_1 \perp Z_4$, exact determinant characterization
   of "explaining away" $P(Z_1=1\mid Z_3=1,Z_4=0) > P(Z_1=1\mid Z_3=1,Z_4=1)$, Gibbs' inequality and
   zero characterization for normalized KL divergence $D_{\mathrm{KL}}^{\mathrm{norm}}(q\|p)$, and
   exact mean $1/2$ and strictly decreasing variance $1/(4(2\eta+1))$ of the symmetric 2D Dirichlet
   (Beta) conditional-probability prior.
-/

namespace BioProblems.LIFNetworkDiscreteInference

/-! ### Section 1: Bayesian-to-Boltzmann Reduction & Auxiliary Variables (L138-L168, L309-L317) -/

/-- Binary-to-real embedding `false ↦ 0, true ↦ 1`. -/
def b2r (b : Bool) : ℝ := if b then 1 else 0

/-- Second-order Boltzmann interaction weight `W_{Z_{ki}, Z_{kj}}` (L155-L156). -/
noncomputable def secondOrderW (Φ : Bool → Bool → ℝ) : ℝ :=
  Real.log ((Φ false false * Φ true true) / (Φ false true * Φ true false))

/-- Second-order Boltzmann bias `b_{Z_{k1}}` (L165-L166). -/
noncomputable def secondOrderB1 (Φ : Bool → Bool → ℝ) : ℝ :=
  Real.log (Φ true false / Φ false false)

/-- Second-order Boltzmann bias `b_{Z_{k2}}` (L165-L166). -/
noncomputable def secondOrderB2 (Φ : Bool → Bool → ℝ) : ℝ :=
  Real.log (Φ false true / Φ false false)

/-- Pairwise consistency potential `χ_{ki}^{z_k}(Z_{ki}, X_k^{z_k}) = 1 - X(1 - δ_{Z,z})` (L144). -/
def chiConstraint (Z z x : Bool) : ℝ :=
  1 - b2r x * (1 - if Z = z then 1 else 0)

/-- Corrected auxiliary first-order potential `Ψ(1) = Φ - 1, Ψ(0) = 1` consistent with L167. -/
def auxPotentialTrue (phiVal : ℝ) (x : Bool) : ℝ :=
  if x then phiVal - 1 else 1

/-- Verbatim printed L138 auxiliary first-order potential `Ψ(1) = Φ, Ψ(0) = 1`. -/
def auxPotentialPrintedL138 (phiVal : ℝ) (x : Bool) : ℝ :=
  if x then phiVal else 1

/-- Binary `L^1` norm `L^1(z_k) = ∑_i z_{ki}` (L167, L170). -/
def l1Norm {n : ℕ} (z : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, b2r (z i)

/-- Hamming distance between two binary principal configurations `Z, z ∈ {0,1}^n`. -/
def hammingDist {n : ℕ} (Z z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => Z i ≠ z i).card

/-- Principal-to-auxiliary coupling `∑_i Z_{ki} V_{Z_{ki}, X_k^{z_k}}` (L158-L160). -/
def auxCouplingV {n : ℕ} (Mexc Minh : ℝ) (Z z : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, b2r (Z i) * (if z i then Mexc else Minh)

/-- Auxiliary bias `a_{X_k^{z_k}} = log(Φ_k(z_k) - 1) - L^1(z_k) * M_exc` (L167). -/
noncomputable def auxBiasA {n : ℕ} (Mexc : ℝ) (Φ : (Fin n → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  Real.log (Φ z - 1) - l1Norm z * Mexc

/-- Exact finite-`M` marginal over all `2^n` auxiliary variables using corrected `+ z^T V x`
    (with `M_exc = M, M_inh = -M` as in L309). -/
noncomputable def auxMarginalTrue {n : ℕ} (M : ℝ) (Φ : (Fin n → Bool) → ℝ)
    (Z : Fin n → Bool) : ℝ :=
  ∏ z : Fin n → Bool, (1 + Real.exp (auxCouplingV M (-M) Z z + auxBiasA M Φ z))

/-- Matching auxiliary marginal factor under verbatim printed L150 `(1/2) z^T V x`. -/
noncomputable def auxMatchingFactorPrintedL150 {n : ℕ} (M : ℝ) (Φ : (Fin n → Bool) → ℝ)
    (z : Fin n → Bool) : ℝ :=
  1 + Real.exp ((1 / 2 : ℝ) * auxCouplingV M (-M) z z + auxBiasA M Φ z)

/-- Logarithm argument `μ * Φ / Φ_min - 1` of the shifted auxiliary bias (L315). -/
noncomputable def shiftedAuxBiasArg (μ Φ Φmin : ℝ) : ℝ :=
  μ * (Φ / Φmin) - 1

/-! ### Section 2: Neural Computability, Refractory Markov Chain & Scaling (L199-L229, L285-L300) -/

/-- Logistic neural activation function `σ(v) = 1 / (1 + exp(-v))` (L216). -/
noncomputable def logistic (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-v))

/-- Shifted/scaled LIF sigmoidal activation `σ̃(u_eff) = σ((u_eff - ⟨u⟩_0) / α)` (L297). -/
noncomputable def lifSigmoid (α u0 u : ℝ) : ℝ :=
  logistic ((u - u0) / α)

/-- Boltzmann energy `(1/2) z^T W z + z^T b` over `K` binary neurons (L150, L228). -/
noncomputable def boltzmannEnergy {K : ℕ} (W : Fin K → Fin K → ℝ) (b : Fin K → ℝ) (z : Fin K → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin K, ∑ j : Fin K, W i j * b2r (z i) * b2r (z j)) +
    ∑ i : Fin K, b i * b2r (z i)

/-- Single-neuron discrete refractory Markov kernel on `ζ ∈ {0, 1, ..., τ}` (L218-L223):
    from `ζ ∈ {0, 1}`, spike to `τ` with probability `σ(v - log τ)` and transition to `0`
    otherwise; from `ζ ≥ 2`, decrement deterministically to `ζ - 1`. -/
noncomputable def refractoryKernel (τ : ℕ) (v : ℝ) (i j : Fin (τ + 1)) : ℝ :=
  let q := logistic (v - Real.log (τ : ℝ))
  if i.1 ≤ 1 then
    if j.1 = τ then q else if j.1 = 0 then 1 - q else 0
  else
    if j.1 + 1 = i.1 then 1 else 0

/-- Stationary distribution `π` of the `τ`-step refractory Markov chain:
    `π(0) = 1 - σ(v)` and `π(m) = σ(v) / τ` for `m ∈ {1, ..., τ}`. -/
noncomputable def refractoryStationary (τ : ℕ) (v : ℝ) (i : Fin (τ + 1)) : ℝ :=
  if i.1 = 0 then 1 - logistic v else logistic v / (τ : ℝ)

/-- Renewal-reward LIF burst activation `p(Z_k = 1)` (L285). -/
noncomputable def lifBurstActivation {N : ℕ} (P T : Fin N → ℝ) (τref : ℝ) : ℝ :=
  (∑ n : Fin N, ((n.1 + 1 : ℕ) : ℝ) * P n * τref) /
    (∑ n : Fin N, P n * (((n.1 + 1 : ℕ) : ℝ) * τref + T n))

/-- Exact activation scaling recovery `α = (1/4) * [dσ̃/du_eff(⟨u⟩_0)]⁻¹`. -/
noncomputable def alphaFromSlopeTrue (slope : ℝ) : ℝ :=
  (1 / 4 : ℝ) * slope⁻¹

/-- Verbatim printed L300 scaling formula `4 * [dσ̃/du_eff(⟨u⟩_0)]⁻¹` (16-fold overestimate). -/
noncomputable def alphaFromSlopePrintedL300 (slope : ℝ) : ℝ :=
  4 * slope⁻¹

/-! ### Section 3: Conductance-Based LIF Steady State & HCS PSP Kernel (L267, L274, L328, L335-L338) -/

/-- Exact steady-state effective membrane potential `u_eff` of conductance-based LIF (L267). -/
noncomputable def lifSteadyStateU (gl gExc gInh El EExc EInh : ℝ) : ℝ :=
  (gl * El + gExc * EExc + gInh * EInh) / (gl + gExc + gInh)

/-- Exact leak-potential bias translation `E_l` solving `lifSteadyStateU = u_eff^b`. -/
noncomputable def biasLeakTrue (gl gExc gInh EExc EInh uEffB : ℝ) : ℝ :=
  ((gl + gExc + gInh) / gl) * uEffB - (gExc * EExc + gInh * EInh) / gl

/-- Verbatim printed L328 (`bias_lif`) formula `E_l = u_eff^b * (g_l / ⟨g^tot⟩)`. -/
noncomputable def biasLeakPrintedL328 (gl gTot uEffB : ℝ) : ℝ :=
  uEffB * (gl / gTot)

/-- Corrected decaying exponential synaptic conductance kernel `exp(-t / τ_syn)` (L338, L383). -/
noncomputable def synKernelTrue (τsyn t : ℝ) : ℝ :=
  Real.exp (-t / τsyn)

/-- Verbatim printed L274 synaptic conductance kernel `exp(+t / τ_syn)` (missing minus sign). -/
noncomputable def synKernelPrintedL274 (τsyn t : ℝ) : ℝ :=
  Real.exp (t / τsyn)

/-- Double-exponential HCS conductance-based PSP kernel `u_PSP(t)` shifted to `t_spike = 0` (L335-L338). -/
noncomputable def condPSP (Cm τeff τsyn w dE t : ℝ) : ℝ :=
  (w * dE) / (Cm * (1 / τsyn - 1 / τeff)) *
    (Real.exp (-t / τeff) - Real.exp (-t / τsyn))

/-- Exact peak time `t* = (τ_eff τ_syn / (τ_syn - τ_eff)) log(τ_syn / τ_eff)` of `condPSP`. -/
noncomputable def condPSPPeakTime (τeff τsyn : ℝ) : ℝ :=
  (τeff * τsyn / (τsyn - τeff)) * Real.log (τsyn / τeff)

/-- Exact linearized LIF PSP driven by the verbatim printed L274 growing exponential `exp(+t / τ_syn)`. -/
noncomputable def condPSPPrintedL274 (Cm τeff τsyn w dE t : ℝ) : ℝ :=
  (w * dE) / (Cm * (1 / τsyn + 1 / τeff)) *
    (Real.exp (t / τsyn) - Real.exp (-t / τeff))

/-! ### Section 4: Weight Translation `β`, Renewing Synapses, Alpha Kernel & mLIF (L344-L400, Tab. 2) -/

/-- Exact weight translation factor `β` between abstract `W_{ki}` and LIF `w_{ki}` (L349-L352). -/
noncomputable def weightTranslationBeta (α Cm τref τeff τsyn dE : ℝ) : ℝ :=
  (α * Cm * τref * (1 / τsyn - 1 / τeff)) / dE *
    (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹

/-- Tsodyks-Markram synaptic resource recovery `R_{n+1}` with `τ_facil = 0` (L379-L383). -/
noncomputable def tmRecovery (R U0 dt τrec : ℝ) : ℝ :=
  1 - (1 - R * (1 - U0)) * Real.exp (-dt / τrec)

/-- Discrete spike-to-spike sequence `(g_n, R_n)` of peak synaptic conductance and available resource
    under Tsodyks-Markram depression across arbitrary inter-spike intervals `dt : ℕ → ℝ` (L379-L386). -/
noncomputable def tmConductanceSeq (w U0 τsyn τrec : ℝ) (dt : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (w, 1)
  | n + 1 =>
    let prev := tmConductanceSeq w U0 τsyn τrec dt n
    let Rnext := tmRecovery prev.2 U0 (dt n) τrec
    (prev.1 * Real.exp (-(dt n) / τsyn) + w * U0 * Rnext, Rnext)

/-- Normalized alpha kernel base `e * s * exp(-s)` (L373). -/
noncomputable def alphaBase (s : ℝ) : ℝ :=
  Real.exp 1 * s * Real.exp (-s)

/-- Shifted/scaled alpha-shaped PSP kernel `u(t)` on `(0, (t_2 - t_1) τ_α)` (L367-L370). -/
noncomputable def alphaPSP (q1 τa t1 t : ℝ) : ℝ :=
  q1 * (alphaBase (t / τa + t1) - 1 / 2)

/-- Superposed exponential tail of an `m`-neuron interneuron chain (L399, Tab. 2). -/
noncomputable def chainTail {m : ℕ} (w tArr : Fin m → ℝ) (τsyn t : ℝ) : ℝ :=
  ∑ j : Fin m, w j * Real.exp (-(t - tArr j) / τsyn)

/-! ### Section 5: Knill-Kersten Bayesian Network, Normalized KL & Symmetric Dirichlet (L465-L574) -/

/-- Bernoulli probability mass `p` for `true` and `1 - p` for `false`. -/
def bernProb (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- Knill-Kersten joint distribution `p(Z_1, Z_2, Z_3, Z_4) = p(Z_1) p(Z_2) p(Z_3|Z_1,Z_2) p(Z_4|Z_2)` (L467). -/
def kkJoint (p1 p2 : ℝ) (q3 : Bool → Bool → ℝ) (q4 : Bool → ℝ)
    (z1 z2 z3 z4 : Bool) : ℝ :=
  bernProb p1 z1 * bernProb p2 z2 * bernProb (q3 z1 z2) z3 * bernProb (q4 z2) z4

/-- Posterior probability `p(Z_1 = 1 | Z_3 = 1, Z_4 = z_4)` of a reflectance step given sawtooth shading
    and contour `z_4` (`false` = flat/cuboid, `true` = round/cylindrical) (L470). -/
noncomputable def kkPosteriorZ1 (p1 p2 : ℝ) (q3 : Bool → Bool → ℝ) (q4 : Bool → ℝ)
    (z4 : Bool) : ℝ :=
  (∑ z2 : Bool, kkJoint p1 p2 q3 q4 true z2 true z4) /
    (∑ z1 : Bool, ∑ z2 : Bool, kkJoint p1 p2 q3 q4 z1 z2 true z4)

/-- Discrete Kullback-Leibler divergence `D_KL(q || p)` (L481). -/
noncomputable def klDiv {N : ℕ} (q p : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, q i * Real.log (q i / p i)

/-- Discrete Shannon entropy `H(p)` (L485). -/
noncomputable def shannonEntropy {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  -∑ i : Fin N, p i * Real.log (p i)

/-- Normalized KL divergence `D_KL^norm(q || p) = D_KL(q || p) / H(p)` (L477). -/
noncomputable def normKLDiv {N : ℕ} (q p : Fin N → ℝ) : ℝ :=
  klDiv q p / shannonEntropy p

/-- Multinomial Beta function `B(η_1, η_2) = Γ(η_1) Γ(η_2) / Γ(η_1 + η_2)` (L570). -/
noncomputable def betaFn (η1 η2 : ℝ) : ℝ :=
  Real.Gamma η1 * Real.Gamma η2 / Real.Gamma (η1 + η2)

/-! ### The Five Main Formal Statements -/

/-- Statement 1: Exact Bayesian-network-to-Boltzmann reduction (2nd-order factors, exact $n$-th-order
    auxiliary MRF marginalization, finite-`M` Hamming-distance Boltzmann marginalization & limit,
    `μ`-shifted bias positivity) and formal refutation of verbatim published errata at L138 and L150. -/
def StatementBoltzmannAuxiliaryReductionAndErrata : Prop :=
  (∀ Φ : Bool → Bool → ℝ, (∀ z1 z2, 0 < Φ z1 z2) →
    ∀ z1 z2 : Bool,
      Real.exp (secondOrderW Φ * b2r z1 * b2r z2 +
        secondOrderB1 Φ * b2r z1 + secondOrderB2 Φ * b2r z2) =
      Φ z1 z2 / Φ false false) ∧
  (∀ (n : ℕ) (Φ : (Fin n → Bool) → ℝ) (Z : Fin n → Bool),
    (∏ z : Fin n → Bool,
      ∑ x : Bool, auxPotentialTrue (Φ z) x * ∏ i : Fin n, chiConstraint (Z i) (z i) x) = Φ Z ∧
    (∏ z : Fin n → Bool,
      ∑ x : Bool, auxPotentialPrintedL138 (Φ z) x * ∏ i : Fin n, chiConstraint (Z i) (z i) x) =
      Φ Z + 1 ∧
    Φ Z + 1 ≠ Φ Z) ∧
  (∀ (n : ℕ) (M : ℝ) (Φ : (Fin n → Bool) → ℝ), (∀ z, 1 < Φ z) →
    ∀ Z z : Fin n → Bool,
      auxCouplingV M (-M) Z z + auxBiasA M Φ z =
        Real.log (Φ z - 1) - (hammingDist Z z : ℝ) * M) ∧
  (∀ (n : ℕ) (Φ : (Fin n → Bool) → ℝ), (∀ z, 1 < Φ z) →
    ∀ Z : Fin n → Bool,
      (∀ M : ℝ, auxMarginalTrue M Φ Z =
        Φ Z * ∏ z ∈ Finset.univ.erase Z,
          (1 + (Φ z - 1) * Real.exp (-(hammingDist Z z : ℝ) * M))) ∧
      (0 < n → ∀ M : ℝ, Φ Z < auxMarginalTrue M Φ Z) ∧
      Filter.Tendsto (fun M => auxMarginalTrue M Φ Z) Filter.atTop (nhds (Φ Z))) ∧
  (∀ (n : ℕ) (Φ : (Fin n → Bool) → ℝ), (∀ z, 1 < Φ z) →
    ∀ z : Fin n → Bool, 0 < l1Norm z →
      (∀ M : ℝ, auxMatchingFactorPrintedL150 M Φ z =
        1 + (Φ z - 1) * Real.exp (-(1 / 2 : ℝ) * l1Norm z * M)) ∧
      (∀ M : ℝ, 0 < M → auxMatchingFactorPrintedL150 M Φ z < Φ z) ∧
      Filter.Tendsto (fun M => auxMatchingFactorPrintedL150 M Φ z) Filter.atTop (nhds 1) ∧
      (1 : ℝ) ≠ Φ z) ∧
  (∀ μ Φ Φmin : ℝ, 1 < μ → 0 < Φmin → Φmin ≤ Φ →
    0 < μ - 1 ∧ μ - 1 ≤ shiftedAuxBiasArg μ Φ Φmin)

/-- Statement 2: Logistic NCC equivalence, Boltzmann log-odds derivation, exact stationarity and
    strict detailed-balance failure of the `τ`-step non-reversible refractory Markov chain,
    renewal-reward LIF burst activation bounds, and 16-fold L300 activation-scaling erratum. -/
def StatementNeuralComputabilityAndRefractoryMarkovChain : Prop :=
  (∀ v : ℝ,
    0 < logistic v ∧ logistic v < 1 ∧
    Real.log (logistic v / (1 - logistic v)) = v ∧
    HasDerivAt logistic (logistic v * (1 - logistic v)) v) ∧
  (∀ (K : ℕ) (W : Fin K → Fin K → ℝ) (b : Fin K → ℝ),
    (∀ i j, W i j = W j i) → (∀ i, W i i = 0) →
    ∀ (z : Fin K → Bool) (k : Fin K),
      let e1 := Real.exp (boltzmannEnergy W b (Function.update z k true))
      let e0 := Real.exp (boltzmannEnergy W b (Function.update z k false))
      let vk := b k + ∑ i ∈ Finset.univ.erase k, W k i * b2r (z i)
      Real.log (e1 / e0) = vk ∧ e1 / (e1 + e0) = logistic vk) ∧
  (∀ (τ : ℕ), 1 ≤ τ → ∀ v : ℝ,
    (∀ i j : Fin (τ + 1), 0 ≤ refractoryKernel τ v i j) ∧
    (∀ i : Fin (τ + 1), ∑ j : Fin (τ + 1), refractoryKernel τ v i j = 1) ∧
    (∀ i : Fin (τ + 1), 0 < refractoryStationary τ v i) ∧
    (∑ i : Fin (τ + 1), refractoryStationary τ v i = 1) ∧
    (∀ j : Fin (τ + 1),
      ∑ i : Fin (τ + 1), refractoryStationary τ v i * refractoryKernel τ v i j =
        refractoryStationary τ v j) ∧
    (∑ i ∈ Finset.univ.erase (0 : Fin (τ + 1)), refractoryStationary τ v i = logistic v) ∧
    (2 ≤ τ →
      let last : Fin (τ + 1) := ⟨τ, Nat.lt_succ_self τ⟩
      let prev : Fin (τ + 1) := ⟨τ - 1, by omega⟩
      refractoryStationary τ v prev * refractoryKernel τ v prev last <
        refractoryStationary τ v last * refractoryKernel τ v last prev)) ∧
  (∀ (N : ℕ) (P T : Fin N → ℝ) (τref : ℝ),
    0 < τref → (∀ n, 0 ≤ P n) → (∀ n, 0 ≤ T n) →
    0 < ∑ n : Fin N, P n * (((n.1 + 1 : ℕ) : ℝ) * τref + T n) →
    0 ≤ lifBurstActivation P T τref ∧
    lifBurstActivation P T τref ≤ 1 ∧
    (0 < ∑ n : Fin N, P n * T n → lifBurstActivation P T τref < 1)) ∧
  (∀ α u0 : ℝ, 0 < α →
    lifSigmoid α u0 u0 = 1 / 2 ∧
    HasDerivAt (lifSigmoid α u0) (1 / (4 * α)) u0 ∧
    alphaFromSlopeTrue (1 / (4 * α)) = α ∧
    alphaFromSlopePrintedL300 (1 / (4 * α)) = 16 * α ∧
    alphaFromSlopePrintedL300 (1 / (4 * α)) ≠ α)

/-- Statement 3: Conductance-based LIF steady-state leak translation (refuting verbatim L328
    inverted ratio & omitted background reversal offset, plus Table 1 noisy witness), exact ODE
    solution, positivity, peak time, and decay of the double-exponential HCS PSP kernel (L335-L338),
    and formal refutation of verbatim printed L274 positive-exponent synaptic current. -/
def StatementConductanceLIFBiasAndSynapticKernelErrata : Prop :=
  (∀ gl gExc gInh EExc EInh uEffB : ℝ,
    0 < gl → 0 ≤ gExc → 0 ≤ gInh →
    let gTot := gl + gExc + gInh
    let ElT := biasLeakTrue gl gExc gInh EExc EInh uEffB
    gl * (ElT - uEffB) + gExc * (EExc - uEffB) + gInh * (EInh - uEffB) = 0 ∧
    lifSteadyStateU gl gExc gInh ElT EExc EInh = uEffB ∧
    (gExc * EExc + gInh * EInh = 0 → 0 < gExc + gInh → uEffB ≠ 0 →
      lifSteadyStateU gl gExc gInh (biasLeakPrintedL328 gl gTot uEffB) EExc EInh =
        uEffB * (gl / gTot) ^ 2 ∧
      lifSteadyStateU gl gExc gInh (biasLeakPrintedL328 gl gTot uEffB) EExc EInh ≠ uEffB)) ∧
  (biasLeakTrue (1 / 5) (1 / 10) (1 / 10) 0 (-100) (-50) = -50 ∧
    lifSteadyStateU (1 / 5) (1 / 10) (1 / 10) (-50) 0 (-100) = -50 ∧
    biasLeakPrintedL328 (1 / 5) (2 / 5) (-50) = -25 ∧
    lifSteadyStateU (1 / 5) (1 / 10) (1 / 10) (-25) 0 (-100) = -(75 / 2)) ∧
  (∀ Cm gTot τsyn w dE : ℝ,
    0 < Cm → 0 < gTot → 0 < τsyn →
    let τeff := Cm / gTot
    τeff ≠ τsyn →
    condPSP Cm τeff τsyn w dE 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (condPSP Cm τeff τsyn w dE)
      ((w * dE * synKernelTrue τsyn t - gTot * condPSP Cm τeff τsyn w dE t) / Cm) t) ∧
    (0 < w * dE → ∀ t : ℝ, 0 < t → 0 < condPSP Cm τeff τsyn w dE t) ∧
    0 < condPSPPeakTime τeff τsyn ∧
    HasDerivAt (condPSP Cm τeff τsyn w dE) 0 (condPSPPeakTime τeff τsyn) ∧
    condPSP Cm τeff τsyn w dE (condPSPPeakTime τeff τsyn) =
      (w * dE * τeff / Cm) * Real.exp (-condPSPPeakTime τeff τsyn / τsyn) ∧
    Filter.Tendsto (condPSP Cm τeff τsyn w dE) Filter.atTop (nhds 0)) ∧
  (∀ Cm gTot τsyn w dE : ℝ,
    0 < Cm → 0 < gTot → 0 < τsyn →
    let τeff := Cm / gTot
    τeff ≠ τsyn →
    (∀ t : ℝ, 0 < t →
      0 < synKernelTrue τsyn t ∧ synKernelTrue τsyn t < 1 ∧ 1 < synKernelPrintedL274 τsyn t) ∧
    Filter.Tendsto (synKernelTrue τsyn) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (synKernelPrintedL274 τsyn) Filter.atTop Filter.atTop ∧
    (∀ t : ℝ, HasDerivAt (condPSPPrintedL274 Cm τeff τsyn w dE)
      ((w * dE * synKernelPrintedL274 τsyn t - gTot * condPSPPrintedL274 Cm τeff τsyn w dE t) / Cm) t) ∧
    (0 < w * dE →
      Filter.Tendsto (condPSPPrintedL274 Cm τeff τsyn w dE) Filter.atTop Filter.atTop ∧
      ∀ t : ℝ, 0 < t → condPSP Cm τeff τsyn w dE t < condPSPPrintedL274 Cm τeff τsyn w dE t))

/-- Statement 4: Exact PSP area-matching weight translation `β` (L344, L349-L353) with sign
    preservation and HCS limit `τ_eff → 0+`, Tsodyks-Markram renewing-synapse exact invariance
    across arbitrary spike trains (L379-L386), alpha-shaped PSP unimodality and bounds (L366-L374),
    and exact interneuron-chain tail cancellation (L399, Tab. 2). -/
def StatementPSPIntegralWeightTranslationAndRenewingSynapses : Prop :=
  (∀ α Cm τref τeff τsyn dE W : ℝ,
    0 < α → 0 < Cm → 0 < τref → 0 < τeff → 0 < τsyn → τeff ≠ τsyn → dE ≠ 0 →
    τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1) ≠ 0 ∧
    (1 / α) * (∫ t in (0 : ℝ)..τref,
      condPSP Cm τeff τsyn (weightTranslationBeta α Cm τref τeff τsyn dE * W) dE t) =
      W * τref ∧
    (0 < dE → 0 < weightTranslationBeta α Cm τref τeff τsyn dE) ∧
    (dE < 0 → weightTranslationBeta α Cm τref τeff τsyn dE < 0)) ∧
  (∀ α gTot τref τsyn dE : ℝ,
    0 < α → 0 < gTot → 0 < τref → 0 < τsyn → dE ≠ 0 →
    Filter.Tendsto
      (fun τeff => weightTranslationBeta α (gTot * τeff) τref τeff τsyn dE)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((α * gTot * τref) / (dE * τsyn * (1 - Real.exp (-τref / τsyn)))))) ∧
  (∀ R dt τsyn : ℝ, tmRecovery R 1 dt τsyn = 1 - Real.exp (-dt / τsyn)) ∧
  (∀ (w τsyn : ℝ) (dt : ℕ → ℝ) (n : ℕ), (tmConductanceSeq w 1 τsyn τsyn dt n).1 = w) ∧
  ((∀ s : ℝ, alphaBase s ≤ 1 ∧ (s ≠ 1 → alphaBase s < 1)) ∧
    alphaBase 1 = 1 ∧
    StrictMonoOn alphaBase (Set.Icc 0 1) ∧
    StrictAntiOn alphaBase (Set.Ici 1) ∧
    (∀ q1 τa t1 t2 : ℝ,
      0 < q1 → 0 < τa → 0 < t1 → t1 < 1 → 1 < t2 →
      alphaBase t1 = 1 / 2 → alphaBase t2 = 1 / 2 →
      alphaPSP q1 τa t1 0 = 0 ∧
      alphaPSP q1 τa t1 ((t2 - t1) * τa) = 0 ∧
      alphaPSP q1 τa t1 ((1 - t1) * τa) = q1 / 2 ∧
      ∀ t : ℝ, 0 < t → t < (t2 - t1) * τa →
        0 < alphaPSP q1 τa t1 t ∧ alphaPSP q1 τa t1 t ≤ q1 / 2)) ∧
  (∀ (m : ℕ) (w tArr : Fin m → ℝ) (tLast τsyn : ℝ), τsyn ≠ 0 →
    let wLast := -chainTail w tArr τsyn tLast
    ∀ t : ℝ, chainTail w tArr τsyn t + wLast * Real.exp (-(t - tLast) / τsyn) = 0)

/-- Statement 5: Knill-Kersten Bayesian network normalization, marginal independence `Z_1 ⊥ Z_4`,
    exact determinant characterization of explaining away (L455-L470), Gibbs' inequality and zero
    characterization for normalized KL divergence (L477-L486), and exact mean/variance monotonicity
    of the symmetric 2D Dirichlet prior (L565-L574). -/
def StatementKnillKerstenExplainingAwayAndNormalizedKL : Prop :=
  (∀ p1 p2 : ℝ, ∀ q3 : Bool → Bool → ℝ, ∀ q4 : Bool → ℝ,
    (∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool,
      kkJoint p1 p2 q3 q4 z1 z2 z3 z4) = 1 ∧
    (∀ z1 z4 : Bool,
      (∑ z2 : Bool, ∑ z3 : Bool, kkJoint p1 p2 q3 q4 z1 z2 z3 z4) =
        bernProb p1 z1 * (∑ z2 : Bool, bernProb p2 z2 * bernProb (q4 z2) z4))) ∧
  (∀ p1 p2 r0 r1 s0 s1 c0 c1 : ℝ,
    0 < p1 → p1 < 1 → 0 < p2 → p2 < 1 →
    0 < r0 → r0 < 1 → 0 < r1 → r1 < 1 →
    0 < s0 → s0 < 1 → 0 < s1 → s1 < 1 →
    0 < c0 → c0 < 1 → 0 < c1 → c1 < 1 →
    let q3 : Bool → Bool → ℝ := fun z1 z2 =>
      if z2 then (if z1 then s1 else s0) else (if z1 then r1 else r0)
    let q4 : Bool → ℝ := fun z2 => if z2 then c1 else c0
    (kkPosteriorZ1 p1 p2 q3 q4 false > kkPosteriorZ1 p1 p2 q3 q4 true ↔
      0 < (c1 - c0) * (r1 * s0 - r0 * s1))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ p q : Fin N → ℝ,
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin N, p i = 1) → (∑ i : Fin N, q i = 1) →
    0 < shannonEntropy p ∧ 0 ≤ klDiv q p ∧ 0 ≤ normKLDiv q p ∧
    (normKLDiv q p = 0 ↔ q = p)) ∧
  (∀ η : ℝ, 0 < η →
    betaFn (η + 1) η / betaFn η η = 1 / 2 ∧
    betaFn (η + 2) η / betaFn η η = (η + 1) / (2 * (2 * η + 1)) ∧
    betaFn (η + 2) η / betaFn η η - (betaFn (η + 1) η / betaFn η η) ^ 2 =
      1 / (4 * (2 * η + 1)) ∧
    ∀ η2 : ℝ, η < η2 → 1 / (4 * (2 * η2 + 1)) < 1 / (4 * (2 * η + 1)))

/-- Non-vacuity witness using the paper's Table 1 noisy conductance-based LIF parameters
    (`g_l = 0.2 μS, g_exc = g_inh = 0.1 μS, E_exc = 0 mV, E_inh = -100 mV, u_eff = -50 mV`)
    and scaling parameter `α = 1`, witnessing both exact steady-state recovery and the L328/L300
    errata simultaneously. -/
theorem nonvacuous :
    ∃ gl gExc gInh α : ℝ,
      0 < gl ∧ 0 < gExc ∧ 0 < gInh ∧ 0 < α ∧
      lifSteadyStateU gl gExc gInh (biasLeakTrue gl gExc gInh 0 (-100) (-50)) 0 (-100) = -50 ∧
      lifSteadyStateU gl gExc gInh (biasLeakPrintedL328 gl (gl + gExc + gInh) (-50)) 0 (-100) =
        -(75 / 2) ∧
      alphaFromSlopeTrue (1 / (4 * α)) = α ∧
      alphaFromSlopePrintedL300 (1 / (4 * α)) = 16 * α := by
  refine ⟨1 / 5, 1 / 10, 1 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · unfold lifSteadyStateU biasLeakTrue; norm_num
  · unfold lifSteadyStateU biasLeakPrintedL328; norm_num
  · unfold alphaFromSlopeTrue; norm_num
  · unfold alphaFromSlopePrintedL300; norm_num

end BioProblems.LIFNetworkDiscreteInference
