import Mathlib

/-!
# Structured Mean-field Variational Inference and Learning in Winner-take-all Spiking Neural Networks

Formal specification for Shashwat Shukla, Hideaki Shimazaki, and Udayan Ganguly (2019),
arXiv:1911.05943 (q-bio.NC).

Encodes:
1. Variational free-energy (ELBO) decomposition and Gibbs inequality (Eq. `(1)`), exact
   score-function zero-mean identity and free-energy gradients (Eqs. `(2)-(3)`), and verbatim
   audit of two Section 2 / Section 3.1 errata: (i) the inline Bayesian surprise erratum
   `-log P_theta(x) = -sum_{h in H} log P_theta(x, h)` swapping `log` and `sum` (plus Section 1
   prose calling `-F` an upper bound rather than a lower bound on `log P_theta(x)`), and
   (ii) Eqs. `(11)-(12)` placing `1 / Z` inside `prod_{i=1}^K` without exponent `delta(z_c = i)`
   (yielding `Z^{-K}` and log-derivative `-K / Z != -1 / Z` for every `K >= 2`, contradicting
   Eqs. `(22)-(23)` even at `Z = 1`), together with Eq. `(5)/(12)` multi-child non-normalization
   `sum_i prod_{r=1}^R q_r(i) < 1` for `R >= 2`.
2. Hard-WTA softmax spiking dynamics (Eq. `(6)`), multi-compartment logarithmic-dendrite
   membrane potentials (Eqs. `(15)-(16)`), exact collapse to the continuous-time Gibbs full
   conditional (Eqs. `(17)-(18)`), simplified Markov blanket with exact co-parent/sibling
   cancellation, and additive vs exponential synaptic complexity reduction (`R * K < K ^ R`).
3. Online hard-WTA rescaled STDP learning (Eqs. `(19)-(36)`): exact normalization invariance
   (Eqs. `(30)-(31)`), probability-simplex and stationary-point preservation, and verbatim audit
   of three Section 3.2-3.3 errata: (iii) Eq. `(21)` Robbins-Monro printing `sum (xi(t))^2 = infty`
   instead of `< infty` (directly contradicted by the paper's own harmonic step size `xi(n) = 1/n`
   whose squares sum to `pi^2 / 6`), (iv) Eq. `(32)` STDP double-exponential window omitting `t`
   from both exponents (making `W(t)` constant with divergent `int_0^infty W(s) ds`), and
   (v) Eq. `(36)` bidirectional weight-mirroring contraction omitting the upper stability bound
   `e / N_r + lambda < 2` (causing strict divergence for every `lambda > 1` at `N_r = 1, e = 1`,
   while weight decay breaks Eq. `(31)`'s `Z_r^j = 1` normalization invariance by `-lambda`).
4. Soft-WTA rate-coding dynamics and feedforward belief propagation (Eqs. `(7)`, `(37)-(46)`):
   positivity, unique peak, exact unit integral, exact `L^2` norm `1 / (2 (tau_f + tau_s))`, and
   exact finite-time transient of the double-exponential EPSP kernel; Campbell steady-state mean
   invariance and `1 / lambda_0` variance scaling; and exact sum-product distributivity proving
   that logarithmic-dendrite soft-WTA circuits compute `softmaxWTA u_c i propto q_f(z_c = i)`
   (equal for `R = 1`, normalized strictly above `q_f` for `R >= 2`).
5. Soft-WTA message-passing learning (Eqs. `(47)-(55)`): exact generative M-step expectation,
   normalization preservation, and stationary-point optimality (Eqs. `(47)`, `(49)`, `(51)`);
   exact tree-BP pairwise belief identity (first line of Eqs. `(53)-(54)`) and cavity-substitution
   approximation witness (second line of Eq. `(54)`); exact steady-state independent-Poisson STDP
   expectation (Eq. `(55)`); and verbatim audit of erratum (vi) in Section 4.2: the sign-flipped
   claim `E_Q[e(x,h)] = D_KL(Q || P) > 0` above Eq. `(49)` (exact value is `log P_theta(x) - D_KL = -F <= 0`)
   and the Eq. `(48)/(50)` mean-field decoupling collapse (`E_Q[grad_phi log Q] = 0` identically
   on normalized posteriors, freezing Eq. `(50)` at `Delta phi = 0` on chains even when `-dF/dphi > 0`).
-/

namespace BioProblems.StructuredMeanFieldWTASpiking

/-- Kullback-Leibler divergence `D_KL(Q || P) = sum_h Q(h) * log(Q(h) / P(h))` (Eq. `(1)`). -/
noncomputable def klDiv {M : ℕ} (Q P : Fin M → ℝ) : ℝ :=
  ∑ h : Fin M, Q h * Real.log (Q h / P h)

/-- Variational free energy `F(x, theta, phi) = E_Q[log Q(h|x) - log P(x,h)]` (Eq. `(1)`). -/
noncomputable def freeEnergy {M : ℕ} (Q Pjoint : Fin M → ℝ) : ℝ :=
  ∑ h : Fin M, Q h * (Real.log (Q h) - Real.log (Pjoint h))

/-- Learning-signal error term `e(x, h) = log P_theta(x, h) - log Q_phi(h | x)` (Sec. 3.2). -/
noncomputable def errorTerm {M : ℕ} (Q Pjoint : Fin M → ℝ) (h : Fin M) : ℝ :=
  Real.log (Pjoint h) - Real.log (Q h)

/-- Exact Bayesian surprise `-log P_theta(x) = -log(sum_h P_theta(x, h))`. -/
noncomputable def surpriseExact {M : ℕ} (Pjoint : Fin M → ℝ) : ℝ :=
  -Real.log (∑ h : Fin M, Pjoint h)

/-- Verbatim Section 2 printed inline Bayesian surprise `-sum_h log P_theta(x, h)`
    (swapping `log` and `sum`). -/
noncomputable def surprisePrintedSec2 {M : ℕ} (Pjoint : Fin M → ℝ) : ℝ :=
  -∑ h : Fin M, Real.log (Pjoint h)

/-- Verbatim Eq. `(11)` / `(12)` per-edge factor `prod_{i=1}^K ((1 / Z) * theta_i^{delta(i=i0)})`
    with `1 / Z` placed inside `prod_i`. -/
noncomputable def eq11FactorPrinted {K : ℕ} (θ : Fin K → ℝ) (i₀ : Fin K) : ℝ :=
  ∏ i : Fin K, (1 / (∑ k : Fin K, θ k)) * (if i = i₀ then θ i else 1)

/-- Corrected Eq. `(11)` / `(12)` normalized conditional probability `theta_{i0} / Z`. -/
noncomputable def eq11FactorExact {K : ℕ} (θ : Fin K → ℝ) (i₀ : Fin K) : ℝ :=
  θ i₀ / (∑ k : Fin K, θ k)

/-- Softmax WTA firing rate `rho_c^i = exp(u_c^i) / sum_k exp(u_c^k)` (Eq. `(6)`). -/
noncomputable def softmaxWTA {K : ℕ} (u : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.exp (u i) / ∑ k : Fin K, Real.exp (u k)

/-- Basal dendrite logarithmic compression `d_{c,r}^i = log(sum_j I_r^j * phi_r^{ij})` (Eq. `(16)`). -/
noncomputable def dendriteLogOut {K : ℕ} (I : Fin K → ℝ) (φRow : Fin K → ℝ) : ℝ :=
  Real.log (∑ j : Fin K, I j * φRow j)

/-- Soma membrane potential `u_c^i = sum_r d_{c,r}^i` (Eq. `(15)`). -/
noncomputable def somaPotential {R K : ℕ} (I : Fin R → Fin K → ℝ)
    (φ : Fin R → Fin K → Fin K → ℝ) (i : Fin K) : ℝ :=
  ∑ r : Fin R, dendriteLogOut (I r) (φ r i)

/-- Rescaled generative-weight update `Delta theta_c^{ij} = delta(i=i0)*delta_pre - theta_i*delta_pre`
    (Eq. `(28)`). -/
def rescaledThetaUpdate {K : ℕ} (θ : Fin K → ℝ) (i₀ : Fin K) (δpre : ℝ) (i : Fin K) : ℝ :=
  (if i = i₀ then 1 else 0) * δpre - θ i * δpre

/-- Rescaled variational-weight update `Delta phi_r^{ij} = e * (delta(i=i0)*delta_pre - phi_i*delta_pre)`
    (Eq. `(29)`). -/
def rescaledPhiUpdate {K : ℕ} (e : ℝ) (φ : Fin K → ℝ) (i₀ : Fin K) (δpre : ℝ) (i : Fin K) : ℝ :=
  e * ((if i = i₀ then 1 else 0) * δpre - φ i * δpre)

/-- Verbatim Eq. `(32)` STDP window `W(t) = w_0 * (exp(-1/tau_a) - exp(-1/tau_b))`, omitting `t`. -/
noncomputable def stdpKernelPrintedEq32 (w0 ta tb _t : ℝ) : ℝ :=
  w0 * (Real.exp (-1 / ta) - Real.exp (-1 / tb))

/-- Double-exponential spike-response / STDP kernel `k_0 * (exp(-t/tau_f) - exp(-t/tau_s))`
    (Eq. `(7)` and corrected Eq. `(32)`). -/
noncomputable def doubleExpKernel (k0 tf ts t : ℝ) : ℝ :=
  k0 * (Real.exp (-t / tf) - Real.exp (-t / ts))

/-- Unit-integral double-exponential kernel with `k_0 = 1 / (tau_f - tau_s)` (Sec. 4.1). -/
noncomputable def unitDoubleExpKernel (tf ts t : ℝ) : ℝ :=
  doubleExpKernel (1 / (tf - ts)) tf ts t

/-- Weight-decay bidirectional mirroring update `Delta phi = (e / N_r) * (delta_c - phi) - lam * phi`
    when `delta(z_r = j) = 1` (Eq. `(35)`). -/
noncomputable def weightMirrorUpdate (e Nr lam δc φ : ℝ) : ℝ :=
  (e / Nr) * (δc - φ) - lam * φ

/-- Feedforward joint message product `prod_{r=1}^R (q(z_c = i | z_{ch(c)^r} = cfg r) * q_f(cfg r))`
    (Eq. `(37)`). -/
def bpFeedforwardJoint {R K : ℕ} (q : Fin R → Fin K → Fin K → ℝ)
    (qfChild : Fin R → Fin K → ℝ) (i : Fin K) (cfg : Fin R → Fin K) : ℝ :=
  ∏ r : Fin R, (q r i (cfg r) * qfChild r (cfg r))

/-- Factored feedforward belief-propagation marginal `prod_{r=1}^R sum_j q(i | j) * q_f(j)`
    (Eq. `(38)`). -/
def bpFeedforwardMarg {R K : ℕ} (q : Fin R → Fin K → Fin K → ℝ)
    (qfChild : Fin R → Fin K → ℝ) (i : Fin K) : ℝ :=
  ∏ r : Fin R, ∑ j : Fin K, q r i j * qfChild r j

/-- Soft-WTA rescaled generative update `Delta theta_c^{ij} = q(z_c=i, z_{pa(c)}=j) - theta_c^{ij} q(z_{pa(c)}=j)`
    (Eq. `(49)`). -/
def softThetaUpdate {K : ℕ} (qJoint : Fin K → Fin K → ℝ) (qMarg : Fin K → ℝ)
    (θ : Fin K → Fin K → ℝ) (i j : Fin K) : ℝ :=
  qJoint i j - θ i j * qMarg j

/-- Statement 1: Variational free-energy decomposition & Gibbs inequality (Eq. `(1)`),
    exact score-function zero-mean identity & free-energy gradients (Eqs. `(2)-(3)`),
    Section 2 inline Bayesian surprise erratum (`-sum log P` vs `-log sum P`),
    Eqs. `(11)-(12)` misplaced-normalization erratum (`Z^{-K}` and `-K/Z != -1/Z` for `K >= 2`),
    and Eq. `(5)/(12)` multi-child non-normalization (`sum_i prod_{r=1}^R q_r(i) < 1` for `R >= 2`). -/
def StatementFreeEnergyELBOAndLogSumErratum : Prop :=
  (∀ (M : ℕ) (Q Pjoint : Fin M → ℝ),
    0 < M → (∀ h, 0 < Q h) → (∑ h : Fin M, Q h = 1) → (∀ h, 0 < Pjoint h) →
    let Px := ∑ h : Fin M, Pjoint h
    let Ppost := fun h : Fin M => Pjoint h / Px
    freeEnergy Q Pjoint = -Real.log Px + klDiv Q Ppost ∧
    0 ≤ klDiv Q Ppost ∧
    (klDiv Q Ppost = 0 ↔ ∀ h : Fin M, Q h = Ppost h) ∧
    -Real.log Px ≤ freeEnergy Q Pjoint ∧
    freeEnergy Q Pjoint = -∑ h : Fin M, Q h * errorTerm Q Pjoint h ∧
    (Px ≤ 1 → ∑ h : Fin M, Q h * errorTerm Q Pjoint h ≤ 0)) ∧
  (∀ (M : ℕ) (Q Q' : ℝ → Fin M → ℝ) (t₀ : ℝ),
    (∀ t, ∑ h : Fin M, Q t h = 1) →
    (∀ h, HasDerivAt (fun t => Q t h) (Q' t₀ h) t₀) →
    (∀ h, Q t₀ h ≠ 0) →
    ∑ h : Fin M, Q t₀ h * (Q' t₀ h / Q t₀ h) = 0) ∧
  (∀ (M : ℕ) (Q : Fin M → ℝ) (P P' : ℝ → Fin M → ℝ) (θ₀ : ℝ),
    (∀ h, 0 < P θ₀ h) →
    (∀ h, HasDerivAt (fun θ => P θ h) (P' θ₀ h) θ₀) →
    HasDerivAt (fun θ => freeEnergy Q (P θ))
      (∑ h : Fin M, Q h * (-(P' θ₀ h / P θ₀ h))) θ₀) ∧
  (∀ (M : ℕ) (P : Fin M → ℝ) (Q Q' : ℝ → Fin M → ℝ) (φ₀ : ℝ),
    (∀ φ, ∑ h : Fin M, Q φ h = 1) →
    (∀ h, 0 < Q φ₀ h) →
    (∀ h, HasDerivAt (fun φ => Q φ h) (Q' φ₀ h) φ₀) →
    HasDerivAt (fun φ => freeEnergy (Q φ) P)
      (∑ h : Fin M, Q φ₀ h * ((Real.log (P h) - Real.log (Q φ₀ h)) * (-(Q' φ₀ h / Q φ₀ h)))) φ₀) ∧
  (∀ (M : ℕ) (Pjoint : Fin M → ℝ),
    2 ≤ M → (∀ h, 0 < Pjoint h) → (∑ h : Fin M, Pjoint h ≤ 1) →
    surpriseExact Pjoint < surprisePrintedSec2 Pjoint) ∧
  (∀ M : ℕ, 2 ≤ M →
    let Punif : Fin M → ℝ := fun _ => (1 : ℝ) / (M : ℝ)
    surpriseExact Punif = 0 ∧
    surprisePrintedSec2 Punif = (M : ℝ) * Real.log (M : ℝ) ∧
    0 < surprisePrintedSec2 Punif) ∧
  (∀ (K : ℕ) (θ : Fin K → ℝ) (i₀ : Fin K),
    2 ≤ K → (∀ i, 0 < θ i) →
    let Z := ∑ k : Fin K, θ k
    let θt := fun (t : ℝ) (i : Fin K) => if i = i₀ then t else θ i
    eq11FactorPrinted θ i₀ = θ i₀ / Z ^ K ∧
    HasDerivAt (fun t => Real.log (eq11FactorPrinted (θt t) i₀))
      (1 / θ i₀ - (K : ℝ) / Z) (θ i₀) ∧
    HasDerivAt (fun t => Real.log (eq11FactorExact (θt t) i₀))
      (1 / θ i₀ - 1 / Z) (θ i₀) ∧
    1 / θ i₀ - (K : ℝ) / Z ≠ 1 / θ i₀ - 1 / Z) ∧
  (∀ (R K : ℕ) (q : Fin R → Fin K → ℝ),
    2 ≤ R → 2 ≤ K → (∀ r i, 0 < q r i) → (∀ r, ∑ i : Fin K, q r i = 1) →
    ∑ i : Fin K, ∏ r : Fin R, q r i < 1) ∧
  (∀ R K : ℕ, 2 ≤ R → 2 ≤ K →
    ∑ _i : Fin K, ∏ _r : Fin R, ((1 : ℝ) / (K : ℝ)) = (1 / (K : ℝ)) ^ (R - 1))

/-- Statement 2: Hard-WTA softmax spiking (Eq. `(6)`), multi-compartment logarithmic-dendrite
    collapse (Eqs. `(15)-(17)`), exact continuous-time Gibbs full conditional with co-parent
    cancellation in the simplified Markov blanket (Eqs. `(17)-(18)`), and additive vs exponential
    synaptic parameter reduction (`R * K < K ^ R`). -/
def StatementHardWTAGibbsAndMarkovBlanket : Prop :=
  (∀ (K : ℕ) (u : Fin K → ℝ), 0 < K →
    (∀ i : Fin K, 0 < softmaxWTA u i) ∧
    ∑ i : Fin K, softmaxWTA u i = 1) ∧
  (∀ (R K : ℕ) (φ : Fin (R + 1) → Fin K → Fin K → ℝ) (state : Fin (R + 1) → Fin K),
    0 < K → (∀ r i j, 0 < φ r i j) →
    let I : Fin (R + 1) → Fin K → ℝ := fun r j => if j = state r then 1 else 0
    (∀ r i, dendriteLogOut (I r) (φ r i) = Real.log (φ r i (state r))) ∧
    (∀ i, Real.exp (somaPotential I φ i) = ∏ r : Fin (R + 1), φ r i (state r)) ∧
    (∀ i, softmaxWTA (somaPotential I φ) i =
      (∏ r : Fin (R + 1), φ r i (state r)) / (∑ k : Fin K, ∏ r : Fin (R + 1), φ r k (state r)))) ∧
  (∀ (R S K : ℕ) (Cext : ℝ) (sib : Fin S → ℝ) (par : Fin K → ℝ) (ch : Fin R → Fin K → ℝ),
    0 < K → 0 < Cext → (∀ s, 0 < sib s) → (∀ i, 0 < par i) → (∀ r i, 0 < ch r i) →
    let Qfull := fun i : Fin K => Cext * (∏ s : Fin S, sib s) * par i * (∏ r : Fin R, ch r i)
    let u := fun i : Fin K => Real.log (par i) + ∑ r : Fin R, Real.log (ch r i)
    ∀ i : Fin K,
      Qfull i / (∑ k : Fin K, Qfull k) =
        (par i * ∏ r : Fin R, ch r i) / (∑ k : Fin K, par k * ∏ r : Fin R, ch r k) ∧
      Qfull i / (∑ k : Fin K, Qfull k) = softmaxWTA u i) ∧
  ((∀ K R : ℕ, 3 ≤ K → 2 ≤ R → R * K < K ^ R) ∧
    (2 * 10 = 20 ∧ 10 ^ 2 = 100))

/-- Statement 3: Hard-WTA online learning (Eqs. `(19)-(36)`): rescaled gradient normalization
    invariance (Eqs. `(30)-(31)`), simplex & stationary-point preservation, and verbatim audit of
    three Section 3.2-3.3 errata: Eq. `(21)` Robbins-Monro `sum xi^2 = infty` refuted by `1/(n+1)`,
    Eq. `(32)` constant STDP window missing `t`, and Eq. `(36)` bidirectional weight-mirroring
    missing the upper stability bound `e/N_r + lambda < 2` plus weight-decay normalization drift. -/
def StatementHardWTALearningRobbinsMonroSTDPAndWeightMirroring : Prop :=
  (∀ (K : ℕ) (θ φ : Fin K → ℝ) (i₀ : Fin K) (δpre e : ℝ),
    (∑ i : Fin K, θ i = 1) → (∑ i : Fin K, φ i = 1) →
    (∑ i : Fin K, rescaledThetaUpdate θ i₀ δpre i = 0) ∧
    (∑ i : Fin K, rescaledPhiUpdate e φ i₀ δpre i = 0) ∧
    ((∀ i, 0 ≤ θ i) → (δpre = 0 ∨ δpre = 1) → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
      (∀ i, 0 ≤ θ i + ξ * rescaledThetaUpdate θ i₀ δpre i) ∧
      ∑ i : Fin K, (θ i + ξ * rescaledThetaUpdate θ i₀ δpre i) = 1) ∧
    ((∀ i, 0 < θ i) → ∀ i : Fin K,
      let raw := (if i = i₀ then 1 else 0) * δpre / θ i - δpre
      (rescaledThetaUpdate θ i₀ δpre i = 0 ↔ raw = 0) ∧
      0 ≤ rescaledThetaUpdate θ i₀ δpre i * raw)) ∧
  (Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) ∧
    ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∧
    HasSum (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) (Real.pi ^ 2 / 6) ∧
    Summable (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)) Filter.atTop (nhds 0) ∧
    ¬ Summable (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)) ∧
    ¬ Summable (fun n : ℕ => (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2)) ∧
  ((∀ w0 ta tb t : ℝ,
      HasDerivAt (stdpKernelPrintedEq32 w0 ta tb) 0 t ∧
      stdpKernelPrintedEq32 w0 ta tb t = stdpKernelPrintedEq32 w0 ta tb 0) ∧
    (∀ w0 ta tb T : ℝ,
      ∫ s in (0 : ℝ)..T, stdpKernelPrintedEq32 w0 ta tb s = T * stdpKernelPrintedEq32 w0 ta tb 0) ∧
    (∀ w0 ta tb : ℝ, w0 ≠ 0 → 0 < ta → 0 < tb → ta ≠ tb →
      stdpKernelPrintedEq32 w0 ta tb 0 ≠ 0) ∧
    (∀ ta tb : ℝ, 0 < ta → 0 < tb → ta ≠ tb →
      (∀ t : ℝ, 0 < t → 0 < unitDoubleExpKernel ta tb t) ∧
      ∫ s in Set.Ioi (0 : ℝ), unitDoubleExpKernel ta tb s = 1)) ∧
  ((∀ e Nr lam δc φf φb : ℝ,
      (φf + weightMirrorUpdate e Nr lam δc φf) - (φb + weightMirrorUpdate e Nr lam δc φb) =
        (φf - φb) * (1 - (e / Nr + lam))) ∧
    (∀ e Nr lam d : ℝ, d ≠ 0 →
      (|d * (1 - (e / Nr + lam))| < |d| ↔ 0 < e / Nr + lam ∧ e / Nr + lam < 2)) ∧
    (∀ lam d : ℝ, 1 < lam → d ≠ 0 →
      |d| < |d * (1 - ((1 : ℝ) / 1 + lam))|) ∧
    (∀ Nr lam : ℝ, 0 < Nr →
      ((∀ e : ℝ, -1 ≤ e → e ≤ 1 → 0 < e / Nr + lam ∧ e / Nr + lam < 2) ↔
        (1 / Nr < lam ∧ lam < 2 - 1 / Nr))) ∧
    (∀ Nr : ℝ, 0 < Nr →
      ((∃ lam : ℝ, 1 / Nr < lam ∧ lam < 2 - 1 / Nr) ↔ 1 < Nr)) ∧
    (∀ (K : ℕ) (e Nr lam : ℝ) (φ : Fin K → ℝ) (i₀ : Fin K),
      (∑ i : Fin K, φ i = 1) →
      ∑ i : Fin K, weightMirrorUpdate e Nr lam (if i = i₀ then 1 else 0) (φ i) = -lam))

/-- Statement 4: Soft-WTA rate-coding kernel & feedforward belief propagation (Eqs. `(7)`, `(37)-(46)`):
    exact positivity, peak time/value, unit integral, exact `L^2` norm `1 / (2 (tau_f + tau_s))`,
    and finite-time transient of the double-exponential EPSP kernel; Campbell steady-state mean
    invariance and `1 / lambda_0` variance scaling; and exact sum-product distributivity proving
    that logarithmic-dendrite soft-WTA firing rates match normalized feedforward BP marginals. -/
def StatementSoftWTABeliefPropagationAndRateCodingVariance : Prop :=
  (∀ tf ts : ℝ, 0 < tf → 0 < ts → tf ≠ ts →
    let tStar := (tf * ts / (ts - tf)) * Real.log (ts / tf)
    unitDoubleExpKernel tf ts 0 = 0 ∧
    (∀ t : ℝ, 0 < t → 0 < unitDoubleExpKernel tf ts t) ∧
    0 < tStar ∧
    HasDerivAt (unitDoubleExpKernel tf ts) 0 tStar ∧
    unitDoubleExpKernel tf ts tStar = (1 / ts) * Real.exp (-tStar / ts) ∧
    (∀ t : ℝ, 0 ≤ t → unitDoubleExpKernel tf ts t ≤ unitDoubleExpKernel tf ts tStar) ∧
    ∫ t in Set.Ioi (0 : ℝ), unitDoubleExpKernel tf ts t = 1 ∧
    ∫ t in Set.Ioi (0 : ℝ), (unitDoubleExpKernel tf ts t) ^ 2 = 1 / (2 * (tf + ts)) ∧
    (∀ T : ℝ, ∫ t in (0 : ℝ)..T, unitDoubleExpKernel tf ts t =
      1 - (ts * Real.exp (-T / ts) - tf * Real.exp (-T / tf)) / (ts - tf))) ∧
  (∀ tf ts rho lam0 : ℝ, 0 < tf → 0 < ts → tf ≠ ts → 0 < rho → 0 < lam0 →
    ∫ s in Set.Ioi (0 : ℝ), (unitDoubleExpKernel tf ts s / lam0) * (lam0 * rho) = rho ∧
    (lam0 * rho) * ∫ s in Set.Ioi (0 : ℝ), (unitDoubleExpKernel tf ts s / lam0) ^ 2 =
      rho / (2 * lam0 * (tf + ts)) ∧
    Filter.Tendsto (fun L : ℝ => rho / (2 * L * (tf + ts))) Filter.atTop (nhds 0)) ∧
  (∀ (R K : ℕ) (q : Fin R → Fin K → Fin K → ℝ) (qfChild : Fin R → Fin K → ℝ),
    0 < K → (∀ r i j, 0 < q r i j) → (∀ r j, 0 < qfChild r j) →
    (∀ i : Fin K,
      ∑ cfg : Fin R → Fin K, bpFeedforwardJoint q qfChild i cfg = bpFeedforwardMarg q qfChild i) ∧
    (∀ i : Fin K,
      Real.exp (somaPotential qfChild q i) = bpFeedforwardMarg q qfChild i) ∧
    (∀ i : Fin K,
      softmaxWTA (somaPotential qfChild q) i =
        bpFeedforwardMarg q qfChild i / ∑ k : Fin K, bpFeedforwardMarg q qfChild k) ∧
    (R = 1 → (∀ r j, ∑ i : Fin K, q r i j = 1) → (∀ r, ∑ j : Fin K, qfChild r j = 1) →
      ∑ k : Fin K, bpFeedforwardMarg q qfChild k = 1) ∧
    (2 ≤ R → 2 ≤ K → (∀ r j, ∑ i : Fin K, q r i j = 1) → (∀ r, ∑ j : Fin K, qfChild r j = 1) →
      ∑ k : Fin K, bpFeedforwardMarg q qfChild k < 1))

/-- Statement 5: Soft-WTA message-passing learning (Eqs. `(47)-(55)`): exact generative M-step
    expectation, normalization invariance & optimality (Eqs. `(47)`, `(49)`, `(51)`); exact audit
    of the Section 4.2 sign inversion (`E_Q[e(x,h)] = log P_theta(x) - D_KL = -F <= 0`, refuting
    `> 0`) and score-function decoupling collapse of Eqs. `(48)` and `(50)` to zero on normalized
    chains even when `-dF/dp = log 9 > 0`; exact tree-BP pairwise belief identity (first line of
    Eqs. `(53)-(54)`) and cavity-substitution witness (second line of Eq. `(54)`); and steady-state
    independent-Poisson STDP expectation (Eq. `(55)`). -/
def StatementSoftWTAMessagePassingLearningAndEq48Erratum : Prop :=
  (∀ (K : ℕ) (qJoint : Fin K → Fin K → ℝ) (qMarg : Fin K → ℝ)
      (θ : Fin K → Fin K → ℝ) (Z : Fin K → ℝ),
    (∀ j : Fin K, ∑ i : Fin K, qJoint i j = qMarg j) →
    (∀ i j : Fin K,
      ∑ a : Fin K, ∑ b : Fin K,
        ((if a = i ∧ b = j then 1 / θ i j else 0) - (if b = j then 1 / Z j else 0)) *
          qJoint a b =
        qJoint i j / θ i j - qMarg j / Z j) ∧
    (∀ j : Fin K, (∑ i : Fin K, θ i j = 1) →
      ∑ i : Fin K, softThetaUpdate qJoint qMarg θ i j = 0) ∧
    (∀ i j : Fin K, qMarg j ≠ 0 →
      (softThetaUpdate qJoint qMarg θ i j = 0 ↔ θ i j = qJoint i j / qMarg j))) ∧
  (∀ (M : ℕ) (Q Pjoint : Fin M → ℝ),
    0 < M → (∀ h, 0 < Q h) → (∑ h : Fin M, Q h = 1) → (∀ h, 0 < Pjoint h) →
    let Px := ∑ h : Fin M, Pjoint h
    Px ≤ 1 →
      ∑ h : Fin M, Q h * errorTerm Q Pjoint h =
        Real.log Px - klDiv Q (fun h => Pjoint h / Px) ∧
      ∑ h : Fin M, Q h * errorTerm Q Pjoint h ≤ 0 ∧
      ((Px < 1 ∨ ∃ h : Fin M, Q h ≠ Pjoint h / Px) →
        ∑ h : Fin M, Q h * errorTerm Q Pjoint h < 0)) ∧
  (∀ (M : ℕ) (Q e s : Fin M → ℝ),
    (∑ h : Fin M, Q h = 1) → (∑ h : Fin M, Q h * s h = 0) →
    let me := ∑ h : Fin M, Q h * e h
    let ms := ∑ h : Fin M, Q h * s h
    me * ms = 0 ∧
    ∑ h : Fin M, Q h * (e h * s h) = ∑ h : Fin M, Q h * ((e h - me) * (s h - ms))) ∧
  (let P : Fin 2 → ℝ := ![3 / 8, 1 / 8]
   let Q : ℝ → Fin 2 → ℝ := fun p => ![p, 1 - p]
   ∑ h : Fin 2, Q (1 / 4) h * errorTerm (Q (1 / 4)) P h < 0 ∧
   HasDerivAt (fun p => -freeEnergy (Q p) P) (Real.log 9) (1 / 4) ∧
   0 < Real.log 9 ∧
   (∀ i : Fin 2, Q (1 / 4) i * 1 - Q (1 / 4) i * 1 = 0)) ∧
  (∀ (K : ℕ) (cu cv : Fin K → ℝ) (psi : Fin K → Fin K → ℝ),
    0 < K → (∀ i, 0 < cu i) → (∀ j, 0 < cv j) → (∀ i j, 0 < psi i j) →
    let m_uv := fun j : Fin K => ∑ i : Fin K, psi i j * cu i
    let m_vu := fun i : Fin K => ∑ j : Fin K, psi i j * cv j
    let Zuv := ∑ i : Fin K, ∑ j : Fin K, psi i j * cu i * cv j
    let qu := fun i : Fin K => cu i * m_vu i / Zuv
    let qv := fun j : Fin K => cv j * m_uv j / Zuv
    let quv := fun i j : Fin K => psi i j * cu i * cv j / Zuv
    (∑ i : Fin K, ∑ j : Fin K, quv i j = 1) ∧
    (∀ i : Fin K, ∑ j : Fin K, quv i j = qu i) ∧
    (∀ j : Fin K, ∑ i : Fin K, quv i j = qv j) ∧
    (∀ i j : Fin K, psi i j * qu i * qv j / (m_uv j * m_vu i) = quv i j / Zuv)) ∧
  (let rho_r : Fin 2 → ℝ := ![1 / 2, 1 / 2]
   let phi : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 2], ![0, 1 / 2]]
   let rho_c : Fin 2 → ℝ := fun i => ∑ j : Fin 2, phi i j * rho_r j
   let a_r : Fin 2 → ℝ := fun i => ∑ j : Fin 2, phi i j * rho_r j
   let b_r : Fin 2 → ℝ := fun j => ∑ i : Fin 2, phi i j * rho_c i
   let raw : Fin 2 → Fin 2 → ℝ := fun i j => phi i j * rho_c i * rho_r j / (a_r i * b_r j)
   let Zraw : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, raw i j
   raw 0 0 / Zraw = 2 / 5 ∧
   phi 0 0 * rho_r 0 = 1 / 2 ∧
   raw 0 0 / Zraw ≠ phi 0 0 * rho_r 0) ∧
  (∀ rho_post rho_pre ta tb : ℝ, 0 < ta → 0 < tb → ta ≠ tb →
    rho_post * ∫ s in Set.Ioi (0 : ℝ), rho_pre * unitDoubleExpKernel ta tb s = rho_post * rho_pre)

theorem nonvacuous :
    ∃ (tf ts rho lam0 lam : ℝ),
      0 < tf ∧ tf < ts ∧ 0 < rho ∧ 0 < lam0 ∧
      1 / (2 : ℝ) < lam ∧ lam < 2 - 1 / (2 : ℝ) ∧
      unitDoubleExpKernel tf ts 0 = 0 ∧
      |((1 : ℝ) / 2) * (1 - (1 / (2 : ℝ) + lam))| < |(1 : ℝ) / 2| ∧
      stdpKernelPrintedEq32 1 tf ts 5 = stdpKernelPrintedEq32 1 tf ts 0 := by
  refine ⟨1 / 500, 1 / 100, 1 / 2, 10, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold unitDoubleExpKernel doubleExpKernel; norm_num
  · norm_num
  · unfold stdpKernelPrintedEq32; rfl

end BioProblems.StructuredMeanFieldWTASpiking
