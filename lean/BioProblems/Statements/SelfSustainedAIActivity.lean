import Mathlib

/-!
# Dynamics of Self-Sustained Asynchronous-Irregular Activity in Random Networks of Spiking Neurons with Strong Synapses

Formal specification for Birgit Kriener, Håkon Enger, Tom Tetzlaff, Hans E. Plesser,
Marc-Oliver Gewaltig, and Gaute T. Einevoll (2014), *Frontiers in Computational Neuroscience*
8:136 (DOI:10.3389/fncom.2014.00136, PMC4214205, PMID:25400575).

Encodes:
1. Alpha-synapse post-synaptic current `PSC(t)` and leaky integrate-and-fire (LIF)
   post-synaptic potential `PSP(t)` (Eqs. `(2)-(4)`), exact ODE satisfaction, peak identity
   and Lambert-W transcendental equation, exact Campbell first and second temporal moments
   `int_0^infty PSP(t) dt = e A R_m tau_syn` and `int_0^infty PSP(t)^2 dt` (Eq. `(17)`,
   Table 2D), sub-delta variance-shape bound, and verbatim audit of the Table 2C PSC
   amplitude normalization erratum (`A(J) in [0.12, 5.44] pA` vs exact `[0.0827, 3.7224] pA`
   at Table 2B `R_m = 20 GOhm`).
2. Reduced two-state Abeles-type firing-rate model (Eqs. `(1)`, `(14)-(21)`, `(27)`):
   exact equivalence between the Gaussian integral representation Eq. `(15)` and the error-
   function survival probability Eq. `(18)`, Campbell mean/variance inhibition-balance
   threshold `g > 1/gamma`, exact derivative formula Eq. `(21)`, non-monotonic transfer
   curve with unique global maximum at `mu(nu_*) = -V_thr`, and rigorous saddle-node
   bistability transition (zero positive fixed points at small `J`, two positive fixed
   points `0 < lambda < nu_* < nu_0 < r` at sufficiently large `J`).
3. Heterogeneous lognormal synaptic weights (Eqs. `(24)-(26)`): exact Gaussian moment-
   generating integrals proving Eq. `(25)`, strict Jensen variance amplification Eq. `(24)`,
   monotonic upward shift of Abeles transfer under mean-preserving width `s`, and verbatim
   audit of the Section 3.3 inline erratum `m = log(W) - s^2` (missing `/2` vs Fig. 8B
   caption `m = log(J) - s^2/2`), which breaks mean conservation and freezes `E[W^2] = J^2`.
4. Stochastic rate escape model and lifetime scaling (Eqs. `(28)-(30)`): exact Gaussian
   tail integral, Mill's-ratio super-exponential lifetime lower bound
   `T > tau_0 sqrt(2 pi) z exp(z^2/2)`, and verbatim audit of the printed Eq. `(29)` sign
   and normalization erratum (`1 - erf[(lambda - nu_0)/(sqrt(2) sigma)]`), which computes
   the complementary probability `P(nu > lambda) in (1/2, 1)`, reverses monotonicity, and
   caps Eq. `(30)` lifetime below `2 tau_0 = 30 ms` for all `lambda < nu_0`.
5. Data-analysis statistics and two-state count variance (Eqs. `(6)`, `(8)-(11)`, `(22)-(23)`):
   exact finite binomial moments for Eq. `(22)`, sample-CV and pairwise-correlation
   Cauchy-Schwarz bounds for Eqs. `(8)-(11)`, and verbatim audit of two numbered-equation
   errata: Eq. `(6)` (missing factor `1 / (N * M)` in the population firing rate) and
   Eq. `(23)` (`Var[counts] = N q (1 - q) r Delta t` missing a factor of `r Delta t` under
   deterministic rate scaling and contradicting compound binomial-Poisson and Bernoulli models).
-/

namespace BioProblems.SelfSustainedAIActivity

/-- Standard error function `erf(u) = (2 / sqrt(pi)) * int_0^u exp(-x^2) dx`. -/
noncomputable def errorFunc (u : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2))

/-- Standard normal upper tail `Q(z) = (1 / sqrt(2 pi)) * int_z^infty exp(-x^2/2) dx`
    (Eq. `(15)` with `tau = 1`). -/
noncomputable def gaussTail (z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Set.Ioi z, Real.exp (-(x ^ 2) / 2)

/-- Alpha-shaped post-synaptic current `PSC(t) = A * (t / tau_syn) * exp(1 - t / tau_syn)`
    for `t >= 0` (Eq. `(3)`). -/
noncomputable def alphaPSC (A ts t : ℝ) : ℝ :=
  A * (t / ts) * Real.exp (1 - t / ts)

/-- Alpha-synapse LIF post-synaptic potential `PSP(t)` for `t >= 0` and `tau_m != tau_syn`
    (Eq. `(4)`). -/
noncomputable def alphaPSP (Rm A tm ts t : ℝ) : ℝ :=
  (Rm * A * Real.exp 1) / (tm * ts) *
    ((Real.exp (-t / tm) - Real.exp (-t / ts)) / (1 / ts - 1 / tm) ^ 2 -
      t * Real.exp (-t / ts) / (1 / ts - 1 / tm))

/-- Dimensionless alpha-PSP shape kernel `k(t) = PSP(t) / (R_m A)` (Eq. `(4)`). -/
noncomputable def alphaPSPKernel (tm ts t : ℝ) : ℝ :=
  alphaPSP 1 1 tm ts t

/-- Closed-form first temporal moment `int_0^infty PSP(t) dt = e A R_m tau_syn`
    (Eq. `(17)`, Table 2D). -/
noncomputable def alphaPSPMoment1 (Rm A ts : ℝ) : ℝ :=
  Real.exp 1 * A * Rm * ts

/-- Closed-form second temporal moment `int_0^infty PSP(t)^2 dt` (Eq. `(17)`). -/
noncomputable def alphaPSPMoment2 (Rm A tm ts : ℝ) : ℝ :=
  (Real.exp 1) ^ 2 * A ^ 2 * Rm ^ 2 * ts ^ 2 * (2 * tm + ts) / (4 * (tm + ts) ^ 2)

/-- External Poisson rate `nu_ext = 1000 (V_thr - V_res) / (e tau_syn R_m A)` in Hz
    (Table 2D). -/
noncomputable def externalDriveRateHz (Vthr Vres Rm A ts : ℝ) : ℝ :=
  1000 * (Vthr - Vres) / alphaPSPMoment1 Rm A ts

/-- Suprathreshold free-membrane-potential probability `q_{>V_thr}(mu, sigma)` (Eq. `(18)`). -/
noncomputable def abelesQ (Vthr mu sig : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - errorFunc ((Vthr - mu) / (Real.sqrt 2 * sig)))

/-- Campbell mean free membrane potential `mu(nu) = C_E (1 - gamma g) J I_1 nu`
    for a balanced E/I random network with `C_I = gamma C_E` (Eqs. `(1)`, `(17)`). -/
def campbellMean (cE gamma g J I1 nu : ℝ) : ℝ :=
  cE * (1 - gamma * g) * J * I1 * nu

/-- Campbell variance of free membrane potential `sigma^2(nu) = C_E (1 + gamma g^2) J^2 I_2 nu`
    (Eqs. `(1)`, `(17)`). -/
def campbellVar (cE gamma g J I2 nu : ℝ) : ℝ :=
  cE * (1 + gamma * g ^ 2) * J ^ 2 * I2 * nu

/-- Reduced two-state Abeles firing-rate transfer function `F(nu) = r * q_{>V_thr}(c_1 nu, sqrt(c_2 nu))`
    (Eqs. `(18)-(20)`). -/
noncomputable def abelesTransfer (Vthr r c1 c2 nu : ℝ) : ℝ :=
  r * abelesQ Vthr (c1 * nu) (Real.sqrt (c2 * nu))

/-- Exact derivative formula printed in Eq. `(21)` for `d(q_{>V_thr}(nu) * r) / d nu`. -/
noncomputable def abelesTransferDerivEq21 (Vthr r c1 c2 nu : ℝ) : ℝ :=
  let mu := c1 * nu
  let sig := Real.sqrt (c2 * nu)
  (r / nu) * ((mu + Vthr) / (Real.sqrt (8 * Real.pi) * sig)) *
    Real.exp (-((Vthr - mu) ^ 2) / (2 * sig ^ 2))

/-- Lognormal first moment `E_W[W] = exp(m + s^2 / 2)` (Eq. `(25)`). -/
noncomputable def lognormalMean (m s : ℝ) : ℝ :=
  Real.exp (m + s ^ 2 / 2)

/-- Lognormal raw second moment `E_W[W^2] = exp(2 (m + s^2))` (Eq. `(25)`). -/
noncomputable def lognormalSecondMoment (m s : ℝ) : ℝ :=
  Real.exp (2 * (m + s ^ 2))

/-- Heterogeneous free membrane potential variance `sigma_i^2[V_free]` for lognormal weights
    (Eq. `(26)`). -/
noncomputable def hetLognormalVar (cE cI alphaE alphaI nuE nuI mE sE mI sI : ℝ) : ℝ :=
  cE * alphaE * lognormalSecondMoment mE sE * nuE +
    cI * alphaI * lognormalSecondMoment mI sI * nuI

/-- Mean-preserving lognormal location parameter `m = log(J) - s^2 / 2` (Fig. 8B caption). -/
noncomputable def lognormalLocExact (J s : ℝ) : ℝ :=
  Real.log J - s ^ 2 / 2

/-- Verbatim printed Section 3.3 inline lognormal location parameter `m = log(J) - s^2`,
    omitting the factor `1/2`. -/
noncomputable def lognormalLocPrintedSec33 (J s : ℝ) : ℝ :=
  Real.log J - s ^ 2

/-- Corrected Gaussian escape probability `P(nu < lambda) = (1/2) (1 + erf[(lambda - nu_0)/(sqrt(2) sigma)])`
    for `nu ~ N(nu_0, sigma^2)` (corrected Eq. `(29)`). -/
noncomputable def escapeProbExact (lam nu0 sig : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + errorFunc ((lam - nu0) / (Real.sqrt 2 * sig)))

/-- Verbatim printed Eq. `(29)` right-hand side `(1/2) (1 - erf[(lambda - nu_0)/(sqrt(2) sigma)])`,
    with a sign error that computes `P(nu > lambda)`. -/
noncomputable def escapeProbPrintedEq29 (lam nu0 sig : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - errorFunc ((lam - nu0) / (Real.sqrt 2 * sig)))

/-- Stochastic rate model lifetime `T = tau_0 / P` (Eq. `(30)`). -/
noncomputable def escapeLifetime (tau0 p : ℝ) : ℝ :=
  tau0 / p

/-- Verbatim printed Eq. `(6)` population rate expression `sum_l (sum_i chi[i, l]) / Delta t`. -/
noncomputable def popRatePrintedEq6 (N M : ℕ) (dt : ℝ) (chi : Fin N → Fin M → ℝ) : ℝ :=
  ∑ l : Fin M, (∑ i : Fin N, chi i l) / dt

/-- Exact time-averaged per-neuron population firing rate `(1 / (N M Delta t)) sum_l sum_i chi[i, l]`. -/
noncomputable def popRateExact (N M : ℕ) (dt : ℝ) (chi : Fin N → Fin M → ℝ) : ℝ :=
  (∑ l : Fin M, ∑ i : Fin N, chi i l) / ((N : ℝ) * (M : ℝ) * dt)

/-- Binomial probability mass `B(k | N, q)` of `k` active neurons (Eq. `(22)`). -/
def binomPMF (N k : ℕ) (q : ℝ) : ℝ :=
  (Nat.choose N k : ℝ) * q ^ k * (1 - q) ^ (N - k)

/-- Verbatim printed Eq. `(23)` count variance `N q (1 - q) (r Delta t)`. -/
def countVarPrintedEq23 (N q alpha : ℝ) : ℝ :=
  N * q * (1 - q) * alpha

/-- Deterministic rate-scaled count variance `Var[(r Delta t) K] = N q (1 - q) (r Delta t)^2`. -/
def countVarScaled (N q alpha : ℝ) : ℝ :=
  N * q * (1 - q) * alpha ^ 2

/-- Compound binomial-Poisson count variance `Var[C] = N q (r Delta t) (1 + (1 - q) r Delta t)`
    for `C | K ~ Poisson(K r Delta t)`. -/
def countVarCompoundPoisson (N q alpha : ℝ) : ℝ :=
  N * q * alpha * (1 + (1 - q) * alpha)

/-- Independent per-neuron Bernoulli count variance `Var[Binom(N, q r Delta t)]`. -/
def countVarBernoulli (N q alpha : ℝ) : ℝ :=
  N * q * alpha * (1 - q * alpha)

/-- Statement 1: Alpha-synapse PSC/PSP LIF ODE solution (Eqs. `(2)-(4)`), peak identity and
    transcendental peak equation, exact improper Campbell integrals (Eq. `(17)`, Table 2D),
    sub-delta variance-shape bound, and verbatim audit of the Table 2C amplitude-normalization
    erratum (`A(J) in [0.12, 5.44] pA` vs exact `[0.0827, 3.7224] pA` at `R_m = 20 GOhm`). -/
def StatementAlphaPSPKernelODEAndMoments : Prop :=
  (∀ Rm A tm ts : ℝ, 0 < tm → 0 < ts → tm ≠ ts →
    alphaPSP Rm A tm ts 0 = 0 ∧
    HasDerivAt (alphaPSP Rm A tm ts) 0 0 ∧
    (∀ t : ℝ, HasDerivAt (alphaPSP Rm A tm ts)
      ((Rm * alphaPSC A ts t - alphaPSP Rm A tm ts t) / tm) t)) ∧
  (∀ A ts : ℝ, 0 < A → 0 < ts →
    alphaPSC A ts ts = A ∧
    (∀ t : ℝ, 0 ≤ t → alphaPSC A ts t ≤ A) ∧
    ∫ t in Set.Ioi (0 : ℝ), alphaPSC A ts t = Real.exp 1 * A * ts) ∧
  (∀ Rm A tm ts : ℝ, 0 < Rm → 0 < A → 0 < tm → 0 < ts → tm ≠ ts →
    (∫ t in Set.Ioi (0 : ℝ), alphaPSP Rm A tm ts t = alphaPSPMoment1 Rm A ts) ∧
    (∫ t in Set.Ioi (0 : ℝ), (alphaPSP Rm A tm ts t) ^ 2 = alphaPSPMoment2 Rm A tm ts) ∧
    (alphaPSPMoment2 Rm A tm ts / (alphaPSPMoment1 Rm A ts) ^ 2 =
      (2 * tm + ts) / (4 * (tm + ts) ^ 2)) ∧
    (alphaPSPMoment2 Rm A tm ts / (alphaPSPMoment1 Rm A ts) ^ 2 < 1 / (2 * tm)) ∧
    (∀ Vthr Vres : ℝ,
      (externalDriveRateHz Vthr Vres Rm A ts / 1000) * alphaPSPMoment1 Rm A ts = Vthr - Vres)) ∧
  (∀ tm ts : ℝ, 0 < ts → ts < tm →
    ∃ tStar : ℝ, 0 < tStar ∧
      Real.exp ((1 / ts - 1 / tm) * tStar) = 1 + (tm / ts) * (1 / ts - 1 / tm) * tStar ∧
      HasDerivAt (alphaPSPKernel tm ts) 0 tStar ∧
      alphaPSPKernel tm ts tStar = (tStar / ts) * Real.exp (1 - tStar / ts) ∧
      (∀ t : ℝ, 0 ≤ t → alphaPSPKernel tm ts t ≤ alphaPSPKernel tm ts tStar)) ∧
  (∃ tStar : ℝ, 0 < tStar ∧
    HasDerivAt (alphaPSPKernel 20 (1 / 2)) 0 tStar ∧
    (∀ t : ℝ, 0 ≤ t → alphaPSPKernel 20 (1 / 2) t ≤ alphaPSPKernel 20 (1 / 2) tStar) ∧
    let gain := 20 * alphaPSPKernel 20 (1 / 2) tStar
    (6 / 5 : ℝ) < gain ∧ gain < 123 / 100 ∧
    (1 / 10 : ℝ) / gain < 12 / 100 ∧
    (9 / 2 : ℝ) / gain < 544 / 100 ∧
    (12 / 100 : ℝ) < (1 / 10 : ℝ) * gain ∧ (1 / 10 : ℝ) * gain < 123 / 1000 ∧
    (54 / 10 : ℝ) < (9 / 2 : ℝ) * gain ∧ (9 / 2 : ℝ) * gain < 554 / 100)

/-- Statement 2: Reduced two-state Abeles firing-rate model (Eqs. `(1)`, `(14)-(21)`, `(27)`):
    exact Gaussian-tail / error-function equivalence, Campbell inhibition-balance sign
    threshold `g > 1/gamma`, exact derivative formula Eq. `(21)`, non-monotonicity with
    unique global maximum at `mu(nu_*) = -V_thr`, and rigorous saddle-node bistability
    transition from zero to two positive fixed points as coupling strength `J` increases. -/
def StatementAbelesMeanFieldNonMonotonicTransferAndBifurcation : Prop :=
  (∀ Vthr mu sig : ℝ, 0 < sig →
    (1 / (Real.sqrt (2 * Real.pi) * sig)) *
      ∫ v in Set.Ioi Vthr, Real.exp (-((v - mu) ^ 2) / (2 * sig ^ 2)) =
      gaussTail ((Vthr - mu) / sig) ∧
    gaussTail ((Vthr - mu) / sig) = abelesQ Vthr mu sig) ∧
  (∀ cE gamma g J I1 nu : ℝ, 0 < cE → 0 < gamma → 0 < J → 0 < I1 → 0 < nu →
    (campbellMean cE gamma g J I1 nu < 0 ↔ 1 / gamma < g)) ∧
  (∀ Vthr r c1 c2 nu : ℝ, 0 < c2 → 0 < nu →
    HasDerivAt (abelesTransfer Vthr r c1 c2) (abelesTransferDerivEq21 Vthr r c1 c2 nu) nu) ∧
  (∀ Vthr r c1 c2 : ℝ, 0 < Vthr → 0 < r → c1 < 0 → 0 < c2 →
    let nuStar := Vthr / (-c1)
    0 < nuStar ∧
    c1 * nuStar = -Vthr ∧
    abelesTransferDerivEq21 Vthr r c1 c2 nuStar = 0 ∧
    (∀ nu1 nu2 : ℝ, 0 < nu1 → nu1 < nu2 → nu2 ≤ nuStar →
      abelesTransfer Vthr r c1 c2 nu1 < abelesTransfer Vthr r c1 c2 nu2) ∧
    (∀ nu1 nu2 : ℝ, nuStar ≤ nu1 → nu1 < nu2 →
      abelesTransfer Vthr r c1 c2 nu2 < abelesTransfer Vthr r c1 c2 nu1) ∧
    (∀ nu : ℝ, 0 < nu → abelesTransfer Vthr r c1 c2 nu ≤ abelesTransfer Vthr r c1 c2 nuStar)) ∧
  (∀ Vthr r K1 K2 : ℝ, 0 < Vthr → 0 < r → 0 < K1 → 0 < K2 →
    (∀ J : ℝ, 0 < J → J ^ 3 < 4 * Vthr ^ 3 * K1 / (r * K2 ^ 2) →
      ∀ nu : ℝ, 0 < nu → abelesTransfer Vthr r (-(K1 * J)) (K2 * J ^ 2) nu < nu) ∧
    (∀ J : ℝ, max (4 * Vthr / (r * K1)) (16 * K1 * Vthr / K2) < J →
      let nuStar := Vthr / (K1 * J)
      ∃ lam nu0 : ℝ,
        0 < lam ∧ lam < nuStar ∧ nuStar < nu0 ∧ nu0 < r ∧
        abelesTransfer Vthr r (-(K1 * J)) (K2 * J ^ 2) lam = lam ∧
        abelesTransfer Vthr r (-(K1 * J)) (K2 * J ^ 2) nu0 = nu0 ∧
        abelesTransferDerivEq21 Vthr r (-(K1 * J)) (K2 * J ^ 2) nu0 < 0 ∧
        (∀ nu' : ℝ, nuStar < nu' →
          abelesTransfer Vthr r (-(K1 * J)) (K2 * J ^ 2) nu' = nu' → nu' = nu0)))

/-- Statement 3: Lognormal synaptic weight heterogeneity (Eqs. `(24)-(26)`): exact Gaussian
    moment-generating integrals proving Eq. `(25)`, strict Jensen inequality Eq. `(24)`,
    variance amplification and Abeles firing-rate elevation under Fig. 8B's mean-preserving
    `m = log(J) - s^2 / 2`, and verbatim refutation of the Section 3.3 inline erratum
    `m = log(J) - s^2` (which breaks mean conservation and keeps `E[W^2] = J^2` constant). -/
def StatementLognormalWeightHeterogeneityAndSec33Erratum : Prop :=
  (∀ m s : ℝ, 0 < s →
    (1 / (Real.sqrt (2 * Real.pi) * s)) *
      ∫ z : ℝ, Real.exp z * Real.exp (-((z - m) ^ 2) / (2 * s ^ 2)) = lognormalMean m s ∧
    (1 / (Real.sqrt (2 * Real.pi) * s)) *
      ∫ z : ℝ, Real.exp (2 * z) * Real.exp (-((z - m) ^ 2) / (2 * s ^ 2)) =
      lognormalSecondMoment m s) ∧
  (∀ m s : ℝ,
    lognormalSecondMoment m s = (lognormalMean m s) ^ 2 * Real.exp (s ^ 2) ∧
    (lognormalMean m s) ^ 2 ≤ lognormalSecondMoment m s ∧
    ((lognormalMean m s) ^ 2 < lognormalSecondMoment m s ↔ s ≠ 0)) ∧
  (∀ J g cE cI alphaE alphaI nuE nuI sE sI : ℝ,
    0 < J → 0 < g → 0 < cE → 0 < cI → 0 < alphaE → 0 < alphaI → 0 < nuE → 0 < nuI →
    lognormalMean (lognormalLocExact J sE) sE = J ∧
    lognormalMean (lognormalLocExact (g * J) sI) sI = g * J ∧
    hetLognormalVar cE cI alphaE alphaI nuE nuI
      (lognormalLocExact J sE) sE (lognormalLocExact (g * J) sI) sI =
      cE * alphaE * J ^ 2 * Real.exp (sE ^ 2) * nuE +
        cI * alphaI * (g * J) ^ 2 * Real.exp (sI ^ 2) * nuI ∧
    (0 < sE →
      hetLognormalVar cE cI alphaE alphaI nuE nuI
        (lognormalLocExact J 0) 0 (lognormalLocExact (g * J) 0) 0 <
      hetLognormalVar cE cI alphaE alphaI nuE nuI
        (lognormalLocExact J sE) sE (lognormalLocExact (g * J) 0) 0 ∧
      hetLognormalVar cE cI alphaE alphaI nuE nuI
        (lognormalLocExact J sE) sE (lognormalLocExact (g * J) 0) 0 <
      hetLognormalVar cE cI alphaE alphaI nuE nuI
        (lognormalLocExact J sE) sE (lognormalLocExact (g * J) sE) sE)) ∧
  (∀ Vthr mu sig1 sig2 : ℝ, mu < Vthr → 0 < sig1 → sig1 < sig2 →
    abelesQ Vthr mu sig1 < abelesQ Vthr mu sig2) ∧
  (∀ J s : ℝ, 0 < J →
    lognormalMean (lognormalLocPrintedSec33 J s) s = J * Real.exp (-(s ^ 2) / 2) ∧
    lognormalSecondMoment (lognormalLocPrintedSec33 J s) s = J ^ 2 ∧
    (s ≠ 0 → lognormalMean (lognormalLocPrintedSec33 J s) s < J ∧
      lognormalSecondMoment (lognormalLocPrintedSec33 J s) s <
        lognormalSecondMoment (lognormalLocExact J s) s))

/-- Statement 4: Stochastic rate escape lifetime (Eqs. `(28)-(30)`) and verbatim audit of the
    printed Eq. `(29)` sign and normalization erratum: proves exact Gaussian CDF integral
    normalization `sqrt(2 pi) sigma`, Mill's-ratio super-exponential lifetime lower bound,
    complementary identity `P_printed = 1 - P_exact = P(nu > lambda)`, opposite monotonicity,
    and catastrophic `T_printed < 2 tau_0 = 30 ms` cap vs `T_exact > 10^4 ms` at `z = 3`. -/
def StatementStochasticEscapeLifetimeAndEq29Erratum : Prop :=
  (∀ lam nu0 sig : ℝ, 0 < sig →
    ∫ nu in Set.Iic lam, Real.exp (-((nu - nu0) ^ 2) / (2 * sig ^ 2)) =
      Real.sqrt (2 * Real.pi) * sig * escapeProbExact lam nu0 sig ∧
    escapeProbExact lam nu0 sig = gaussTail ((nu0 - lam) / sig) ∧
    escapeProbExact lam nu0 sig =
      (1 / 2 : ℝ) * (1 - errorFunc ((nu0 - lam) / (Real.sqrt 2 * sig)))) ∧
  (∀ tau0 lam nu0 sig : ℝ, 0 < tau0 → lam < nu0 → 0 < sig →
    let z := (nu0 - lam) / sig
    0 < escapeProbExact lam nu0 sig ∧
    escapeProbExact lam nu0 sig < 1 / 2 ∧
    2 * tau0 < escapeLifetime tau0 (escapeProbExact lam nu0 sig) ∧
    tau0 * Real.sqrt (2 * Real.pi) * z * Real.exp (z ^ 2 / 2) <
      escapeLifetime tau0 (escapeProbExact lam nu0 sig)) ∧
  (∀ lam nu0 sig : ℝ, 0 < sig →
    escapeProbPrintedEq29 lam nu0 sig + escapeProbExact lam nu0 sig = 1 ∧
    escapeProbPrintedEq29 lam nu0 sig - escapeProbExact lam nu0 sig =
      errorFunc ((nu0 - lam) / (Real.sqrt 2 * sig))) ∧
  (∀ tau0 lam nu0 sig : ℝ, 0 < tau0 → lam < nu0 → 0 < sig →
    1 / 2 < escapeProbPrintedEq29 lam nu0 sig ∧
    escapeProbPrintedEq29 lam nu0 sig < 1 ∧
    tau0 < escapeLifetime tau0 (escapeProbPrintedEq29 lam nu0 sig) ∧
    escapeLifetime tau0 (escapeProbPrintedEq29 lam nu0 sig) < 2 * tau0) ∧
  (∀ tau0 lam1 lam2 nu0 sig : ℝ, 0 < tau0 → lam1 < lam2 → lam2 < nu0 → 0 < sig →
    escapeLifetime tau0 (escapeProbExact lam2 nu0 sig) <
      escapeLifetime tau0 (escapeProbExact lam1 nu0 sig) ∧
    escapeLifetime tau0 (escapeProbPrintedEq29 lam1 nu0 sig) <
      escapeLifetime tau0 (escapeProbPrintedEq29 lam2 nu0 sig)) ∧
  (10000 < escapeLifetime 15 (escapeProbExact 10 40 10) ∧
    escapeLifetime 15 (escapeProbPrintedEq29 10 40 10) < 30)

/-- Statement 5: Data-analysis statistics and two-state count variance (Eqs. `(6)`, `(8)-(11)`,
    `(22)-(23)`): exact finite binomial moments for Eq. `(22)`, sample-CV and pairwise-
    correlation Cauchy-Schwarz bounds for Eqs. `(8)-(11)`, and verbatim audit of the printed
    Eq. `(6)` population-rate `N * M` inflation erratum and printed Eq. `(23)` count-variance
    erratum across deterministic rate scaling, compound binomial-Poisson, and Bernoulli models. -/
def StatementPopulationRateCountVarianceAndDataAnalysisErrata : Prop :=
  (∀ (N M : ℕ) (dt : ℝ) (chi : Fin N → Fin M → ℝ),
    0 < N → 0 < M → dt ≠ 0 →
    popRatePrintedEq6 N M dt chi = ((N : ℝ) * (M : ℝ)) * popRateExact N M dt chi) ∧
  (let chiConst : Fin 125000 → Fin 20000 → ℝ := fun _ _ => 1 / 40
   popRateExact 125000 20000 (1 / 2000 : ℝ) chiConst = 50 ∧
   popRatePrintedEq6 125000 20000 (1 / 2000 : ℝ) chiConst = 125000000000) ∧
  (∀ (N : ℕ) (q : ℝ),
    (∑ k ∈ Finset.range (N + 1), binomPMF N k q = 1) ∧
    (∑ k ∈ Finset.range (N + 1), (k : ℝ) * binomPMF N k q = (N : ℝ) * q) ∧
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) - (N : ℝ) * q) ^ 2 * binomPMF N k q =
      (N : ℝ) * q * (1 - q))) ∧
  (∀ N q alpha : ℝ, 0 < N → 0 < q → q < 1 → 0 < alpha →
    countVarPrintedEq23 N q alpha / countVarScaled N q alpha = 1 / alpha ∧
    countVarPrintedEq23 N q alpha < N * q * alpha ∧
    N * q * alpha < countVarCompoundPoisson N q alpha ∧
    countVarPrintedEq23 N q alpha - countVarBernoulli N q alpha =
      N * q ^ 2 * alpha * (alpha - 1) ∧
    (alpha ≠ 1 →
      countVarPrintedEq23 N q alpha ≠ countVarScaled N q alpha ∧
      countVarPrintedEq23 N q alpha ≠ countVarBernoulli N q alpha)) ∧
  (countVarScaled 200 (1 / 5) (1 / 4) = 2 ∧
   countVarPrintedEq23 200 (1 / 5) (1 / 4) = 8 ∧
   countVarBernoulli 200 (1 / 5) (1 / 4) = 19 / 2 ∧
   countVarCompoundPoisson 200 (1 / 5) (1 / 4) = 12) ∧
  (∀ (m : ℕ) (x y : Fin m → ℝ), 0 < m →
    let mx := (∑ t : Fin m, x t) / (m : ℝ)
    let mx2 := (∑ t : Fin m, (x t) ^ 2) / (m : ℝ)
    0 ≤ mx2 - mx ^ 2 ∧
    (mx2 - mx ^ 2 = 0 ↔ ∀ t : Fin m, x t = mx) ∧
    (let ax := (∑ t : Fin m, (x t) ^ 2) / (m : ℝ)
     let ay := (∑ t : Fin m, (y t) ^ 2) / (m : ℝ)
     let cxy := (∑ t : Fin m, x t * y t) / (m : ℝ)
     0 < ax → 0 < ay → |cxy / Real.sqrt (ax * ay)| ≤ 1))

theorem nonvacuous :
    ∃ (tm ts Rm J g : ℝ),
      0 < ts ∧ ts < tm ∧ 0 < Rm ∧ 0 < J ∧ 4 < g ∧
      alphaPSC 1 ts ts = 1 ∧
      campbellMean 400 (1 / 4) g J 1 1 < 0 ∧
      countVarScaled 200 (1 / 5) (1 / 4) = 2 ∧
      countVarPrintedEq23 200 (1 / 5) (1 / 4) = 8 := by
  refine ⟨20, 1 / 2, 20, 3 / 2, 21 / 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold alphaPSC; norm_num
  · unfold campbellMean; norm_num
  · unfold countVarScaled; norm_num
  · unfold countVarPrintedEq23; norm_num

end BioProblems.SelfSustainedAIActivity
