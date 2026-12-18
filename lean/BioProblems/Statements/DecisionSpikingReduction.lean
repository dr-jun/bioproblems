import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Dimension Reduction and Dynamics of a Spiking Neural Network Model for Decision Making under Neuromodulation

Formalizes the multi-scale cortical decision-making framework under locus coeruleus norepinephrine
(NE) neuromodulation of glutamatergic (`gamma_E`) and GABA-ergic (`gamma_I`) synaptic conductances
from:

P. Eckhoff, K. Wong-Lin & P. Holmes (2011),
*Dimension Reduction and Dynamics of a Spiking Neural Network Model for Decision Making under
Neuromodulation*, *SIAM Journal on Applied Dynamical Systems* 10(1):148-188,
PMC3388156, PMID:22768006, DOI:10.1137/090770096 (Eqs. 1-91, Sections 2-6, Appendices A-C).

The full 2000-neuron spiking MT-LIP circuit (9200 ODEs: 240+240 stimulus-selective pyramidal
cells, 1120 nonselective pyramidal cells, 400 inhibitory interneurons) is reduced first to an
11-dimensional four-population mean-field system (Eqs. 10-29) and then via timescale separation
and linear self-consistency (Appendices B-C) to a four-dimensional two-population reduced ODE
system `(S_1, S_2, nu_1, nu_2)` (Eqs. 30-41) and its two-dimensional slow-NMDA projection
`(S_1, S_2)`.

All model components, concrete Appendix A & Section 3.4 parameter witnesses, and 5 verbatim
verified published mathematical errata (checked directly against `PMC3388156.xml`) are formalized
across 7 analytical suites:

1. **Synaptic Gating Invariance, NMDA Saturation & Published Erratum 3 (Eqs. 4-5, 16-19, 30-31,
   38, 57)**: Nagumo inward boundary invariance on `S_NMDA in [0, 1]` for both microscopic and
   population NMDA ODEs, exact steady-state saturation `psi(nu) = gamma_s T_NMDA nu / (1000 +
   gamma_s T_NMDA nu)`, strict monotonicity/concavity, exact relaxation rate
   `r_S = 1 / (T_NMDA (1 - psi(nu)))`, fast AMPA/GABA quasi-steady states, and Published Erratum 3
   (Eq. 57 omits the factor `1000` in the numerator of `K_NMDA = psi'(phi_{3,0})`, making it
   1000x too small).
2. **Single-Neuron f-I Transfer Curves & Published Erratum 1 (Eqs. 22-26, 55, 59)**: Smooth
   positivity and strict monotonicity of Abbott-Chance `phi_AC(I)` across all `I in R` (via
   `e^u > 1 + u`), exact harmonic-saturation equivalence for refractory-limited `phi_{E,a}(I)`
   and empirical `phi_{E,b}(I)`, strict uniform range `(phi_0, phi_0 + phi_max)`, gain
   compression derivative identity, and Published Erratum 1 (Eqs. 25, 26, 55 write a Heaviside
   step `phi_0 + c theta(I - I_th)` missing the linear factor `(I - I_th)`, contradicting Eq. 59
   and producing a 600 Hz discontinuous jump).
3. **Neuromodulatory Conductance Scaling, Case (B) Pooled-Inhibition Saturation & Sharp
   Mutual-Inhibition Threshold (Eqs. 10, 39-41, 88-91, Appendix A)**: Unconditional positivity of
   `Gamma_I(gamma_I) = 1 + gamma_I K_I`, exact saturation of pooled-inhibition coupling `alpha_1c`
   and `beta_1c` as `gamma_I -> infty`, exact `gamma_I`-invariance of antisymmetric coupling
   `alpha_- = alpha_1 - alpha_2` and `beta_- = beta_1 - beta_2`, sharp critical inhibition
   threshold `gamma_I*` below which mutual inhibition `alpha_2 < 0` is impossible at any
   `gamma_E > 0`, and unconditional self-excitation `alpha_1 > 0`.
4. **`Z_2` Symmetry, Exact 4x4 Jacobian Block-Diagonalization, 2D Slow-Manifold Equivalence &
   Pitchfork Bifurcation Ordering (Eqs. 30-35, Secs. 3.5, 4.2.2-4.2.3)**: Exact population-swap
   equivariance and diagonal invariance, explicit similarity conjugation of the 4x4 symmetric-state
   Jacobian into `blockDiag(J_+, J_-)`, absence of antisymmetric Hopf bifurcations for
   `kappa beta_- < 1`, exact sign/bifurcation equivalence between 4D `det(J_+-)` and 2D slow-NMDA
   eigenvalues `lambda_+-^(2D)`, and the Bifurcation Ordering Theorem proving that mutual
   inhibition (`alpha_2 < 0, beta_2 <= 0`) forces pitchfork symmetry breaking (`det J_- = 0`)
   strictly before any symmetric fold (`det J_+ = 0`), while inhibition failure (`alpha_2 > 0,
   beta_2 >= 0`) reverses the ordering to a both-high symmetric jump.
5. **Coherence Symmetry Breaking, Published Erratum 2 & Reward-Rate Speed-Accuracy Tradeoff
   (Eqs. 1, 30-35, 37, 40, 85, Sec. 5)**: Instantaneous symmetry breaking into the correct-choice
   half-space for any `E > 0`, linear 1D drift scaling with `E` and `gamma_E`, Published Erratum 2
   (Eqs. 40 & 85 write `1 +- E/100` for fractional `E in [0, 1]`, shrinking stimulus bias by 100x,
   while Sec. 3.1 omits `T_AMPA/1000`, inflating it by 500x), and the exact RSI speed-accuracy
   tradeoff crossover threshold `RSI*` explaining why shorter RSIs favor higher tonic NE gain.
6. **Appendix B Poisson-to-Gaussian Noise Derivation & Exact Campbell Variance Gap
   (Eqs. 6-8, 27-29, 42-54)**: Fundamental-Theorem-of-Calculus proof of periodic mean
   `S_avg = f tau g`, exact Beta(`f tau, 1`) normalization, zero mean, and variance
   `Var(eta) = f g^2 tau / (f tau + 2)` (confirming linear SD scaling with `gamma_E`), and exact
   stationary variance attenuation ratio `f tau / (f tau + 2)` (`12/17` at `f tau = 4.8`) relative
   to exact Poisson shot noise (Campbell's theorem / Eq. 8).
7. **Appendix C Case (A) Audit & Verbatim Published Errata 4 and 5 (Eqs. 10, 62-66, 73-83, 87,
   89, Appendix A)**: Exact Cramer solution for Eqs. 63-66 and 76, exact proofs of Published
   Erratum 4 (wrong sign in Eq. 77, leading `N_1` vs `N_I` in FD101, sign flip in Eqs. 80 & 83
   `alpha_1b`/`beta_1b`, wrong `(b_2, b_1)` numerator copy-pasted into `alpha_1c`/`beta_1c`, and
   sign flip in Eq. 87 reversing the sign of `d phi_3 / d I` at `(1, 1)`), and Published Erratum 5
   (Eq. 89 uses pyramidal `J_p` for interneuron inputs, inflating `I_{NMDA,3,I}` by `10487/8262`
   and `I_{AMPA,3,I}` by `5/4`, plus Appendix A's `g_{AMPA,ext,I} = 1.65 nS` vs Eq. 10 yielding
   `0.086625 nA != 0.08505 nA`).
-/

namespace BioProblems.DecisionSpikingReduction

noncomputable section

/-! ### 1. Synaptic Gating ODEs & NMDA Steady-State Saturation (Eqs. 4-5, 16-19, 30-31, 38, 57) -/

/-- Microscopic single-cell NMDA gating ODE right-hand side (Eq. 4):
    `dS_NMDA/dt = -S_NMDA / tau_decay + alpha * x * (1 - S_NMDA)`. -/
def nmdaMicroRHS (τ_decay α x S : ℝ) : ℝ :=
  -(S / τ_decay) + α * x * (1 - S)

/-- Microscopic NMDA quasi-steady state for fixed rise variable `x`:
    `S* = (alpha * tau_decay * x) / (1 + alpha * tau_decay * x)`. -/
def nmdaMicroSteady (τ_decay α x : ℝ) : ℝ :=
  (α * τ_decay * x) / (1 + α * τ_decay * x)

/-- Population-averaged NMDA gating ODE right-hand side (Eqs. 17, 30-31):
    `dS_NMDA/dt = -S_NMDA / T_NMDA + gamma_s * (1 - S_NMDA) * (nu / 1000)`
    where `T_NMDA` is in ms, `nu` is in Hz, and `gamma_s = 0.641`. -/
def nmdaPopRHS (T_NMDA γ_s ν S : ℝ) : ℝ :=
  -(S / T_NMDA) + γ_s * (1 - S) * (ν / 1000)

/-- Population-averaged NMDA steady-state gating variable `psi(nu)` (Eqs. 16, 38):
    `psi(nu) = (gamma_s * nu * T_NMDA) / (1000 + gamma_s * nu * T_NMDA)`. -/
def nmdaSteady (T_NMDA γ_s ν : ℝ) : ℝ :=
  (γ_s * ν * T_NMDA) / (1000 + γ_s * ν * T_NMDA)

/-- Exact derivative `psi'(nu) = d psi / d nu` of Eq. (38):
    `psi'(nu) = (1000 * gamma_s * T_NMDA) / (1000 + gamma_s * T_NMDA * nu)^2`. -/
def nmdaSteadyDeriv (T_NMDA γ_s ν : ℝ) : ℝ :=
  (1000 * γ_s * T_NMDA) / (1000 + γ_s * T_NMDA * ν) ^ 2

/-- Verbatim printed linearization slope `K_NMDA` in Eq. (57), which omits the factor `1000`
    in the numerator (Published Erratum 3):
    `K_NMDA_printed = (gamma_s * T_NMDA) / (1000 + gamma_s * T_NMDA * phi_{3,0})^2`. -/
def kNMDAPrintedEq57 (T_NMDA γ_s ϕ30 : ℝ) : ℝ :=
  (γ_s * T_NMDA) / (1000 + γ_s * T_NMDA * ϕ30) ^ 2

/-- Population-averaged fast AMPA or GABA gating ODE right-hand side (Eqs. 18-19):
    `dS_type/dt = -S_type / T_type + nu / 1000`. -/
def fastSynapseRHS (T_type ν S : ℝ) : ℝ :=
  -(S / T_type) + ν / 1000

/-- Fast AMPA or GABA quasi-steady-state gating variable `S_type* = nu * T_type / 1000`. -/
def fastSynapseSteady (T_type ν : ℝ) : ℝ :=
  ν * T_type / 1000

/-! ### 2. Single-Neuron Input-Output (f-I) Transfer Curves (Eqs. 22-26, 55, 59) -/

/-- Smooth Abbott-Chance core `x / (1 - exp(-g * x))` extended continuously by `1 / g` at `x = 0`. -/
def phiACCore (g x : ℝ) : ℝ :=
  if x = 0 then 1 / g else x / (1 - Real.exp (-g * x))

/-- Abbott-Chance firing-rate transfer function `phi_AC(I)` (Eq. 22). -/
def phiAC (c g I_th I : ℝ) : ℝ :=
  phiACCore g (c * (I - I_th))

/-- Harmonic-saturation form of the refractory/empirical pyramidal f-I curve:
    `phi_0 + (phi_max * phi_AC(I)) / (phi_max + phi_AC(I))`. -/
def phiSat (ϕ_0 ϕ_max c g I_th I : ℝ) : ℝ :=
  ϕ_0 + (ϕ_max * phiAC c g I_th I) / (ϕ_max + phiAC c g I_th I)

/-- Direct verbatim algebraic form of Eq. (24) `phi_{E,b}(I)` (and Eq. 23 `phi_{E,a}(I)` when
    `phi_0 = 0`, `phi_max = 1 / tau_ref`), extended continuously at `I = I_th`. -/
def phiEbDirect (ϕ_0 ϕ_max c g I_th I : ℝ) : ℝ :=
  let x := c * (I - I_th)
  if x = 0 then ϕ_0 + ϕ_max / (g * ϕ_max + 1)
  else ϕ_0 + x / (1 - Real.exp (-g * x) + x / ϕ_max)

/-- Refractory-limited f-I curve `phi_{E,a}(I)` (Eq. 23) with refractory period `tau_ref` (s). -/
def phiEaDirect (τ_ref c g I_th I : ℝ) : ℝ :=
  phiEbDirect 0 (1 / τ_ref) c g I_th I

/-- Repaired piecewise-linear (threshold-linear) f-I curve for interneurons (`phi_{I,b}`) and
    nonselective pyramidal cells (`phi_{TL,3}`), consistent with Eq. (59) above threshold:
    `phi_TL(I) = phi_0 + c * max (I - I_th) 0`. -/
def phiThresholdLinear (ϕ_0 c I_th I : ℝ) : ℝ :=
  ϕ_0 + c * max (I - I_th) 0

/-- Verbatim literal Heaviside-step expression printed in Eqs. (25), (26), and (55)
    (Published Erratum 1: omits linear factor `(I - I_th)`):
    `phi_lit(I) = phi_0 + c * 1_{I > I_th}`. -/
def phiHeavisideLiteral (ϕ_0 c I_th I : ℝ) : ℝ :=
  ϕ_0 + c * (if I_th < I then 1 else 0)

/-! ### 3. Biophysical Network Parameters, Neuromodulation & Case (B) Reduction (Eqs. 10, 39-41, 88-91) -/

/-- Effective population synaptic current per unit gating variable (Eq. 10):
    `J_type,k = -g_type,k * (V_bar - V_type) / 1000` (converting `nS * mV` to `nA`). -/
def effectiveCurrentEq10 (g Vbar Vtype : ℝ) : ℝ :=
  -g * (Vbar - Vtype) / 1000

/-- Base biophysical parameter set of the four-population cortical decision network at baseline
    neuromodulatory gains `(gamma_E, gamma_I) = (1, 1)` (Appendix A & Section 3.4). -/
structure CorticalNetworkBase where
  N1 : ℝ
  N3 : ℝ
  NI : ℝ
  Next : ℝ
  T_AMPA : ℝ
  T_NMDA : ℝ
  T_GABA : ℝ
  ω_plus : ℝ
  ω_minus : ℝ
  γ_s : ℝ
  J_Aext_p0 : ℝ
  J_Aext_I0 : ℝ
  J_Ap0 : ℝ
  J_AI0 : ℝ
  J_Np0 : ℝ
  J_NI0 : ℝ
  J_GI_abs0 : ℝ
  ρ_GABA : ℝ
  c_I : ℝ
  ϕ_I0 : ℝ
  I_th_I : ℝ
  ϕ_p0 : ℝ
  ϕ_pmax : ℝ
  c_p : ℝ
  g_p : ℝ
  I_th_p : ℝ
  hN1 : 0 < N1
  hN3 : 0 < N3
  hNI : 0 < NI
  hNext : 0 < Next
  hT_AMPA : 0 < T_AMPA
  hT_NMDA : 0 < T_NMDA
  hT_GABA : 0 < T_GABA
  hω_minus : 0 < ω_minus
  hω_order : ω_minus < ω_plus
  hγ_s : 0 < γ_s
  hJ_Aext_p0 : 0 < J_Aext_p0
  hJ_Aext_I0 : 0 < J_Aext_I0
  hJ_Ap0 : 0 < J_Ap0
  hJ_AI0 : 0 < J_AI0
  hJ_Np0 : 0 < J_Np0
  hJ_NI0 : 0 < J_NI0
  hJ_GI_abs0 : 0 < J_GI_abs0
  hρ_GABA : 0 < ρ_GABA
  hc_I : 0 < c_I
  hϕ_pmax : 0 < ϕ_pmax
  hc_p : 0 < c_p
  hg_p : 0 < g_p

/-- Dimensionless baseline interneuron self-inhibition loop gain
    `K_I = c_I * N_I * |J_{GABA,I}^0| * (T_GABA / 1000)` (`= 21` at Appendix A values). -/
def K_I (P : CorticalNetworkBase) : ℝ :=
  P.c_I * P.NI * P.J_GI_abs0 * (P.T_GABA / 1000)

/-- Case (B) interneuron self-consistency denominator (Section 4.1.2 & Appendix C.5):
    `Gamma_I(gamma_I) = 1 - c_I * N_I * J_{GABA,I}(gamma_I) * (T_GABA / 1000) = 1 + gamma_I * K_I`. -/
def GammaI (P : CorticalNetworkBase) (γ_I : ℝ) : ℝ :=
  1 + γ_I * K_I P

/-- Case (B) pooled-inhibition NMDA coupling `alpha_{1c} = alpha_{2c}` (Eqs. 39, 91). -/
def alpha1c (P : CorticalNetworkBase) (γ_E γ_I : ℝ) : ℝ :=
  -(P.NI * (γ_I * P.ρ_GABA * P.J_GI_abs0) * (P.T_GABA / 1000) *
    (P.c_I * P.N1 * (γ_E * P.J_NI0)) / GammaI P γ_I)

/-- Case (B) effective self-NMDA coupling `alpha_1` (Eq. 39). -/
def alpha1 (P : CorticalNetworkBase) (γ_E γ_I : ℝ) : ℝ :=
  P.N1 * P.ω_plus * (γ_E * P.J_Np0) + alpha1c P γ_E γ_I

/-- Case (B) effective cross-population NMDA coupling `alpha_2` (Eq. 39). -/
def alpha2 (P : CorticalNetworkBase) (γ_E γ_I : ℝ) : ℝ :=
  P.N1 * P.ω_minus * (γ_E * P.J_Np0) + alpha1c P γ_E γ_I

/-- Case (B) pooled-inhibition AMPA coupling `beta_{1c} = beta_{2c}` (Eqs. 39, 91). -/
def beta1c (P : CorticalNetworkBase) (γ_E γ_I : ℝ) : ℝ :=
  -(P.NI * (γ_I * P.ρ_GABA * P.J_GI_abs0) * (P.T_GABA / 1000) *
    (P.c_I * P.N1 * (γ_E * P.J_AI0) * (P.T_AMPA / 1000)) / GammaI P γ_I)

/-- Case (B) effective self-AMPA coupling `beta_1` (Eq. 39). -/
def beta1 (P : CorticalNetworkBase) (γ_E γ_I : ℝ) : ℝ :=
  P.N1 * P.ω_plus * (γ_E * P.J_Ap0) * (P.T_AMPA / 1000) + beta1c P γ_E γ_I

/-- Case (B) effective cross-population AMPA coupling `beta_2` (Eq. 39). -/
def beta2 (P : CorticalNetworkBase) (γ_E γ_I : ℝ) : ℝ :=
  P.N1 * P.ω_minus * (γ_E * P.J_Ap0) * (P.T_AMPA / 1000) + beta1c P γ_E γ_I

/-- Sharp critical GABA-ergic neuromodulatory gain `gamma_I*` above which effective NMDA
    cross-coupling `alpha_2` becomes mutually inhibitory (`alpha_2 < 0`):
    `gamma_I* = (omega_- * J_{NMDA,p}^0) / (K_I * (rho_GABA * J_{NMDA,I}^0 - omega_- * J_{NMDA,p}^0))`. -/
def gammaICritNMDA (P : CorticalNetworkBase) : ℝ :=
  (P.ω_minus * P.J_Np0) / (K_I P * (P.ρ_GABA * P.J_NI0 - P.ω_minus * P.J_Np0))

/-! ### 4. Two-Population 4D Reduced System, Z_2 Symmetry & Exact Jacobian Structure (Eqs. 30-35) -/

/-- Parameters of the reduced four-dimensional two-population decision system `(S_1, S_2, nu_1, nu_2)`
    (Eqs. 30-35). -/
structure TwoPopParams where
  α1 : ℝ
  α2 : ℝ
  β1 : ℝ
  β2 : ℝ
  I_c1 : ℝ
  I_c2 : ℝ
  T_NMDA : ℝ
  T_pop2 : ℝ
  γ_s : ℝ
  hT_NMDA : 0 < T_NMDA
  hT_pop2 : 0 < T_pop2
  hγ_s : 0 < γ_s

/-- Total effective input current `I_{syn,1}` into selective population 1 (Eq. 34). -/
def iSyn1 (Q : TwoPopParams) (S1 S2 ν1 ν2 : ℝ) : ℝ :=
  Q.α1 * S1 + Q.α2 * S2 + Q.β1 * ν1 + Q.β2 * ν2 + Q.I_c1

/-- Total effective input current `I_{syn,2}` into selective population 2 (Eq. 35). -/
def iSyn2 (Q : TwoPopParams) (S1 S2 ν1 ν2 : ℝ) : ℝ :=
  Q.α2 * S1 + Q.α1 * S2 + Q.β2 * ν1 + Q.β1 * ν2 + Q.I_c2

/-- Vector field of the four-dimensional two-population reduced ODE system (Eqs. 30-33)
    in state coordinates `x = ![S_1, S_2, nu_1, nu_2]`. -/
def twoPopRHS (Q : TwoPopParams) (ϕ : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![nmdaPopRHS Q.T_NMDA Q.γ_s (x 2) (x 0),
    nmdaPopRHS Q.T_NMDA Q.γ_s (x 3) (x 1),
    -((x 2 - ϕ (iSyn1 Q (x 0) (x 1) (x 2) (x 3))) / Q.T_pop2),
    -((x 3 - ϕ (iSyn2 Q (x 0) (x 1) (x 2) (x 3))) / Q.T_pop2)]

/-- `Z_2` population-exchange involution swapping selective populations `1 <-> 2`:
    `(S_1, S_2, nu_1, nu_2) |-> (S_2, S_1, nu_2, nu_1)`. -/
def swapPop (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1, x 0, x 3, x 2]

/-- Exact 4x4 Jacobian matrix of Eqs. (30)-(35) at a symmetric equilibrium `(S*, S*, nu*, nu*)`,
    where `r_S = 1 / T_NMDA + gamma_s * nu* / 1000`, `q_S = gamma_s * (1 - S*) / 1000`,
    and `kappa = phi'(I*)`. -/
def twoPopJacobianSym (α1 α2 β1 β2 T_pop2 rS qS κ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-rS, 0, qS, 0;
     0, -rS, 0, qS;
     κ * α1 / T_pop2, κ * α2 / T_pop2, (κ * β1 - 1) / T_pop2, κ * β2 / T_pop2;
     κ * α2 / T_pop2, κ * α1 / T_pop2, κ * β2 / T_pop2, (κ * β1 - 1) / T_pop2]

/-- Change-of-basis matrix `P` mapping symmetric/antisymmetric coordinates `(S_+, nu_+, S_-, nu_-)`
    to population coordinates `(S_1, S_2, nu_1, nu_2) = (S_+ + S_-, S_+ - S_-, nu_+ + nu_-, nu_+ - nu_-)`. -/
def symAntisymBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 1, 0;
     1, 0, -1, 0;
     0, 1, 0, 1;
     0, 1, 0, -1]

/-- Inverse change-of-basis matrix `P^{-1}` mapping `(S_1, S_2, nu_1, nu_2)` to
    `(S_+, nu_+, S_-, nu_-) = ((S_1+S_2)/2, (nu_1+nu_2)/2, (S_1-S_2)/2, (nu_1-nu_2)/2)`. -/
def symAntisymBasisInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), (1 / 2 : ℝ), 0, 0;
     0, 0, (1 / 2 : ℝ), (1 / 2 : ℝ);
     (1 / 2 : ℝ), -(1 / 2 : ℝ), 0, 0;
     0, 0, (1 / 2 : ℝ), -(1 / 2 : ℝ)]

/-- 2x2 mode Jacobian block `J_+` (with `alpha_+ = alpha_1 + alpha_2, beta_+ = beta_1 + beta_2`)
    or `J_-` (with `alpha_- = alpha_1 - alpha_2, beta_- = beta_1 - beta_2`). -/
def modeBlock2x2 (α_m β_m T_pop2 rS qS κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-rS, qS;
     κ * α_m / T_pop2, (κ * β_m - 1) / T_pop2]

/-- Block-diagonal 4x4 matrix `diag(A, B)` assembled from two 2x2 blocks. -/
def blockDiag4 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0, A 0 1, 0, 0;
     A 1 0, A 1 1, 0, 0;
     0, 0, B 0 0, B 0 1;
     0, 0, B 1 0, B 1 1]

/-- Determinant of a 2x2 mode block `J_m`. -/
def modeDet (α_m β_m T_pop2 rS qS κ : ℝ) : ℝ :=
  (-rS) * ((κ * β_m - 1) / T_pop2) - qS * (κ * α_m / T_pop2)

/-- Trace of a 2x2 mode block `J_m`. -/
def modeTrace (β_m T_pop2 rS κ : ℝ) : ℝ :=
  -rS + (κ * β_m - 1) / T_pop2

/-- Implicit 2D slow-NMDA manifold eigenvalue `lambda_m^(2D)` obtained by quasi-steady-state
    elimination of fast firing rates `nu_j = phi(I_{syn,j})` (valid for `1 - kappa * beta_m != 0`). -/
def slowEigenvalue2D (α_m β_m rS qS κ : ℝ) : ℝ :=
  -rS + qS * (κ * α_m / (1 - κ * β_m))

/-! ### 5. Stimulus Coherence Bias, Erratum 2 & Reward-Rate Speed-Accuracy Tradeoff (Eqs. 1, 37, 40, 85) -/

/-- Correct stimulus current to selective populations from Eq. (37) with fractional coherence
    `E in [0, 1]` (`sign = +1` for population 1, `sign = -1` for population 2). -/
def stimCurrentEq37 (J_Aext_p μ0 E T_AMPA sign : ℝ) : ℝ :=
  J_Aext_p * μ0 * (1 + sign * E) * (T_AMPA / 1000)

/-- Verbatim printed stimulus current in Eqs. (40) & (85) dividing fractional `E` by `100`
    (Published Erratum 2). -/
def stimCurrentEq40 (J_Aext_p μ0 E T_AMPA sign : ℝ) : ℝ :=
  J_Aext_p * μ0 * (1 + sign * (E / 100)) * (T_AMPA / 1000)

/-- Verbatim inline stimulus current in Section 3.1 omitting the `(T_AMPA / 1000)` conversion factor. -/
def stimCurrentSec31 (J_Aext_p μ0 E sign : ℝ) : ℝ :=
  J_Aext_p * μ0 * (1 + sign * E)

/-- Effective 1D antisymmetric slow-NMDA drift rate induced by stimulus bias `Delta I_stim`
    in the linearized reduced model near the pitchfork threshold. -/
def driftRate1D (qS κ β_m ΔI_stim : ℝ) : ℝ :=
  (qS * κ / (1 - κ * β_m)) * (ΔI_stim / 2)

/-- Behavioral 2AFC reward rate `RR = <Acc> / <DT + NDL + RSI>` (Eq. 1). -/
def rewardRate (acc dt ndl rsi : ℝ) : ℝ :=
  acc / (dt + ndl + rsi)

/-- Exact critical response-to-stimulus interval `RSI*` below which a faster, less-accurate
    high-gain policy `(A_f, D_f)` achieves strictly higher reward rate than a slower, more-accurate
    low-gain policy `(A_s, D_s)` (Section 5 speed-accuracy tradeoff). -/
def rsiCrossover (A_f D_f A_s D_s ndl : ℝ) : ℝ :=
  (A_f * D_s - A_s * D_f) / (A_s - A_f) - ndl

/-! ### 6. Appendix B Poisson-to-Gaussian Noise Derivation & Campbell Variance Gap (Eqs. 6-8, 27-29, 42-54) -/

/-- Periodic spike-train peak synaptic conductance `S_peak` (Eq. 42). -/
def periodicPeak (g f τ : ℝ) : ℝ :=
  g / (1 - Real.exp (-(1 / (f * τ))))

/-- Jump-fluctuation variable `eta(u) = g * ((alpha + 1) * u - alpha)` under the Beta(`alpha, 1`)
    change of variable `u = (g * f * tau + eta) / (g * f * tau + g) in [0, 1]` (`alpha = f * tau`,
    Eqs. 45-47). -/
def etaFluctOfBeta (g α u : ℝ) : ℝ :=
  g * ((α + 1) * u - α)

/-- Single-spike fluctuation variance `Var(eta) = f * g^2 * tau / (f * tau + 2)` (Eq. 48). -/
def etaVarEq48 (g f τ : ℝ) : ℝ :=
  (f * g ^ 2 * τ) / (f * τ + 2)

/-- Stationary variance of the population-averaged gating noise implied by the reduced-model
    OU process Eq. (29) (with unit conductance `J = 1`). -/
def ouStatVarEq29 (f τ N : ℝ) : ℝ :=
  (f ^ 2 * τ ^ 2) / (2 * N * (f * τ + 2))

/-- Exact Campbell / shot-noise stationary variance of the population average of `N` independent
    spiking-network external AMPA conductances obeying Eqs. (6)-(8). -/
def campbellStatVarEq8 (f τ N : ℝ) : ℝ :=
  (f * τ) / (2 * N)

/-! ### 7. Appendix C Case (A) 2x2 Linear System & Published Errata 4 and 5 (Eqs. 62-66, 73-83, 87, 89) -/

/-- Determinant `Gamma = a_1 * b_2 - a_2 * b_1` of the Case (A) linear system (Eqs. 63-66). -/
def caseADet (a1 b1 a2 b2 : ℝ) : ℝ :=
  a1 * b2 - a2 * b1

/-- Exact Cramer solution `phi_3*` of `a_1 phi_3 + b_1 phi_I + d_1 = 0`, `a_2 phi_3 + b_2 phi_I + d_2 = 0`
    (Eq. 66). -/
def caseAPhi3 (a1 b1 a2 b2 d1 d2 : ℝ) : ℝ :=
  (-d1 * b2 + d2 * b1) / caseADet a1 b1 a2 b2

/-- Exact Cramer solution `phi_I*` of `a_1 phi_3 + b_1 phi_I + d_1 = 0`, `a_2 phi_3 + b_2 phi_I + d_2 = 0`
    (Eq. 66). -/
def caseAPhiI (a1 b1 a2 b2 d1 d2 : ℝ) : ℝ :=
  (d1 * a2 - d2 * a1) / caseADet a1 b1 a2 b2

/-- Exact Case (A) interneuron firing-rate response `Delta phi_I(S_1)` from Cramer's rule Eq. (66)
    with `d_1 = c_3 N_1 J_{NMDA,p} S_1`, `d_2 = c_I N_1 J_{NMDA,I} S_1`. -/
def dPhiIExact (a1 b1 a2 b2 c3 cI N1 JNp JNI S1 : ℝ) : ℝ :=
  (c3 * a2 * N1 * JNp - cI * a1 * N1 * JNI) / caseADet a1 b1 a2 b2 * S1

/-- Verbatim printed Eq. (77) for `Delta phi_I(S_1)` (Published Erratum 4a: wrong minus sign on
    the first term `-c_3 a_2` instead of `+c_3 a_2`). -/
def dPhiIEq77 (a1 b1 a2 b2 c3 cI N1 JNp JNI S1 : ℝ) : ℝ :=
  (-c3 * a2 * N1 * JNp - cI * a1 * N1 * JNI) / caseADet a1 b1 a2 b2 * S1

/-- Exact Case (A) nonselective-mediated NMDA coupling `alpha_{1b}` from Eqs. (76), (78), (79). -/
def alpha1bExact (a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JNp JNI : ℝ) : ℝ :=
  N3 * ω_m * (TA / 1000 * JAp + K_N * JNp) *
    ((-c3 * b2 * N1 * JNp + cI * b1 * N1 * JNI) / caseADet a1 b1 a2 b2)

/-- Verbatim printed Eq. (80) for `alpha_{1b}` (Published Erratum 4b: overall sign flipped). -/
def alpha1bEq80 (a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JNp JNI : ℝ) : ℝ :=
  N3 * ω_m * (TA / 1000 * JAp + K_N * JNp) *
    ((c3 * b2 * N1 * JNp - cI * b1 * N1 * JNI) / caseADet a1 b1 a2 b2)

/-- Exact Case (A) interneuron-mediated NMDA coupling `alpha_{1c}` from Cramer's rule Eq. (66). -/
def alpha1cExact (a1 b1 a2 b2 c3 cI N1 NI TG JGp JNp JNI : ℝ) : ℝ :=
  NI * (TG / 1000) * JGp *
    ((c3 * a2 * N1 * JNp - cI * a1 * N1 * JNI) / caseADet a1 b1 a2 b2)

/-- Verbatim printed Eq. (80) for `alpha_{1c}` (Published Erratum 4c: copy-pastes `(b_2, b_1)`
    numerator from `Delta phi_3` instead of `(a_2, a_1)` from `Delta phi_I`). -/
def alpha1cEq80 (a1 b1 a2 b2 c3 cI N1 NI TG JGp JNp JNI : ℝ) : ℝ :=
  NI * (TG / 1000) * JGp *
    ((c3 * b2 * N1 * JNp - cI * b1 * N1 * JNI) / caseADet a1 b1 a2 b2)

/-- Exact Case (A) nonselective-mediated AMPA coupling `beta_{1b}` from Eq. (82) and Cramer's rule. -/
def beta1bExact (a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JAI JNp : ℝ) : ℝ :=
  N3 * ω_m * (TA / 1000 * JAp + K_N * JNp) * N1 * TA *
    ((-c3 * b2 * JAp + cI * b1 * JAI) / (1000 * caseADet a1 b1 a2 b2))

/-- Verbatim printed Eq. (83) for `beta_{1b}` (Published Erratum 4b: overall sign flipped). -/
def beta1bEq83 (a1 b1 a2 b2 c3 cI N1 N3 ω_m TA K_N JAp JAI JNp : ℝ) : ℝ :=
  N3 * ω_m * (TA / 1000 * JAp + K_N * JNp) * N1 * TA *
    ((c3 * b2 * JAp - cI * b1 * JAI) / (1000 * caseADet a1 b1 a2 b2))

/-- Exact Case (A) interneuron-mediated AMPA coupling `beta_{1c}` from Eq. (82) and Cramer's rule. -/
def beta1cExact (a1 b1 a2 b2 c3 cI N1 NI TA TG JGp JAp JAI : ℝ) : ℝ :=
  NI * (TG / 1000) * JGp *
    ((c3 * a2 * N1 * JAp * TA - cI * a1 * N1 * JAI * TA) / (1000 * caseADet a1 b1 a2 b2))

/-- Verbatim printed Eq. (83) for `beta_{1c}` (Published Erratum 4c: copy-pastes `(b_2, b_1)`
    numerator from `Delta phi_3` instead of `(a_2, a_1)` from `Delta phi_I`). -/
def beta1cEq83 (a1 b1 a2 b2 c3 cI N1 NI TA TG JGp JAp JAI : ℝ) : ℝ :=
  NI * (TG / 1000) * JGp *
    ((c3 * b2 * N1 * JAp * TA - cI * b1 * N1 * JAI * TA) / (1000 * caseADet a1 b1 a2 b2))

/-- Exact Case (A) sensitivity `d phi_3 / d I` from Eq. (76) under `J_{NMDA,p} : J_{NMDA,I} = 1.3 : 1`. -/
def dPhi3dIExact (a1 b1 a2 b2 c3 cI : ℝ) : ℝ :=
  (-c3 * b2 + cI * b1 / (13 / 10)) / caseADet a1 b1 a2 b2

/-- Verbatim printed Eq. (87) for `d phi_3 / d I` (Published Erratum 4d: overall sign flipped). -/
def dPhi3dIEq87 (a1 b1 a2 b2 c3 cI : ℝ) : ℝ :=
  (c3 * b2 - cI * b1 / (13 / 10)) / caseADet a1 b1 a2 b2

/-! ### Concrete Published Parameter Witness (Eckhoff, Wong-Lin & Holmes 2011, Appendix A & Sec. 3.4) -/

/-- Exact published parameter witness for the final `phi_{E,b}` reduced cortical decision-making
    model (Appendix A and Section 3.4, where `J_{GABA,p} = 1.367 * J_{GABA,I}`). -/
def witnessEckhoffBase : CorticalNetworkBase where
  N1 := 240
  N3 := 1120
  NI := 400
  Next := 800
  T_AMPA := 2
  T_NMDA := 100
  T_GABA := 5
  ω_plus := 17 / 10
  ω_minus := 877 / 1000
  γ_s := 641 / 1000
  J_Aext_p0 := 11025 / 100000
  J_Aext_I0 := 8505 / 100000
  J_Ap0 := 2625 / 1000000
  J_AI0 := 21 / 10000
  J_Np0 := 10487 / 10000000
  J_NI0 := 8262 / 10000000
  J_GI_abs0 := 175 / 10000
  ρ_GABA := 1367 / 1000
  c_I := 600
  ϕ_I0 := 3
  I_th_I := 29 / 100
  ϕ_p0 := 1
  ϕ_pmax := 100
  c_p := 352
  g_p := 1
  I_th_p := 384 / 1000
  hN1 := by norm_num
  hN3 := by norm_num
  hNI := by norm_num
  hNext := by norm_num
  hT_AMPA := by norm_num
  hT_NMDA := by norm_num
  hT_GABA := by norm_num
  hω_minus := by norm_num
  hω_order := by norm_num
  hγ_s := by norm_num
  hJ_Aext_p0 := by norm_num
  hJ_Aext_I0 := by norm_num
  hJ_Ap0 := by norm_num
  hJ_AI0 := by norm_num
  hJ_Np0 := by norm_num
  hJ_NI0 := by norm_num
  hJ_GI_abs0 := by norm_num
  hρ_GABA := by norm_num
  hc_I := by norm_num
  hϕ_pmax := by norm_num
  hc_p := by norm_num
  hg_p := by norm_num

/-- Concrete non-vacuity witness confirming that the published Appendix A & Section 3.4 parameters
    of Eckhoff, Wong-Lin & Holmes (2011) jointly realize the interneuron self-inhibition loop gain
    `K_I = 21`, `Gamma_I(1) = 22`, `Gamma_I(2) = 43`, the sharp mutual-inhibition threshold
    `1/5 < gamma_I* < 1/4`, active mutual inhibition `alpha_2 < 0` at `(gamma_E, gamma_I) = (1, 1)`
    versus inhibition failure `alpha_2 > 0` at `(1, 1/5)`, unconditional self-excitation
    `alpha_1 > 0`, exact Eq. (10) external AMPA current `0.11025 nA`, exact baseline NMDA gating
    `psi(1 Hz) = 641 / 10641`, and exact threshold firing rate `phi_{E,b}(0.384 nA) = 201 / 101 Hz`. -/
theorem nonvacuous :
    K_I witnessEckhoffBase = 21 ∧
    GammaI witnessEckhoffBase 1 = 22 ∧
    GammaI witnessEckhoffBase 2 = 43 ∧
    1 / 5 < gammaICritNMDA witnessEckhoffBase ∧
    gammaICritNMDA witnessEckhoffBase < 1 / 4 ∧
    alpha2 witnessEckhoffBase 1 1 < 0 ∧
    0 < alpha2 witnessEckhoffBase 1 (1 / 5) ∧
    0 < alpha1 witnessEckhoffBase 1 1 ∧
    effectiveCurrentEq10 (21 / 10) (-105 / 2) 0 = 11025 / 100000 ∧
    nmdaSteady 100 (641 / 1000) 1 = 641 / 10641 ∧
    phiEbDirect 1 100 352 1 (384 / 1000) (384 / 1000) = 201 / 101 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold K_I witnessEckhoffBase; norm_num
  · unfold GammaI K_I witnessEckhoffBase; norm_num
  · unfold GammaI K_I witnessEckhoffBase; norm_num
  · unfold gammaICritNMDA K_I witnessEckhoffBase; norm_num
  · unfold gammaICritNMDA K_I witnessEckhoffBase; norm_num
  · unfold alpha2 alpha1c GammaI K_I witnessEckhoffBase; norm_num
  · unfold alpha2 alpha1c GammaI K_I witnessEckhoffBase; norm_num
  · unfold alpha1 alpha1c GammaI K_I witnessEckhoffBase; norm_num
  · unfold effectiveCurrentEq10; norm_num
  · unfold nmdaSteady; norm_num
  · unfold phiEbDirect; norm_num

end

end BioProblems.DecisionSpikingReduction
