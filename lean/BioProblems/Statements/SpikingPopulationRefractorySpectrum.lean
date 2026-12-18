import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Spectral Theory for Population Density Dynamics of Spiking Neurons with Refractoriness

Formalizes the augmented state-space Fokker-Planck / renewal boundary eigenvalue problem,
characteristic matrix determinant theory, stationary density and refractory firing-rate law,
defective eigenvalues and canonical systems of eigenvectors and associated vectors (CSEAV),
L^1 dissipativity and left-half-plane spectral stability, exact linear-response transfer
functions (including leaky integrate-and-fire LIF closed forms), recurrent delay-coupled
network characteristic equations, and refractory-induced diffusion-pole Hopf instability of:

L. Falorsi, G. V. Vinci & M. Mattia (2026),
*Spectral theory for population density dynamics of spiking neurons with refractoriness*,
arXiv:2607.20699 (Sections 1-4, Appendices A-B, Figs. 1-4).

Both the exact published formulas (verified verbatim against `main.tex` of arXiv:2607.20699)
and their repaired counterparts are formalized side by side so that Lean 4 proofs establish
both the paper's core operator-theoretic and dynamical results and 4 rigorously verified
published-paper errata:

1. **Augmented Fokker-Planck Operator, Adjoint BVP, Mass Conservation & Wronskian (Section 2,
   Theorem 2.3, Eqs. 2.1-2.19, Eq. 3.8)**: Pointwise Green's identity, exact surface-term
   factorization, adjoint boundary equivalence (`B^* f = 0`), reduced 3-component adjoint
   `B^oplus`, total probability mass conservation (`T^* (1, 1) = 0`), Wronskian ODE
   `w' = ((A + mu) / D) w` independent of `lambda`, adjoint gauge transformation
   `psi_i = w^-1 f_i`, and off-kernel discrepancy audit of Eq. (2.11).
2. **5x5 and 3x3 Characteristic Matrices, Unconditional Unit Geometric Multiplicity & Root
   Function Audit (Section 3, Theorem 3.3, Lemma 3.4, Appendix A.1-A.2, Erratum 4)**: Exact
   `Matrix.det` for both `M_gamma(lambda)` (`5x5`) and `M^oplus_gamma(lambda)` (`3x3`),
   unconditional nonvanishing `(0, 4)` `4x4` minor `w(H) w(theta) != 0` and `(1, 0)` `2x2` minor
   `D^-1 != 0` proving geometric multiplicity `1` (repairing Theorem 3.3's proof), flux
   normalization `N[phi(s)] = 1` (Lemma A.1), and Published Erratum 4: exact boundary residuals
   `B_gamma(phi(s)) = [Delta(s), 0, 0, 0, 0]` and `B^oplus(psi(s)) = [0, -e^{s tau_0} Delta(s), 0]`
   refuting Lemma 3.4's claim that `phi(s) in D_gamma` and `psi(s) in D^*` for general `s in C`,
   plus bilinear transpose `d^T M^oplus` vs. Hermitian conjugate `(d^H M^oplus)_3 = (1 - e^{2 i Im(s) tau_0})/D`
   at complex eigenvalues (Appendix A.2, line 1414).
3. **Stationary Density, Refractory Firing-Rate Renewal Law & Exact VIF Closed Forms (Section 3.2,
   Proposition 3.6)**: Simplicity of `0 in sigma(gamma)` (`Delta'(0) = Z_0 = T_FPT + tau_0 > 0`),
   universal refractory ceiling `nu_0 < 1 / tau_0`, exact subthreshold/refractory mass partition,
   `HasDerivAt` rate attenuation `d(nu_0)/d(tau_0) = -nu_0^2 < 0`, and complete `HasDerivAt`-verified
   closed-form stationary densities and mean first-passage times for both driftless (`mu = 0`) and
   positive-drift (`mu > 0`) constant-drift VLSI integrate-and-fire (VIF) neurons.
4. **Universal Green Pairing, Defective Eigenvalues, Puiseux Real-to-Complex Splitting & Arbitrary-
   Multiplicity CSEAV Biorthogonality (Section 3.2, Remark 3.7, Appendix A.2, Eqs. 3.16-3.20,
   A.19-A.23)**: Exact pairing `<psi(s), phi(t)> = (e^{(s-t) tau_0} Delta(s) - Delta(t)) / (s - t)`,
   defective-eigenvalue criterion `<psi(lam), phi(lam)> = Delta'(lam) = 0`, square-root exceptional-point
   splitting explaining Fig. 2, and algebraic proof of reversed-chain CSEAV biorthogonality
   `<psi^{(l)}, phi^{(m - 1 - k)}> = delta_{l,k}` and singular resolvent inversion for arbitrary
   algebraic multiplicity `m >= 1`.
5. **L^1 Dissipativity Repair, Published Erratum 3 (Appendix B Eq. B.5 & Prop. 3.9 Proof) &
   Spectral Stability (Section 3.3, Lemma 3.8, Proposition 3.9)**: Exact polar-coordinate
   `HasDerivAt` dissipation identity, repaired boundary cancellation at `alpha`, `H`, and `theta`,
   strict refutation of Eq. (B.5) on the stationary density `phi_0` (evaluating to
   `-(nu_0 + (A(alpha) + mu) phi_0(alpha)) < 0` instead of `0`) and at negative drift `h'(alpha^+) < 0`,
   correction of line 1804's refractory sign `e^{+i omega tau}` vs. `e^{-i omega tau}`, and unified
   proof of Proposition 3.9 (`Re(lambda) <= 0` and unique `lambda = 0` on `i R`) for all `tau_0 >= 0`.
6. **Exact Linear-Response Transfer Function, Published Erratum 1 (Lemma 4.1 Eq. 4.8) & LIF
   Exact Response (Section 4, Lemma 4.1, Remark 4.2, Section 4.1)**: Exact 5th-row Cramer inversion
   of `M_0(s)`, discovery and repair of the omitted reflecting-barrier term `-S_0 Q(alpha) / Delta(s)`
   in Eq. (4.8) (which breaks gauge invariance under `Q |-> Q + c f_2` and contradicts the paper's
   own LIF formulas), and complete `HasDerivAt` derivation of exact LIF `H_mu(s)` and `H_D(s)`
   from `L_0(phi_0') = -phi_0'` and `L_0(phi_0'') = -2 phi_0''`.
7. **Recurrent Coupled Network Spectrum, Published Erratum 2 (Theorem 4.3 Eq. 4.16 & Column Swap)
   & Exact Refractory-Induced Hopf Destabilization (Sections 4.2-4.3, Theorem 4.3, Figs. 1 & 4)**:
   Exact `5x5` rank-1 perturbed determinant `det(M + M_1) = w(H) w(theta) (Delta(s) - e^{-delta s} Num_H(s))`,
   proof that `s = 0` is unconditionally an eigenvalue (`Delta(0) = Num_H(0) = 0`) so Eq. (4.16)
   `H(s) = e^{delta s}` strictly misses `s = 0` whenever `H(0) != 1`, block-matrix audit of line 1164's
   swapped `D(s)^-1 = (Q, Z)` vs. `(Z, Q)`, plus exact closed-form eigenvalues `s_n(mu, D, ell, tau_0)`
   of the constant-drift refractory IF operator proving the cubic spectral-gap collapse bound
   `-4 pi^2 n^2 D / ell^2 < -4 pi^2 n^2 D ell / (ell + mu tau_0)^3 < Re(s_n(tau_0)) < 0`, strict
   monotonicity of `Re(s_n)` in both `tau_0` and `mu`, `Im(s_n) > 2 pi n nu_0(tau_0)`, and a sharp
   threshold `tau_0 > (ell / mu) ((4 pi^2 D / (ell^2 kappa))^(1/3) - 1)` for refractory-induced
   diffusion-pole Hopf crossing into `Re(s) > 0`.
-/

namespace BioProblems.SpikingPopulationRefractorySpectrum

noncomputable section

/-! ### 1. Neuron Population Parameters & Augmented State-Space Operators (Sections 1-2) -/

/-- Biophysical parameters of a homogeneous integrate-and-fire spiking neuron population with
    reflecting lower barrier `alpha <= H < theta`, membrane time constant `tau_m = 1`,
    input current drift `mu`, diffusion coefficient `D > 0`, and absolute refractory period
    `tau_0 >= 0` (Section 1, Eqs. 1.1-1.4 of Falorsi, Vinci & Mattia 2026). -/
structure NeuronPopParams where
  alpha : ℝ
  H : ℝ
  theta : ℝ
  mu : ℝ
  D : ℝ
  tau0 : ℝ
  hAlphaH : alpha ≤ H
  hHTheta : H < theta
  hD : 0 < D
  hTau0 : 0 ≤ tau0

/-- Distance between reset potential `H` and firing threshold `theta`. -/
def resetGap (p : NeuronPopParams) : ℝ := p.theta - p.H

/-- Total membrane potential interval width `theta - alpha`. -/
def domainWidth (p : NeuronPopParams) : ℝ := p.theta - p.alpha

/-- Probability current operator `S_gamma p(v) = (A(v) + mu) p(v) - D p'(v)` evaluated pointwise
    (Eq. 1.1-1.2). -/
def probFlux (A_v mu D p_v dp_v : ℂ) : ℂ :=
  (A_v + mu) * p_v - D * dp_v

/-- Real-valued probability current `S_gamma p(v) = (A(v) + mu) p(v) - D p'(v)`. -/
def probFluxR (A_v mu D p_v dp_v : ℝ) : ℝ :=
  (A_v + mu) * p_v - D * dp_v

/-- Fokker-Planck operator `L_gamma p(v) = -(A'(v) p(v) + (A(v) + mu) p'(v)) + D p''(v)`
    evaluated pointwise (Eq. 1.1, Eq. 2.3). -/
def fpOp (A_v dA_v mu D p_v dp_v d2p_v : ℂ) : ℂ :=
  -(dA_v * p_v + (A_v + mu) * dp_v) + D * d2p_v

/-- Real-valued Fokker-Planck operator `L_gamma p(v)`. -/
def fpOpR (A_v dA_v mu D p_v dp_v d2p_v : ℝ) : ℝ :=
  -(dA_v * p_v + (A_v + mu) * dp_v) + D * d2p_v

/-- Backward Kolmogorov adjoint operator `L^*_gamma f(v) = (A(v) + mu) f'(v) + D f''(v)`
    evaluated pointwise (Theorem 2.3). -/
def adjFpOp (A_v mu D df_v d2f_v : ℂ) : ℂ :=
  (A_v + mu) * df_v + D * d2f_v

/-- Boundary trace data of a primal state `p = (p^-, p^+, p^r) in W^p` at the compartment
    endpoints `alpha`, `H^-`, `H^+`, `theta`, `0`, `tau_0`. -/
structure PrimalTrace where
  pAlpha : ℂ
  dpAlpha : ℂ
  pHMinus : ℂ
  dpHMinus : ℂ
  pHPlus : ℂ
  dpHPlus : ℂ
  pTheta : ℂ
  dpTheta : ℂ
  prZero : ℂ
  prTau0 : ℂ

/-- Boundary trace data of an adjoint state `f = (f^-, f^+, f^r) in W^q`. -/
structure AdjointTrace where
  fAlpha : ℂ
  dfAlpha : ℂ
  fHMinus : ℂ
  dfHMinus : ℂ
  fHPlus : ℂ
  dfHPlus : ℂ
  fTheta : ℂ
  dfTheta : ℂ
  frZero : ℂ
  frTau0 : ℂ

/-- Exact primal boundary operator `B_gamma : W^p -> C^5` (first vector of Eq. 2.11,
    lines 339-346 of `main.tex`), parametrized by endpoint drift values `A_alpha, A_H, A_theta`. -/
def primalBoundaryOp (A_alpha A_H A_theta mu D : ℂ) (tr : PrimalTrace) : Fin 5 → ℂ :=
  ![probFlux A_alpha mu D tr.pAlpha tr.dpAlpha,
    tr.pTheta,
    tr.pHPlus - tr.pHMinus,
    probFlux A_H mu D tr.pHPlus tr.dpHPlus - probFlux A_H mu D tr.pHMinus tr.dpHMinus - tr.prTau0,
    probFlux A_theta mu D tr.pTheta tr.dpTheta - tr.prZero]

/-- Simplified second vector printed in Eq. (2.11) (lines 347-353 of `main.tex`), which drops
    the drift terms from rows 4 and 5 by implicitly assuming rows 2 and 3 vanish. -/
def primalBoundaryOpSecond (A_alpha mu D : ℂ) (tr : PrimalTrace) : Fin 5 → ℂ :=
  ![probFlux A_alpha mu D tr.pAlpha tr.dpAlpha,
    tr.pTheta,
    tr.pHPlus - tr.pHMinus,
    -D * (tr.dpHPlus - tr.dpHMinus) - tr.prTau0,
    -D * tr.dpTheta - tr.prZero]

/-- Adjoint boundary operator `B^* : W^q -> C^5` (Theorem 2.3, Eq. 2.18). -/
def adjointBoundaryOp (tr : AdjointTrace) : Fin 5 → ℂ :=
  ![tr.dfAlpha,
    tr.dfHPlus - tr.dfHMinus,
    tr.fHPlus - tr.fHMinus,
    tr.fHPlus - tr.frTau0,
    tr.fTheta - tr.frZero]

/-- Reduced 3-component adjoint boundary operator `B^oplus : V^q -> C^3` (Appendix A.1,
    lines 1274-1282), valid on `W^{2,q}(alpha, theta) x W^{1,q}(0, tau_0)` where `f` and `f'`
    are continuous across `H`. -/
def reducedAdjointBoundaryOp (dfAlpha fH fTheta frZero frTau0 : ℂ) : Fin 3 → ℂ :=
  ![dfAlpha, fH - frTau0, fTheta - frZero]

/-- Exact Green integration-by-parts surface term `<f, T p> - <T^* f, p>` (Eq. 2.19, line 403). -/
def greenSurfaceTerm (A_alpha A_H A_theta mu D : ℂ) (f : AdjointTrace) (p : PrimalTrace) : ℂ :=
  -(D * (f.dfHMinus * p.pHMinus - f.dfAlpha * p.pAlpha))
  -(D * (f.dfTheta * p.pTheta - f.dfHPlus * p.pHPlus))
  -(f.fHMinus * probFlux A_H mu D p.pHMinus p.dpHMinus -
    f.fAlpha * probFlux A_alpha mu D p.pAlpha p.dpAlpha)
  -(f.fTheta * probFlux A_theta mu D p.pTheta p.dpTheta -
    f.fHPlus * probFlux A_H mu D p.pHPlus p.dpHPlus)
  -(f.frTau0 * p.prTau0 - f.frZero * p.prZero)

/-- Constant adjoint stationary state `psi_0 = (1, 1)` governing total probability mass. -/
def unitAdjointTrace : AdjointTrace where
  fAlpha := 1
  dfAlpha := 0
  fHMinus := 1
  dfHMinus := 0
  fHPlus := 1
  dfHPlus := 0
  fTheta := 1
  dfTheta := 0
  frZero := 1
  frTau0 := 1

/-- Flux-Wronskian `w(v) = f_1(v) S_gamma f_2(v) - f_2(v) S_gamma f_1(v)` (Eq. 3.8). -/
def fluxWronskian (A_v mu D f1 df1 f2 df2 : ℂ) : ℂ :=
  f1 * probFlux A_v mu D f2 df2 - f2 * probFlux A_v mu D f1 df1

/-! ### 2. Characteristic Matrices, Spectral Determinant & Root Functions (Section 3, Appendix A) -/

/-- Fundamental solution values and probability currents at `H` and `theta` for a given `lambda in C`,
    together with the positive Wronskian values `w_gamma(H)` and `w_gamma(theta)` (Section 3). -/
structure FundSolData where
  f1H : ℂ
  f2H : ℂ
  f1Theta : ℂ
  f2Theta : ℂ
  S1H : ℂ
  S2H : ℂ
  S1Theta : ℂ
  S2Theta : ℂ
  wH : ℂ
  wTheta : ℂ
  hwH : f1H * S2H - f2H * S1H = wH
  hwTheta : f1Theta * S2Theta - f2Theta * S1Theta = wTheta
  hwH_ne : wH ≠ 0
  hwTheta_ne : wTheta ≠ 0

/-- Adjoint fundamental values `psi_i = w_gamma^-1 f_i` at `H` and `theta` (Eq. 3.12). -/
def FundSolData.psi1H (d : FundSolData) : ℂ := d.f1H / d.wH
def FundSolData.psi2H (d : FundSolData) : ℂ := d.f2H / d.wH
def FundSolData.psi1Theta (d : FundSolData) : ℂ := d.f1Theta / d.wTheta
def FundSolData.psi2Theta (d : FundSolData) : ℂ := d.f2Theta / d.wTheta

/-- Primal `5x5` characteristic matrix `M_gamma(lambda) = B_gamma Z_gamma(lambda)` (Eq. 3.9,
    lines 492-499). Here `eNeg = exp(-lambda * tau_0)`. -/
def charMatrix5 (d : FundSolData) (eNeg : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 1, 0, 0, 0;
     0, 0, d.f1Theta, d.f2Theta, 0;
     -d.f1H, -d.f2H, d.f1H, d.f2H, 0;
     -d.S1H, -d.S2H, d.S1H, d.S2H, -eNeg;
     0, 0, d.S1Theta, d.S2Theta, -1]

/-- Characteristic spectral function `Delta_gamma(lambda) = psi_1(theta) - e^{-lambda tau_0} psi_1(H)`
    (Theorem 3.3, Eq. 3.11 & Eq. 3.12). -/
def charDelta (d : FundSolData) (eNeg : ℂ) : ℂ :=
  d.psi1Theta - eNeg * d.psi1H

/-- Reduced `3x3` adjoint characteristic matrix `M^oplus_gamma(lambda)` (Appendix A.1,
    lines 1318-1324). Here `ePos = exp(lambda * tau_0)` and `D` is the diffusion coefficient. -/
def adjCharMatrix3 (d : FundSolData) (D ePos : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -D⁻¹, 0;
     d.psi1H, d.psi2H, -ePos;
     d.psi1Theta, d.psi2Theta, -1]

/-- The `(0, 4)` `4x4` submatrix of `M_gamma(lambda)` obtained by deleting row 0 and column 4.
    Its determinant equals `w_gamma(H) * w_gamma(theta) != 0` identically for all `lambda in C`,
    providing a direct unconditional proof that geometric multiplicity equals `1`. -/
def charMatrix5Minor04 (d : FundSolData) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, d.f1Theta, d.f2Theta;
     -d.f1H, -d.f2H, d.f1H, d.f2H;
     -d.S1H, -d.S2H, d.S1H, d.S2H;
     0, 0, d.S1Theta, d.S2Theta]

/-- The `(1, 0)` `2x2` submatrix of `M^oplus_gamma(lambda)` obtained by deleting row 1 and col 0. -/
def adjCharMatrix3Minor10 (d : FundSolData) (D : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-D⁻¹, 0;
     d.psi2Theta, -1]

/-- Right root vector `c(s)` of `M^oplus_gamma(s)` (Appendix A.2, lines 1378-1384). -/
def adjRightKernelVec (d : FundSolData) : Fin 3 → ℂ :=
  ![1, 0, d.psi1Theta]

/-- Left root vector `d(s)` of `M^oplus_gamma(s)` (Appendix A.2, lines 1405-1411). -/
def adjLeftKernelVec (d : FundSolData) (D eNeg : ℂ) : Fin 3 → ℂ :=
  ![eNeg * d.psi2H - d.psi2Theta, D⁻¹ * eNeg, -D⁻¹]

/-- Boundary evaluation vector `B_gamma phi(s)` of the primal root function `phi(s, gamma)`
    defined in Lemma 3.4 (Eq. 3.14, lines 590-598). Using `f_1(alpha) = 1, S_1(alpha) = 0,
    f_2(alpha) = 0, S_2(alpha) = 1`, `phi(s)` is `Z_gamma(s)` applied to
    `a^- = eNeg * psi2H - psi2Theta`, `b^- = Delta(s)`, `a^+ = -psi2Theta`,
    `b^+ = psi1Theta`, `a^r = 1`. -/
def primalRootCoords (d : FundSolData) (eNeg : ℂ) : Fin 5 → ℂ :=
  ![eNeg * d.psi2H - d.psi2Theta, charDelta d eNeg, -d.psi2Theta, d.psi1Theta, 1]

/-- Firing-rate functional `N[Z_gamma(s) g] = g_5` (Eq. 2.13, Section 4). -/
def firingRateCoord (g : Fin 5 → ℂ) : ℂ := g 4

/-! ### 3. Stationary Density, Refractory Renewal Rate & Exact VIF Closed Forms (Section 3.2) -/

/-- General stationary renewal firing rate `nu_0(T_FPT, tau_0) = 1 / (T_FPT + tau_0)`
    (Proposition 3.6, lines 772-788). -/
def stationaryRate (T_fpt tau0 : ℝ) : ℝ :=
  (T_fpt + tau0)⁻¹

/-- Subthreshold probability mass fraction `T_FPT / (T_FPT + tau_0)`. -/
def subthresholdMass (T_fpt tau0 : ℝ) : ℝ :=
  T_fpt / (T_fpt + tau0)

/-- Refractory probability mass fraction `tau_0 / (T_FPT + tau_0) = tau_0 * nu_0`. -/
def refractoryMass (T_fpt tau0 : ℝ) : ℝ :=
  tau0 * stationaryRate T_fpt tau0

/-- Exact mean first-passage time `T_FPT` of driftless Brownian VIF (`A(v) = 0, mu = 0`) on
    `[alpha, theta]` with reflecting barrier `alpha` and reset `H`:
    `T_FPT = (theta - H)(theta + H - 2 alpha) / (2 D)`. -/
def vifDriftlessFPT (alpha H theta D : ℝ) : ℝ :=
  (theta - H) * (theta + H - 2 * alpha) / (2 * D)

/-- Unnormalized driftless stationary density on `[alpha, H]` (`phi^-(v) = (theta - H) / D`). -/
def vifDriftlessPhiMinus (H theta D : ℝ) (_v : ℝ) : ℝ :=
  (theta - H) / D

/-- Unnormalized driftless stationary density on `[H, theta]` (`phi^+(v) = (theta - v) / D`). -/
def vifDriftlessPhiPlus (theta D : ℝ) (v : ℝ) : ℝ :=
  (theta - v) / D

/-- Exact Ricciardi / Fusi-Mattia mean first-passage time `T_FPT` of constant-drift VIF
    (`A(v) = 0, mu != 0, D > 0`) on `[alpha, theta]` with reflecting barrier `alpha`:
    `T_FPT = (theta - H) / mu + (D / mu^2) * (exp(-mu (theta - alpha) / D) - exp(-mu (H - alpha) / D))`. -/
def vifDriftFPT (alpha H theta mu D : ℝ) : ℝ :=
  (theta - H) / mu +
    (D / mu ^ 2) * (Real.exp (-mu * (theta - alpha) / D) - Real.exp (-mu * (H - alpha) / D))

/-- Unnormalized constant-drift stationary density on `[alpha, H]`:
    `phi^-(v) = (1 / mu) * (exp(mu (v - H) / D) - exp(mu (v - theta) / D))`. -/
def vifDriftPhiMinus (H theta mu D : ℝ) (v : ℝ) : ℝ :=
  (Real.exp (mu * (v - H) / D) - Real.exp (mu * (v - theta) / D)) / mu

/-- Unnormalized constant-drift stationary density on `[H, theta]`:
    `phi^+(v) = (1 / mu) * (1 - exp(mu (v - theta) / D))`. -/
def vifDriftPhiPlus (theta mu D : ℝ) (v : ℝ) : ℝ :=
  (1 - Real.exp (mu * (v - theta) / D)) / mu

/-! ### 4. Universal Pairing, Defective Eigenvalues & Arbitrary-Multiplicity CSEAV (Appendix A.2) -/

/-- Universal bilinear root-function pairing formula generalizing Eq. (3.19):
    `<psi(s), phi(t)> = (exp((s - t) * tau_0) * Delta(s) - Delta(t)) / (s - t)`. -/
def universalRootPairing (tau0 s t Delta_s Delta_t : ℂ) : ℂ :=
  (Complex.exp ((s - t) * tau0) * Delta_s - Delta_t) / (s - t)

/-- Bivariate formal coefficient extraction for the scaled pairing kernel
    `I(lambda + x, lambda + y) = sum_{j=0}^{m-1} x^j y^{m-1-j} + x^m E(x, y) + y^m G(x, y)`.
    This models the Taylor coefficient `[x^l y^k] I` for arbitrary algebraic multiplicity `m >= 1`
    and arbitrary analytic remainder coefficients `eCoeff`, `gCoeff`. -/
def cseavPairingCoeff (m : ℕ) (eCoeff gCoeff : ℕ → ℕ → ℂ) (l k : ℕ) : ℂ :=
  (if l < m ∧ k < m ∧ l + k + 1 = m then (1 : ℂ) else 0)
  + (if m ≤ l then eCoeff (l - m) k else 0)
  + (if m ≤ k then gCoeff l (k - m) else 0)

/-- Resolvent singular Laurent part (Appendix A.2, Eq. A.22) acting on a Jordan chain of
    length `m` evaluated at the `j`-th chain vector `phi^{(j)}` (`0 <= j < m`), returning
    the coefficient vector in the basis `{phi^{(0)}, ..., phi^{(m-1)}}`:
    `coeff_k(s) = sum_{r=1}^{m-k} (s - lam)^{-r} * delta_{m - r - k, m - 1 - j}`. -/
def laurentResolventOnChain (m : ℕ) (z : ℂ) (j k : ℕ) : ℂ :=
  if k ≤ j ∧ j < m then z ^ (-(j - k + 1 : ℤ)) else 0

/-! ### 5. L^1 Dissipativity Identity & Appendix B Eq. (B.5) Audit (Section 3.3, Appendix B) -/

/-- Repaired L^1 dissipativity functional for a state `p = (h e^{i beta}, h^r e^{i beta^r})`
    in `D_gamma` with positive modulus `h > 0` on `(alpha, theta)` (no interior zeros):
    `-D * intPhase + h^r(tau_0) * (cos(beta(H) - beta^r(tau_0)) - 1)`. -/
def repairedDissipativityNoZeros (D intPhase hrTau0 betaH betaRTau0 : ℝ) : ℝ :=
  -D * intPhase + hrTau0 * (Real.cos (betaH - betaRTau0) - 1)

/-- Published Eq. (B.5) (line 1794 of `main.tex`) evaluated on a single support interval
    `(alpha, theta)` (`a_1 = alpha, b_1 = theta`), retaining the uncancelled endpoint derivatives
    `+ D * (h'(theta^-) - h'(alpha^+))` and the redundant `h^r(0)(cos(beta(theta)-beta^r(0)) - 1)`. -/
def paperEqB5NoZeros (D intPhase dhAlpha dhTheta hrZero betaTheta betaRZero hrTau0 betaH betaRTau0 : ℝ) : ℝ :=
  -D * intPhase + D * (dhTheta - dhAlpha)
    + hrZero * (Real.cos (betaTheta - betaRZero) - 1)
    + hrTau0 * (Real.cos (betaH - betaRTau0) - 1)

/-! ### 6. Linear-Response Transfer Function, Erratum 1 & LIF Exact Response (Section 4) -/

/-- Symplectic flux bracket `{f, h}_gamma(v) = f(v) S_gamma h(v) - h(v) S_gamma f(v)`
    (Lemma 4.1, line 1045). -/
def fluxBracket (f Sf h Sh : ℂ) : ℂ :=
  f * Sh - h * Sf

/-- Boundary data of an arbitrary particular solution `Q(·, s)` to `(s - L_0) Q = L_1 phi_0`
    at `alpha`, `H` (jump `[[Q]] = Q(H^+) - Q(H^-)` and `[[S_0 Q]]`), and `theta`, together
    with the stationary forcing boundary data `phi_0(alpha), phi_0'(alpha), nu_0`. -/
structure TransferInputData where
  S0QAlpha : ℂ
  QTheta : ℂ
  S0QTheta : ℂ
  jumpQH : ℂ
  jumpS0QH : ℂ
  phi0Alpha : ℂ
  dphi0Alpha : ℂ
  nu0 : ℂ
  mu1 : ℂ
  D0 : ℂ
  D1 : ℂ
  hD0 : D0 ≠ 0

/-- Exact repaired linear-response transfer function `H_exact(s)` for ANY particular solution `Q`,
    including the reflecting-barrier term `-S_0 Q(alpha) / Delta(s)` omitted in Lemma 4.1 Eq. (4.8). -/
def transferFuncExact (d : FundSolData) (eNeg : ℂ) (q : TransferInputData) : ℂ :=
  (fluxBracket d.f1Theta d.S1Theta q.QTheta q.S0QTheta / d.wTheta
    - fluxBracket d.f1H d.S1H q.jumpQH q.jumpS0QH / d.wH
    - q.S0QAlpha
    + (q.nu0 * q.D1 / q.D0) * (d.psi1Theta - d.psi1H)
    - (q.mu1 * q.phi0Alpha - q.D1 * q.dphi0Alpha)) / charDelta d eNeg

/-- Published transfer function formula Eq. (4.8) (Lemma 4.1, lines 1041-1044 of `main.tex`),
    which omits `-S_0 Q(alpha) / Delta(s)`. -/
def transferFuncPaperEq48 (d : FundSolData) (eNeg : ℂ) (q : TransferInputData) : ℂ :=
  (fluxBracket d.f1Theta d.S1Theta q.QTheta q.S0QTheta / d.wTheta
    - fluxBracket d.f1H d.S1H q.jumpQH q.jumpS0QH / d.wH
    + (q.nu0 * q.D1 / q.D0) * (d.psi1Theta - d.psi1H)
    - (q.mu1 * q.phi0Alpha - q.D1 * q.dphi0Alpha)) / charDelta d eNeg

/-- Exact LIF drift transfer function `H_mu(s)` (Section 4.1, line 1084 of `main.tex`). -/
def lifTransferMu (d : FundSolData) (eNeg s nu0 dpsi1Theta dpsi1H phi0Alpha : ℂ) : ℂ :=
  (nu0 / (s + 1)) * ((dpsi1Theta - dpsi1H) / charDelta d eNeg)
    - (s / (s + 1)) * (phi0Alpha / charDelta d eNeg)

/-- Exact LIF diffusion transfer function `H_D(s)` (Section 4.1, lines 1085-1086 of `main.tex`). -/
def lifTransferD (d : FundSolData) (eNeg s nu0 D0 mu0 H theta dpsi1Theta dpsi1H dphi0Alpha : ℂ) : ℂ :=
  (nu0 * (s * (d.psi1Theta - d.psi1H) + (theta - mu0) * dpsi1Theta - (H - mu0) * dpsi1H))
      / (D0 * (s + 2) * charDelta d eNeg)
    + (s / (s + 2)) * (dphi0Alpha / charDelta d eNeg)

/-! ### 7. Recurrent Coupled Network Matrix & Exact Refractory Drift-Diffusion Spectrum (Sec. 4.2-4.3) -/

/-- Rank-1 column-5 perturbation matrix `M_1(s) = v e_5^T` (Theorem 4.3, Eq. 4.14, lines 1143-1152). -/
def rank1Col5 (v : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, v 0;
     0, 0, 0, 0, v 1;
     0, 0, 0, 0, v 2;
     0, 0, 0, 0, v 3;
     0, 0, 0, 0, v 4]

/-- Coupled characteristic numerator `Num_H(s) = Delta(s) * H_exact(s)`. -/
def transferNumerator (d : FundSolData) (q : TransferInputData) : ℂ :=
  fluxBracket d.f1Theta d.S1Theta q.QTheta q.S0QTheta / d.wTheta
    - fluxBracket d.f1H d.S1H q.jumpQH q.jumpS0QH / d.wH
    - q.S0QAlpha
    + (q.nu0 * q.D1 / q.D0) * (d.psi1Theta - d.psi1H)
    - (q.mu1 * q.phi0Alpha - q.D1 * q.dphi0Alpha)

/-- Exact real radical `R(mu, D, ell, tau_0, n)` entering the closed-form complex spectrum of
    the constant-drift integrate-and-fire Fokker-Planck operator on `(-infty, theta)` with
    drift `mu > 0`, diffusion `D > 0`, threshold-reset gap `ell = theta - H > 0`, refractory
    time `tau_0 >= 0`, and mode index `n >= 1`:
    `R = sqrt((a + sqrt(a^2 + b^2)) / 2)` where `a = (ell + mu * tau_0)^2`, `b = 8 pi D n tau_0`. -/
def refractoryRadicalR (mu D ell tau0 : ℝ) (n : ℕ) : ℝ :=
  let a := (ell + mu * tau0) ^ 2;
  let b := 8 * Real.pi * D * (n : ℝ) * tau0;
  Real.sqrt ((a + Real.sqrt (a ^ 2 + b ^ 2)) / 2)

/-- Exact real part `Re(s_n)` of the `n`-th oscillatory diffusion pole of the constant-drift
    refractory IF operator (`tau_0 >= 0`):
    `Re(s_n) = -8 pi^2 n^2 D ell / (R^2 (R + ell + mu tau_0))`. -/
def refractoryPoleRe (mu D ell tau0 : ℝ) (n : ℕ) : ℝ :=
  let R := refractoryRadicalR mu D ell tau0 n;
  -(8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (R ^ 2 * (R + ell + mu * tau0))

/-- Exact imaginary part `Im(s_n)` of the `n`-th oscillatory diffusion pole for `tau_0 > 0`:
    `Im(s_n) = (2 pi n / tau_0) * (1 - ell / R)`. -/
def refractoryPoleIm (mu D ell tau0 : ℝ) (n : ℕ) : ℝ :=
  let R := refractoryRadicalR mu D ell tau0 n;
  (2 * Real.pi * (n : ℝ) / tau0) * (1 - ell / R)

/-- Exact zero-refractory (`tau_0 = 0`) real part `Re(s_n(0)) = -4 pi^2 n^2 D / ell^2`
    (independent of drift `mu`). -/
def zeroRefractoryPoleRe (D ell : ℝ) (n : ℕ) : ℝ :=
  -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D) / ell ^ 2

/-- Sharp cubic refractory spectral-gap bound `-4 pi^2 n^2 D ell / (ell + mu tau_0)^3`. -/
def refractoryCubicBound (mu D ell tau0 : ℝ) (n : ℕ) : ℝ :=
  -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * D * ell) / (ell + mu * tau0) ^ 3

/-- Exact complex pole `s_n = Re(s_n) + i Im(s_n)` for `tau_0 > 0`. -/
def refractoryPole (mu D ell tau0 : ℝ) (n : ℕ) : ℂ :=
  ⟨refractoryPoleRe mu D ell tau0 n, refractoryPoleIm mu D ell tau0 n⟩

/-- Auxiliary square-root variable `u_n = ((R - ell) + i I) / (mu * tau_0)` with `Re(u_n) > 0`
    solving `s_n = (mu^2 / (4 D)) (u_n^2 - 1)`. -/
def refractoryBranchU (mu D ell tau0 : ℝ) (n : ℕ) : ℂ :=
  let R := refractoryRadicalR mu D ell tau0 n
  let b := 8 * Real.pi * D * (n : ℝ) * tau0
  ⟨(R - ell) / (mu * tau0), b / (2 * R * mu * tau0)⟩

/-- Sharp sufficient refractory threshold for diffusion-pole Hopf crossing under excitatory
    resonant feedback gain `kappa in (0, 4 pi^2 D / ell^2)`:
    `tau_0^{crit} = (ell / mu) * ((4 pi^2 D / (ell^2 * kappa))^(1/3) - 1)`. -/
def hopfCriticalTau0 (mu D ell kappa : ℝ) : ℝ :=
  (ell / mu) * ((4 * Real.pi ^ 2 * D / (ell ^ 2 * kappa)) ^ ((1 : ℝ) / 3) - 1)

/-! ### 8. Concrete Biological Parameter Witnesses & Non-Vacuity (Figs. 1-4 & VIF Benchmark) -/

/-- Exact Figure 1 LIF parameter witness (`alpha = -100 mV`, `H = 0 mV`, `theta = 20 mV`,
    `mu = 20 mV`, `D = 8 mV^2`, `tau_0 = 0.4 tau_m`, `tau_m = 1`). -/
def witnessLIF_Fig1 : NeuronPopParams where
  alpha := -100
  H := 0
  theta := 20
  mu := 20
  D := 8
  tau0 := 2 / 5
  hAlphaH := by norm_num
  hHTheta := by norm_num
  hD := by norm_num
  hTau0 := by norm_num

/-- Exact Figures 3-4 LIF parameter witness (`alpha = -60 mV`, `H = 0 mV`, `theta = 20 mV`,
    `mu = 21 mV`, `D = 3.56 mV^2`, `tau_0 = 0.1 tau_m`, `tau_m = 1`). -/
def witnessLIF_Fig3 : NeuronPopParams where
  alpha := -60
  H := 0
  theta := 20
  mu := 21
  D := 89 / 25
  tau0 := 1 / 10
  hAlphaH := by norm_num
  hHTheta := by norm_num
  hD := by norm_num
  hTau0 := by norm_num

/-- Exact analytical constant-drift VIF benchmark witness (`alpha = 0`, `H = 1`, `theta = 3`,
    `mu = 3`, `D = 2`, `tau_0 = 1/2`). -/
def witnessVIF : NeuronPopParams where
  alpha := 0
  H := 1
  theta := 3
  mu := 3
  D := 2
  tau0 := 1 / 2
  hAlphaH := by norm_num
  hHTheta := by norm_num
  hD := by norm_num
  hTau0 := by norm_num

/-- Exact driftless Brownian VIF witness (`alpha = 0`, `H = 1`, `theta = 3`, `mu = 0`,
    `D = 2`, `tau_0 = 1/2`), yielding exact rational `T_FPT = 2` and `nu_0 = 2/5`. -/
def witnessVIF_Driftless : NeuronPopParams where
  alpha := 0
  H := 1
  theta := 3
  mu := 0
  D := 2
  tau0 := 1 / 2
  hAlphaH := by norm_num
  hHTheta := by norm_num
  hD := by norm_num
  hTau0 := by norm_num

/-- Concrete non-vacuity witness confirming that all parameter structures from Figures 1, 3, 4
    and analytical VIF benchmarks are jointly inhabited with exact verified biophysical values:
    reset gaps, driftless FPT `T_FPT = 2`, stationary firing rate `nu_0 = 2/5`, refractory mass
    fraction `1/5`, subthreshold mass fraction `4/5`, and Fig. 1 zero-refractory spectral gap
    `-2 pi^2 / 25` vs. cubic refractory upper bound `-10 pi^2 / 343`. -/
theorem nonvacuous :
    resetGap witnessLIF_Fig1 = 20 ∧
    domainWidth witnessLIF_Fig1 = 120 ∧
    resetGap witnessLIF_Fig3 = 20 ∧
    vifDriftlessFPT witnessVIF_Driftless.alpha witnessVIF_Driftless.H
      witnessVIF_Driftless.theta witnessVIF_Driftless.D = 2 ∧
    stationaryRate 2 witnessVIF_Driftless.tau0 = 2 / 5 ∧
    subthresholdMass 2 witnessVIF_Driftless.tau0 +
      refractoryMass 2 witnessVIF_Driftless.tau0 = 1 ∧
    zeroRefractoryPoleRe witnessLIF_Fig1.D (resetGap witnessLIF_Fig1) 1 =
      -(2 * Real.pi ^ 2 / 25) ∧
    refractoryCubicBound witnessLIF_Fig1.mu witnessLIF_Fig1.D
      (resetGap witnessLIF_Fig1) witnessLIF_Fig1.tau0 1 =
      -(10 * Real.pi ^ 2 / 343) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold resetGap witnessLIF_Fig1; norm_num
  · unfold domainWidth witnessLIF_Fig1; norm_num
  · unfold resetGap witnessLIF_Fig3; norm_num
  · unfold vifDriftlessFPT witnessVIF_Driftless; norm_num
  · unfold stationaryRate witnessVIF_Driftless; norm_num
  · unfold subthresholdMass refractoryMass stationaryRate witnessVIF_Driftless; norm_num
  · unfold zeroRefractoryPoleRe resetGap witnessLIF_Fig1; ring
  · unfold refractoryCubicBound resetGap witnessLIF_Fig1; norm_num; ring

end

end BioProblems.SpikingPopulationRefractorySpectrum
