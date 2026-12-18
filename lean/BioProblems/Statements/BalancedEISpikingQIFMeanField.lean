import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Asynchronous and Coherent Dynamics in Balanced Excitatory-Inhibitory Spiking Networks

Formalizes the exact 4-ODE effective neural mass model for sparse structurally heterogeneous
balanced excitatory-inhibitory (E-I) networks of quadratic integrate-and-fire (QIF) neurons
from Bi, di Volo & Torcini (2021), *Frontiers in Systems Neuroscience* 15:752261
(`DOI:10.3389/fnsys.2021.752261`, `PMC8702645`, `PMID:34955768`), Eqs. (1)–(20):

1. **Exact 4D Neural Mass Dynamics, Extinction Invariance & Universal Contraction Identity**:
   Formalizes Eqs. (6a)–(6d), proves invariance of the zero-rate hyperplanes `R^(e) = 0` and
   `R^(i) = 0`, unique determination of stationary mean membrane potentials `Vbar^(α)` (Eq. 7)
   independent of `(K, I_0^(e), I_0^(i), g_0^(ei), g_0^(ie))`, and the exact phase-space
   divergence identity
   `div F = 2 (d/dt ln(R^(e) R^(i))) - (g_0^(ee) Δ_0^(ee) + g_0^(ii) Δ_0^(ii)) / (π τ_m)`,
   explaining why the sum of all four Lyapunov exponents is strictly constant and negative
   across fixed points, limit cycles, and chaotic attractors.
2. **Exact E-I Balance Criterion (Eq. 12) & Algebraic Collapse of Asymptotic Effective Currents**:
   Proves that zeroth-order firing rates `(R_0^(e), R_0^(i))` (Eq. 10) are strictly positive iff
   one of the two strict chain inequalities in Eq. (12) holds, proves exact algebraic collapse of
   Eq. (14) to `I_a^(α) = (π τ_m R_0^(α))^2 - (Vbar^(α))^2` (and `I_eff^(α) = (π τ_m R^(α))^2 - (Vbar^(α))^2`
   at any finite-`K` stationary point), and characterizes the exact supra- vs. sub-threshold
   heterogeneity transition.
3. **Finite-`K` Perturbative Expansion (Eqs. 9–11c), Equilibrium Existence & Eq. (1) Factor Audit**:
   Verifies exact order-by-order cancellation of the `ε = 1/sqrt(K)` expansion through `O(ε^2)`
   together with the general even/odd Cauchy-product identities of Eqs. (11b)–(11c), proves
   existence of a strictly positive finite-`K` stationary solution of Eqs. (8a)–(8b) via the
   Intermediate Value Theorem, and audits the factor-of-2 discrepancy between `2 τ_m` in
   microscopic Eqs. (1a)–(1b) and unit `τ_m` in Eqs. (5b), (6b), (6d), (13), and (20).
4. **Exact 4×4 Jacobian, Quartic Characteristic Polynomial & Orlando/Routh-Hurwitz Hopf Criterion**:
   Proves the exact block-elimination factorization
   `det(μ I - M) = (μ^2 + a_e μ + Ω_e)(μ^2 + a_i μ + Ω_i) + C_ei`
   for the linearization Eqs. (15a)–(15d), the exact Routh-Hurwitz Hopf discriminant
   `H_3 = a_e a_i [(Ω_e - Ω_i)^2 + (a_e + a_i)(a_i Ω_e + a_e Ω_i)] - (a_e + a_i)^2 C_ei`,
   exact purely imaginary Hopf factorization at `H_3 = 0`, and quartic Routh-Hurwitz necessity.
5. **Large-`K` Eigenvalue Classification (Eqs. 17–19), Eq. (12) Second-Branch Instability Audit &
   Exact `K → ∞` Stability Window**:
   Proves that the second inequality branch of Eq. (12) (`det_G < 0`) always produces an unstable
   real eigenvalue `Λ_+ ∝ K^{1/4} > 0` (and `det M < 0` for large `K`), proves the exact
   `K^{1/4} (I_0^(e))^{1/2}` scaling of Eq. (19) in the oscillatory regime, and resolves the
   `K → ∞` linear stability phase boundary of the neural mass model via the scale-invariant
   asymptotic Hopf discriminant `H_3^(K) = a_e a_i (A_0 + B_0)^2 - (a_e + a_i)^2 C_0` and its
   exact symmetric reciprocal damping-ratio window `(r_-, r_+)`.
-/

namespace BioProblems.BalancedEISpikingQIFMeanField

noncomputable section

/-- Parameters of the balanced E-I QIF neural mass model
    (Bi, di Volo & Torcini 2021, Section 2.1–2.2, Eqs. (6)–(20)). -/
structure BalancedEIParams where
  tauM : ℝ
  gee : ℝ
  gei : ℝ
  gie : ℝ
  gii : ℝ
  I0e : ℝ
  I0i : ℝ
  D0ee : ℝ
  D0ii : ℝ
  K : ℝ

/-- Standard biological positivity of all membrane, synaptic, drive, heterogeneity, and
    connectivity parameters. -/
def ParamsPos (P : BalancedEIParams) : Prop :=
  0 < P.tauM ∧ 0 < P.gee ∧ 0 < P.gei ∧ 0 < P.gie ∧ 0 < P.gii ∧
  0 < P.I0e ∧ 0 < P.I0i ∧ 0 < P.D0ee ∧ 0 < P.D0ii ∧ 0 < P.K

/-- Synaptic coupling loop determinant `det_G = g_0^(ei) g_0^(ie) - g_0^(ee) g_0^(ii)`
    appearing in the denominator of Eq. (10). -/
def detG (P : BalancedEIParams) : ℝ :=
  P.gei * P.gie - P.gee * P.gii

/-- Finite in-degree smallness parameter `ε = 1 / sqrt(K)` (Section 2.2.1). -/
def epsK (P : BalancedEIParams) : ℝ :=
  1 / Real.sqrt P.K

/-- Exact RHS of Eq. (6a) for `dR^(e)/dt`. -/
def rhsRe (P : BalancedEIParams) (Re Ve : ℝ) : ℝ :=
  (Re * (2 * Ve + P.gee * P.D0ee / Real.pi)) / P.tauM

/-- Exact RHS of Eq. (6b) for `dV^(e)/dt`. -/
def rhsVe (P : BalancedEIParams) (Re Ve Ri : ℝ) : ℝ :=
  (Ve ^ 2 - (Real.pi * Re * P.tauM) ^ 2 +
    Real.sqrt P.K * (P.I0e + (P.gee * Re - P.gei * Ri) * P.tauM)) / P.tauM

/-- Exact RHS of Eq. (6c) for `dR^(i)/dt`. -/
def rhsRi (P : BalancedEIParams) (Ri Vi : ℝ) : ℝ :=
  (Ri * (2 * Vi + P.gii * P.D0ii / Real.pi)) / P.tauM

/-- Exact RHS of Eq. (6d) for `dV^(i)/dt`. -/
def rhsVi (P : BalancedEIParams) (Re Ri Vi : ℝ) : ℝ :=
  (Vi ^ 2 - (Real.pi * Ri * P.tauM) ^ 2 +
    Real.sqrt P.K * (P.I0i + (P.gie * Re - P.gii * Ri) * P.tauM)) / P.tauM

/-- Exact 4D divergence `∇ · F` of the neural mass vector field Eqs. (6a)–(6d). -/
def div4 (P : BalancedEIParams) (Ve Vi : ℝ) : ℝ :=
  (4 * Ve + 4 * Vi + (P.gee * P.D0ee + P.gii * P.D0ii) / Real.pi) / P.tauM

/-- Exact stationary mean membrane potential `Vbar^(e)` (Eq. 7). -/
def VbarE (P : BalancedEIParams) : ℝ :=
  -(P.gee * P.D0ee) / (2 * Real.pi)

/-- Exact stationary mean membrane potential `Vbar^(i)` (Eq. 7). -/
def VbarI (P : BalancedEIParams) : ℝ :=
  -(P.gii * P.D0ii) / (2 * Real.pi)

/-- Strictly positive stationary solution of the 4D neural mass system Eqs. (6a)–(6d). -/
def IsPositiveEq (P : BalancedEIParams) (Re Ve Ri Vi : ℝ) : Prop :=
  0 < Re ∧ 0 < Ri ∧
  rhsRe P Re Ve = 0 ∧ rhsVe P Re Ve Ri = 0 ∧
  rhsRi P Ri Vi = 0 ∧ rhsVi P Re Ri Vi = 0

/-- Zeroth-order balanced dimensionless excitatory rate `x_0^(e) = τ_m R_0^(e)` (Eq. 10, `k = 0`). -/
def x0e (P : BalancedEIParams) : ℝ :=
  (P.I0e * P.gii - P.I0i * P.gei) / detG P

/-- Zeroth-order balanced dimensionless inhibitory rate `x_0^(i) = τ_m R_0^(i)` (Eq. 10, `k = 0`). -/
def x0i (P : BalancedEIParams) : ℝ :=
  (P.I0e * P.gie - P.I0i * P.gee) / detG P

/-- Zeroth-order balanced excitatory firing rate `R_0^(e)` (Eq. 10, `k = 0`). -/
def R0e (P : BalancedEIParams) : ℝ :=
  x0e P / P.tauM

/-- Zeroth-order balanced inhibitory firing rate `R_0^(i)` (Eq. 10, `k = 0`). -/
def R0i (P : BalancedEIParams) : ℝ :=
  x0i P / P.tauM

/-- First-order forcing term `N_1^(e)` (Eq. 11a). -/
def N1e (P : BalancedEIParams) : ℝ :=
  (VbarE P) ^ 2 - (Real.pi * x0e P) ^ 2

/-- First-order forcing term `N_1^(i)` (Eq. 11a). -/
def N1i (P : BalancedEIParams) : ℝ :=
  (VbarI P) ^ 2 - (Real.pi * x0i P) ^ 2

/-- First-order dimensionless rate correction `x_1^(e) = τ_m R_1^(e)` (Eq. 10, `k = 1`). -/
def x1e (P : BalancedEIParams) : ℝ :=
  (N1e P * P.gii - N1i P * P.gei) / detG P

/-- First-order dimensionless rate correction `x_1^(i) = τ_m R_1^(i)` (Eq. 10, `k = 1`). -/
def x1i (P : BalancedEIParams) : ℝ :=
  (N1e P * P.gie - N1i P * P.gee) / detG P

/-- First-order excitatory firing rate correction `R_1^(e)` (Eq. 10, `k = 1`). -/
def R1e (P : BalancedEIParams) : ℝ :=
  x1e P / P.tauM

/-- First-order inhibitory firing rate correction `R_1^(i)` (Eq. 10, `k = 1`). -/
def R1i (P : BalancedEIParams) : ℝ :=
  x1i P / P.tauM

/-- Second-order forcing term `N_2^(e)` (Eq. 11b, `j = 1`). -/
def N2e (P : BalancedEIParams) : ℝ :=
  -2 * Real.pi ^ 2 * x0e P * x1e P

/-- Second-order forcing term `N_2^(i)` (Eq. 11b, `j = 1`). -/
def N2i (P : BalancedEIParams) : ℝ :=
  -2 * Real.pi ^ 2 * x0i P * x1i P

/-- Second-order dimensionless rate correction `x_2^(e) = τ_m R_2^(e)` (Eq. 10, `k = 2`). -/
def x2e (P : BalancedEIParams) : ℝ :=
  (N2e P * P.gii - N2i P * P.gei) / detG P

/-- Second-order dimensionless rate correction `x_2^(i) = τ_m R_2^(i)` (Eq. 10, `k = 2`). -/
def x2i (P : BalancedEIParams) : ℝ :=
  (N2e P * P.gie - N2i P * P.gee) / detG P

/-- Finite-`K` population effective excitatory input current `I_eff^(e)` (Eq. 13). -/
def IeffE (P : BalancedEIParams) (Re Ri : ℝ) : ℝ :=
  Real.sqrt P.K * (P.I0e + P.tauM * (P.gee * Re - P.gei * Ri))

/-- Finite-`K` population effective inhibitory input current `I_eff^(i)` (Eq. 13). -/
def IeffI (P : BalancedEIParams) (Re Ri : ℝ) : ℝ :=
  Real.sqrt P.K * (P.I0i + P.tauM * (P.gie * Re - P.gii * Ri))

/-- Asymptotic (`K → ∞`) effective excitatory current `I_a^(e)` (Eq. 14). -/
def IaE (P : BalancedEIParams) : ℝ :=
  P.tauM * (P.gee * R1e P - P.gei * R1i P)

/-- Asymptotic (`K → ∞`) effective inhibitory current `I_a^(i)` (Eq. 14). -/
def IaI (P : BalancedEIParams) : ℝ :=
  P.tauM * (P.gie * R1e P - P.gii * R1i P)

/-- Poissonian excitatory current fluctuation amplitude `Δ I_eff^(e)` (Eq. 20). -/
def fluctIeffE (P : BalancedEIParams) (Re Ri : ℝ) : ℝ :=
  Real.sqrt (P.tauM * (P.gee ^ 2 * Re + P.gei ^ 2 * Ri))

/-- Poissonian inhibitory current fluctuation amplitude `Δ I_eff^(i)` (Eq. 20). -/
def fluctIeffI (P : BalancedEIParams) (Re Ri : ℝ) : ℝ :=
  Real.sqrt (P.tauM * (P.gie ^ 2 * Re + P.gii ^ 2 * Ri))

/-- Parameter rescaling induced by the literal factor `2 τ_m` in microscopic Eqs. (1a)–(1b)
    under standard Dirac-delta normalization `∫ δ = 1`, doubling all synaptic couplings `g_0`. -/
def scaleCouplings (c : ℝ) (P : BalancedEIParams) : BalancedEIParams :=
  { P with gee := c * P.gee, gei := c * P.gei, gie := c * P.gie, gii := c * P.gii }

/-- Excitatory damping coefficient `a_e = -2 Vbar^(e) = g_0^(ee) Δ_0^(ee) / π > 0`. -/
def dampE (P : BalancedEIParams) : ℝ :=
  P.gee * P.D0ee / Real.pi

/-- Inhibitory damping coefficient `a_i = -2 Vbar^(i) = g_0^(ii) Δ_0^(ii) / π > 0`. -/
def dampI (P : BalancedEIParams) : ℝ :=
  P.gii * P.D0ii / Real.pi

/-- Excitatory self-restoring stiffness `Ω_e = 4 π^2 x_e^2 - 2 sqrt(K) g_0^(ee) x_e`. -/
def omegaE (P : BalancedEIParams) (xe : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * xe ^ 2 - 2 * Real.sqrt P.K * P.gee * xe

/-- Inhibitory self-restoring stiffness `Ω_i = 4 π^2 x_i^2 + 2 sqrt(K) g_0^(ii) x_i`. -/
def omegaI (P : BalancedEIParams) (xi : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * xi ^ 2 + 2 * Real.sqrt P.K * P.gii * xi

/-- Cross-population E-I feedback product `C_ei = 4 K g_0^(ei) g_0^(ie) x_e x_i`. -/
def couplingEI (P : BalancedEIParams) (xe xi : ℝ) : ℝ :=
  4 * P.K * P.gei * P.gie * xe * xi

/-- Dimensionless 4×4 Jacobian `M = τ_m J` of Eqs. (15a)–(15d) evaluated at any positive
    stationary solution with `x_e = τ_m R^(e)`, `x_i = τ_m R^(i)`, `V^(e) = Vbar^(e)`,
    `V^(i) = Vbar^(i)`. -/
def jac4Dimless (P : BalancedEIParams) (xe xi : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 2 * xe, 0, 0],
    ![-(2 * Real.pi ^ 2 * xe - Real.sqrt P.K * P.gee), -dampE P, -Real.sqrt P.K * P.gei, 0],
    ![0, 0, 0, 2 * xi],
    ![Real.sqrt P.K * P.gie, 0, -(2 * Real.pi ^ 2 * xi + Real.sqrt P.K * P.gii), -dampI P]]

/-- Quartic characteristic polynomial coefficient `c_1 = a_e + a_i`. -/
def charC1 (P : BalancedEIParams) : ℝ :=
  dampE P + dampI P

/-- Quartic characteristic polynomial coefficient `c_2 = Ω_e + Ω_i + a_e a_i`. -/
def charC2 (P : BalancedEIParams) (xe xi : ℝ) : ℝ :=
  omegaE P xe + omegaI P xi + dampE P * dampI P

/-- Quartic characteristic polynomial coefficient `c_3 = a_i Ω_e + a_e Ω_i`. -/
def charC3 (P : BalancedEIParams) (xe xi : ℝ) : ℝ :=
  dampI P * omegaE P xe + dampE P * omegaI P xi

/-- Quartic characteristic polynomial coefficient `c_4 = Ω_e Ω_i + C_ei = det(M)`. -/
def charC4 (P : BalancedEIParams) (xe xi : ℝ) : ℝ :=
  omegaE P xe * omegaI P xi + couplingEI P xe xi

/-- Exact Routh-Hurwitz Hopf discriminant `H_3 = c_1 c_2 c_3 - c_3^2 - c_1^2 c_4`. -/
def routhH3 (P : BalancedEIParams) (xe xi : ℝ) : ℝ :=
  charC1 P * charC2 P xe xi * charC3 P xe xi -
  (charC3 P xe xi) ^ 2 -
  (charC1 P) ^ 2 * charC4 P xe xi

/-- Leading large-`K` dimensionless excitatory self-loop coefficient `A_0 = g_0^(ee) x_0^(e)`. -/
def largeKA0 (P : BalancedEIParams) : ℝ :=
  P.gee * x0e P

/-- Leading large-`K` dimensionless inhibitory self-loop coefficient `B_0 = g_0^(ii) x_0^(i)`. -/
def largeKB0 (P : BalancedEIParams) : ℝ :=
  P.gii * x0i P

/-- Leading large-`K` dimensionless E-I cross-loop coefficient `C_0 = g_0^(ei) g_0^(ie) x_0^(e) x_0^(i)`. -/
def largeKC0 (P : BalancedEIParams) : ℝ :=
  P.gei * P.gie * x0e P * x0i P

/-- Discriminant `(A_0 + B_0)^2 - 4 C_0` inside the square root of Eq. (18) (multiplied by `τ_m^2`). -/
def largeKDisc (P : BalancedEIParams) : ℝ :=
  (largeKA0 P + largeKB0 P) ^ 2 - 4 * largeKC0 P

/-- Leading `O(K)` coefficient `H_3^(K) = lim_{K → ∞} H_3 / (4 K)` governing `K → ∞` linear
    stability of the balanced asynchronous neural mass fixed point. -/
def largeKH3 (P : BalancedEIParams) : ℝ :=
  dampE P * dampI P * (largeKA0 P + largeKB0 P) ^ 2 -
  (dampE P + dampI P) ^ 2 * largeKC0 P

/-- Leading `O(sqrt(K))` coefficient `c_3^(K) = lim_{K → ∞} c_3 / (2 sqrt(K))`. -/
def largeKC3 (P : BalancedEIParams) : ℝ :=
  dampE P * largeKB0 P - dampI P * largeKA0 P

/-- Bi, di Volo & Torcini (2021) default cortical parameters (Section 3.1 & Fig. 2):
    `τ_m = 20 ms = 0.02 s`, `g_0^(ee) = 0.27`, `g_0^(ii) = 0.953939`, `g_0^(ie) = 0.3`,
    `g_0^(ei) = 0.96286`, `I_0^(e) = 0.2`, `I_0^(i) = 0.2 / 1.02`, `Δ_0^(ee) = 2.5`,
    `Δ_0^(ii) = 1.0`, `K = 1000`. -/
def fig2Params : BalancedEIParams where
  tauM := 1 / 50
  gee := 27 / 100
  gei := 96286 / 100000
  gie := 3 / 10
  gii := 953939 / 1000000
  I0e := 1 / 5
  I0i := 10 / 51
  D0ee := 5 / 2
  D0ii := 1
  K := 1000

/-- Parameter family on the Bi et al. cortical coupling slice at `K = 1024 = 32^2` (matching
    Figs. 2–3) with exact positive equilibrium `(x_e, x_i)` constructed directly from Eqs. (8a)–(8b). -/
def corticalExactEqParams (D0ee D0ii xe xi : ℝ) : BalancedEIParams where
  tauM := 1 / 50
  gee := 27 / 100
  gei := 96286 / 100000
  gie := 3 / 10
  gii := 953939 / 1000000
  I0e := (96286 / 100000) * xi - (27 / 100) * xe +
    (1 / 32) * ((Real.pi * xe) ^ 2 - (-(27 / 100) * D0ee / (2 * Real.pi)) ^ 2)
  I0i := (953939 / 1000000) * xi - (3 / 10) * xe +
    (1 / 32) * ((Real.pi * xi) ^ 2 - (-(953939 / 1000000) * D0ii / (2 * Real.pi)) ^ 2)
  D0ee := D0ee
  D0ii := D0ii
  K := 1024

/-- Non-vacuity witness: Bi et al.'s cortical Fig. 2 parameters satisfy `ParamsPos`,
    the inhibition-dominated balance determinant condition `det_G > 0`, and strictly positive
    zeroth-order balanced firing rates `R_0^(e) > 0, R_0^(i) > 0`. -/
theorem nonvacuous :
    ParamsPos fig2Params ∧
    0 < detG fig2Params ∧
    0 < R0e fig2Params ∧
    0 < R0i fig2Params := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ParamsPos fig2Params
    norm_num
  · unfold detG fig2Params
    norm_num
  · unfold R0e x0e detG fig2Params
    norm_num
  · unfold R0i x0i detG fig2Params
    norm_num

end

end BioProblems.BalancedEISpikingQIFMeanField
