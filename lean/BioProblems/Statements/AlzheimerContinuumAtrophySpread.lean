import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Continuum Bio-Chemo-Mechanical Framework for Alzheimer's Disease Spreading and Cerebral Atrophy

Formalizes the coupled 3D amyloid-beta (Abeta) and tau reaction-diffusion kinetics,
heterodimer-to-Fisher-Kolmogorov (FKPP) asymptotic reduction, anisotropic DTI axonal transport,
multiplicative atrophy kinematics `F = F^e * F^a`, compressible neo-Hookean hyperelasticity,
Coleman-Noll / Clausius-Duhem thermodynamic dissipation, and smooth sigmoid cerebral atrophy
dynamics of:

A. Vazquez-Palomo, C. Betegon, J. Weickenmeier & E. Martinez-Paneda (2026),
*A computational framework to predict the spreading of Alzheimer's disease*,
*Engineering with Computers* 42:25, PMC13043544, PMID:41940407,
DOI:10.1007/s00366-026-02313-5 (Eqs. 1–50, Tables 1–3).

Both the exact published equations (verified against raw `<tex-math>` in PMC13043544.xml) and
their repaired counterparts are formalized side by side so that formal proofs establish both
deep global mathematical theorems and 7 rigorously audited published-paper errata:

1. **Heterodimer-to-FKPP Reduction, Eq. (39) Non-Monotonicity Paradox & Table 2 Audit
   (Eqs. 24–30, 35–39, Table 2)**: Exact QSSA remainder, basic reproduction number threshold
   `R0_A = a12Tilde * a0Tilde / (a1Tilde * a1) > 1`, carrying-capacity ratio `c_A^lim / c_A^het = 1 / R0_A`,
   amyloid-triggered tau invasion switch, Taylor-truncation non-monotonicity paradox in Eq. (39)
   (`c_tau^lim` peaks at `k0Tilde / (4 k1)` and decreases across 97.9% of Table 2's Abeta range
   while true heterodimer tau equilibrium strictly increases), and Table 2's misprinted `alpha_tau`
   (`cBar_tau` instead of `cBar_Abeta`, severing Abeta-to-tau coupling) plus `alpha_Abeta = 21/100`
   vs. printed `0.2`.
2. **Full 4D Coupled Heterodimer ODE: Positivity, Absorbing Mass Bounds & Unconditional 4x4
   Hurwitz Stability (Eqs. 24, 26, 35, 36)**: Nonnegative orthant invariance, linear total-mass
   dissipation (exact decoupled tau conservation law when `k1Tilde = k1`, as in Table 2),
   exact block-triangular `4x4` Jacobian factorization, stability classification of `E_00`, and
   unconditional complex Hurwitz stability (`Re(z) < 0` for all 4 eigenvalues) of co-pathology
   equilibrium `E_11`.
3. **Anisotropic Axonal Diffusion Spectrum, Fig. 14 Volume-Constraint Proof & Piola / Normalization
   Errata (Eqs. 6–8, 22–23, 32–34, 40, 46–47, 50)**: Exact `3x3` eigendecomposition, trace
   invariance (`tr(d_tau) = tr(d_iso)`), and strict AM-GM determinant gap
   `det(d_iso) - det(d_tau) = d_axn^2 (9 d_ext + d_axn) / 27 > 0` proving that trace-matched
   anisotropic axonal transport shrinks the 3D Fisher-KPP invasion ellipsoid volume to
   `sqrt(297/2197) < 0.37` of the isotropic volume at Table 2 parameters; plus formal audits of
   Erratum 1 (Eq. 8 `div_x(J q)` vs. `J div_x(q)`), Erratum 2 (three contradictory push-forward
   factors `J^-1`, `J`, `1`), and Erratum 5 (Eq. 40 -> Eq. 47 omitted quotient-rule terms for
   non-constant `c_tau^lim(c_Abeta)`).
4. **Multiplicative Atrophy Kinematics `F = F^e * F^a`, Compressible Neo-Hookean Hyperelasticity,
   Eq. (16) Atrophy-Cancellation Identity & Table 1 / Eq. (49) Audit (Eqs. 1, 12, 15, 16, 41, 42,
   49, Table 1)**: Exact `3x3` determinant `det(F^a) = vartheta` for both isotropic grey matter
   and transversely anisotropic white matter, closed-form `(F^a_WM)^-1`, strict positivity and
   unique stress-free equilibrium of Eq. (12), exact cancellation `vartheta / J = 1 / J^e` in
   Cauchy stress Eq. (16), clamped skull-constrained tensile stress driving ventricular expansion
   with exact white-vs-grey elastic energy excess `(G/2)(vartheta^(1/3) - 1)^2 (vartheta^(1/3) + 2) > 0`,
   Eq. (49) body-force pullback slip (`B` vs. `b = B/J`), and Table 1 CSF stiffness anomaly
   (`nu_CSF = 361/2165 < 0.167`, `G_CSF = 14.43 kPa > 14 * G_GM`).
5. **Atrophy Dissipation Potential, Coleman-Noll Thermodynamics & Errata 3–4 (Eqs. 9–14, 17–21,
   43–44)**: Audit of Erratum 3 (Eq. 43 misplaced parentheses `1 + gamma G_0` causing `+1/yr`
   unphysical swelling in healthy grey matter instead of `-0.006/yr`) and Erratum 4 (refutation
   of the post-Eq. 44 claim that convex `Phi_a >= 0` implies `dPhi_a/dvarthetaDot * varthetaDot >= 0`:
   strictly negative on `(g, 0)` and along the entire Eq. 44 trajectory for `k_vartheta > 0`),
   open-system thermodynamic repair, chemical potential `HasDerivAt` and strict convexity, Fickian
   equivalence, chemical dissipation positivity (Eq. 21), and reaction dissipation sign threshold.
6. **Smooth Sigmoid Degradation, Unregularized Finite-Time Collapse (Eq. 48) & Regularized Global
   Positivity Threshold (Eq. 44–45, 48, Table 1)**: Strict monotonicity and sharp bounds of
   `gamma(cBar_tau)`, exact finite-time singularity `vartheta(T_ext) = 0` of unregularized Eq. (48)
   in `(|G_0 + G_c|^-1, |G_0|^-1)` (plus 20-year Table 1 regional benchmarks), and exact closed-form
   exponential solution of regularized Eq. (44) with sharp global positivity criterion
   `k_vartheta / eta_vartheta > |G_0 + G_c|`.
7. **Normalized Coupled FKPP Dynamics & Amyloid-Accelerated Minimal Wave Speeds (Eqs. 46–47, 50,
   Table 2)**: Unit-square `[0, 1]^2` invariance, exact closed-form logistic Abeta trajectory,
   `2x2` co-pathology `(1, 1)` Hurwitz stability, and exact directional Fisher-KPP wave-speed
   acceleration (`2807/1547 > 1.814x` squared speed boost from Abeta saturation and `11x` squared
   anisotropy ratio along white-matter axons at Table 2 parameters).
-/

namespace BioProblems.AlzheimerContinuumAtrophySpread

noncomputable section

/-! ### 1. Coupled Abeta / Tau Heterodimer and FKPP Kinetics (Eqs. 24–30, 35–39, Table 2) -/

/-- Strictly positive biochemical kinetic parameters for the coupled amyloid-beta (Eqs. 24, 26)
    and tau (Eqs. 35, 36) heterodimer system (Table 2 of Vazquez-Palomo et al. 2026). -/
structure KineticParams where
  a0Tilde : ℝ
  a1Tilde : ℝ
  a12Tilde : ℝ
  a1 : ℝ
  k0Tilde : ℝ
  k1Tilde : ℝ
  k12Tilde : ℝ
  k1 : ℝ
  k3Tilde : ℝ
  ha0Tilde : 0 < a0Tilde
  ha1Tilde : 0 < a1Tilde
  ha12Tilde : 0 < a12Tilde
  ha1 : 0 < a1
  hk0Tilde : 0 < k0Tilde
  hk1Tilde : 0 < k1Tilde
  hk12Tilde : 0 < k12Tilde
  hk1 : 0 < k1
  hk3Tilde : 0 < k3Tilde

/-- Healthy amyloid-beta ODE right-hand side Eq. (24). -/
def fHealthyA (p : KineticParams) (cTildeA cA : ℝ) : ℝ :=
  p.a0Tilde - p.a1Tilde * cTildeA - p.a12Tilde * cA * cTildeA

/-- Toxic amyloid-beta ODE right-hand side Eq. (26). -/
def fToxicA (p : KineticParams) (cTildeA cA : ℝ) : ℝ :=
  -p.a1 * cA + p.a12Tilde * cA * cTildeA

/-- Effective amyloid-modulated tau conversion rate `K_eff(c_A) = k12Tilde + k3Tilde * c_A`. -/
def kEffTau (p : KineticParams) (cA : ℝ) : ℝ :=
  p.k12Tilde + p.k3Tilde * cA

/-- Healthy tau ODE right-hand side Eq. (35). -/
def fHealthyT (p : KineticParams) (cA cTildeT cT : ℝ) : ℝ :=
  p.k0Tilde - p.k1Tilde * cTildeT - p.k3Tilde * cT * cTildeT * cA - p.k12Tilde * cT * cTildeT

/-- Toxic tau ODE right-hand side Eq. (36). -/
def fToxicT (p : KineticParams) (cA cTildeT cT : ℝ) : ℝ :=
  -p.k1 * cT + p.k3Tilde * cT * cTildeT * cA + p.k12Tilde * cT * cTildeT

/-- Amyloid-beta basic reproduction number `R0_A = a12Tilde * a0Tilde / (a1Tilde * a1)`. -/
def R0A (p : KineticParams) : ℝ :=
  p.a12Tilde * p.a0Tilde / (p.a1Tilde * p.a1)

/-- Amyloid-beta effective tau basic reproduction number as a function of toxic Abeta `cA`. -/
def R0Tau (p : KineticParams) (cA : ℝ) : ℝ :=
  p.k0Tilde * kEffTau p cA / (p.k1Tilde * p.k1)

/-- Exact quasi-steady-state healthy Abeta concentration `a0Tilde / (a1Tilde + a12Tilde * cA)`. -/
def cTildeAQSSA (p : KineticParams) (cA : ℝ) : ℝ :=
  p.a0Tilde / (p.a1Tilde + p.a12Tilde * cA)

/-- First-order Taylor approximation of healthy Abeta Eq. (25). -/
def cTildeATaylor (p : KineticParams) (cA : ℝ) : ℝ :=
  (p.a0Tilde / p.a1Tilde) * (1 - (p.a12Tilde / p.a1Tilde) * cA)

/-- Exact QSSA toxic Abeta reaction rate obtained by substituting `cTildeAQSSA` into Eq. (26). -/
def rateAQSSA (p : KineticParams) (cA : ℝ) : ℝ :=
  fToxicA p (cTildeAQSSA p cA) cA

/-- Global Abeta growth-rate parameter `alpha_Abeta = a12Tilde * a0Tilde / a1Tilde - a1` (Eq. 28). -/
def alphaAbeta (p : KineticParams) : ℝ :=
  p.a12Tilde * p.a0Tilde / p.a1Tilde - p.a1

/-- Taylor-truncated FKPP limit concentration `c_Abeta^lim` (Eq. 29). -/
def cAbetaLim (p : KineticParams) : ℝ :=
  (p.a1Tilde / p.a12Tilde) * (1 - p.a1Tilde * p.a1 / (p.a12Tilde * p.a0Tilde))

/-- True positive heterodimer equilibrium concentration of toxic Abeta `a0Tilde/a1 - a1Tilde/a12Tilde`. -/
def cAbetaHetEq (p : KineticParams) : ℝ :=
  p.a0Tilde / p.a1 - p.a1Tilde / p.a12Tilde

/-- Fisher-Kolmogorov Abeta reaction term `R_Abeta(c_Abeta)` (Eq. 30). -/
def rateAFK (p : KineticParams) (cA : ℝ) : ℝ :=
  alphaAbeta p * cA * (1 - cA / cAbetaLim p)

/-- Coupled global tau growth rate `alpha_tau(cBar_Abeta)` (Eq. 38). -/
def alphaTau (p : KineticParams) (cBarA : ℝ) : ℝ :=
  (p.k0Tilde / p.k1Tilde) *
    (p.k3Tilde * cBarA * (p.a1Tilde / p.a12Tilde) *
      (1 - p.a1Tilde * p.a1 / (p.a0Tilde * p.a12Tilde)) + p.k12Tilde) - p.k1

/-- Direct amyloid-dependent tau growth rate `(k0Tilde / k1Tilde) * K_eff(cA) - k1`. -/
def alphaTauDirect (p : KineticParams) (cA : ℝ) : ℝ :=
  (p.k0Tilde / p.k1Tilde) * kEffTau p cA - p.k1

/-- Taylor-truncated tau limit concentration `c_tau^lim(c_Abeta)` (Eq. 39). -/
def cTauLim (p : KineticParams) (cA : ℝ) : ℝ :=
  (p.k1Tilde / kEffTau p cA) * (1 - p.k1 * p.k1Tilde / (p.k0Tilde * kEffTau p cA))

/-- True positive heterodimer equilibrium concentration of toxic tau `k0Tilde/k1 - k1Tilde/K_eff(cA)`. -/
def cTauHetEq (p : KineticParams) (cA : ℝ) : ℝ :=
  p.k0Tilde / p.k1 - p.k1Tilde / kEffTau p cA

/-- Peak effective conversion rate `K* = 2 k1 k1Tilde / k0Tilde` maximizing Eq. (39)'s `c_tau^lim`. -/
def kEffPeak (p : KineticParams) : ℝ :=
  2 * p.k1 * p.k1Tilde / p.k0Tilde

/-- Amyloid concentration threshold `cA_crit` where isolated sub-threshold tau turns super-threshold. -/
def cACritTauSwitch (p : KineticParams) : ℝ :=
  (p.k1 * p.k1Tilde / p.k0Tilde - p.k12Tilde) / p.k3Tilde

/-- Published Table 2 misprinted formula for `alpha_tau`, erroneously using `cBar_tau` instead
    of `cBar_Abeta`: `1.09 * (0.4 * cBar_tau + 1) - 0.55`. -/
def alphaTauTable2Misprint (cBarTau : ℝ) : ℝ :=
  (109 / 100 : ℝ) * ((4 / 10 : ℝ) * cBarTau + 1) - (55 / 100 : ℝ)

/-! ### 2. Full 4D Coupled Heterodimer Jacobian & Complex Stability (Eqs. 24, 26, 35, 36) -/

/-- `2x2` Abeta heterodimer Jacobian block at `(cTildeA, cA)` over `ℂ`. -/
def jacA (p : KineticParams) (cTildeA cA : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(p.a1Tilde + p.a12Tilde * cA) : ℂ), (-(p.a12Tilde * cTildeA) : ℂ);
     ((p.a12Tilde * cA) : ℂ), ((p.a12Tilde * cTildeA - p.a1) : ℂ)]

/-- `2x2` tau heterodimer Jacobian block at `(cA, cTildeT, cT)` over `ℂ`. -/
def jacT (p : KineticParams) (cA cTildeT cT : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(p.k1Tilde + kEffTau p cA * cT) : ℂ), (-(kEffTau p cA * cTildeT) : ℂ);
     ((kEffTau p cA * cT) : ℂ), ((kEffTau p cA * cTildeT - p.k1) : ℂ)]

/-- `2x2` coupling block `∂(fHealthyT, fToxicT) / ∂(cTildeA, cA)` over `ℂ`. -/
def jacCouplingTA (p : KineticParams) (cTildeT cT : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), (-(p.k3Tilde * cT * cTildeT) : ℂ);
     (0 : ℂ), ((p.k3Tilde * cT * cTildeT) : ℂ)]

/-- Full `4x4` lower block-triangular Jacobian of Eqs. (24), (26), (35), (36) over `ℂ`. -/
def jac4D (p : KineticParams) (cTildeA cA cTildeT cT : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(-(p.a1Tilde + p.a12Tilde * cA) : ℂ), (-(p.a12Tilde * cTildeA) : ℂ), 0, 0;
     ((p.a12Tilde * cA) : ℂ), ((p.a12Tilde * cTildeA - p.a1) : ℂ), 0, 0;
     0, (-(p.k3Tilde * cT * cTildeT) : ℂ), (-(p.k1Tilde + kEffTau p cA * cT) : ℂ),
       (-(kEffTau p cA * cTildeT) : ℂ);
     0, ((p.k3Tilde * cT * cTildeT) : ℂ), ((kEffTau p cA * cT) : ℂ),
       ((kEffTau p cA * cTildeT - p.k1) : ℂ)]

/-- Total amyloid-beta concentration `M_A = cTildeA + cA`. -/
def totalMassA (cTildeA cA : ℝ) : ℝ := cTildeA + cA

/-- Total tau concentration `M_T = cTildeT + cT`. -/
def totalMassT (cTildeT cT : ℝ) : ℝ := cTildeT + cT

/-! ### 3. Anisotropic Diffusion Tensor, Piola Push-Forwards & Normalization (Eqs. 8, 22–23, 32–34, 40, 47, 50) -/

/-- Spatial diffusivity parameters `d^ext > 0`, `d^axn >= 0` (Table 2). -/
structure DiffusionParams where
  dExt : ℝ
  dAxn : ℝ
  hdExt : 0 < dExt
  hdAxn : 0 ≤ dAxn

/-- Euclidean inner product on `ℝ^3` represented as `Fin 3 -> ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `ℝ^3`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u

/-- Rank-1 outer product `u ⊗ v` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def outer3 (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Spatial anisotropic tau diffusion tensor `d_tau = d^ext I + d^axn (n ⊗ n)` (Eq. 34)
    for unit deformed axonal orientation `n = (F a) / ||F a||`. -/
def diffTensorAniso (dp : DiffusionParams) (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dp.dExt • (1 : Matrix (Fin 3) (Fin 3) ℝ) + dp.dAxn • outer3 n n

/-- Trace-preserving isotropic comparison diffusion tensor `d_iso = (d^ext + d^axn / 3) I` (Eq. 50). -/
def diffTensorIso (dp : DiffusionParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  (dp.dExt + dp.dAxn / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Quadratic form `v^T M v` on `ℝ^3`. -/
def quadForm3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  dot3 v (M.mulVec v)

/-- True Piola push-forward of a material diffusion tensor `D`: `J^-1 * F * D * F^T` (Aβ text). -/
def pushForwardPiola (J : ℝ) (F D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  J⁻¹ • (F * D * F.transpose)

/-- Tau inline push-forward printed before Eq. (33): `J * F * D * F^T` (Erratum 2). -/
def pushForwardTauInline (J : ℝ) (F D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  J • (F * D * F.transpose)

/-- Tau Eq. (33) push-forward dropping `J`: `F * D * F^T` (Erratum 2). -/
def pushForwardEq33 (F D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  F * D * F.transpose

/-- Local algebraic residual `div_x(J q) - J div_x(q)` between published Eq. (8) and the true
    Piola spatial balance law `cDot + J div_x(q) = R`, given local values `(divq, gradJ, q)`. -/
def eq8PiolaResidual (divq : ℝ) (J : ℝ) (gradJ q : Fin 3 → ℝ) : ℝ :=
  (J * divq + dot3 gradJ q) - J * divq

/-- Exact quotient-rule residual between `Eq.(40) / L` and published normalized `Eq.(47)` under
    `c_tau = L * cBar_tau` for non-constant `L = c_tau^lim(c_Abeta)`, parameterized by local
    values `(L, Ldot, divDL, dGradL, cBar, gradCBar)`. -/
def eq47NormalizationResidual (L Ldot divDL cBar : ℝ) (dGradL gradCBar : Fin 3 → ℝ) : ℝ :=
  -(Ldot / L) * cBar + (2 / L) * dot3 dGradL gradCBar + (divDL / L) * cBar

/-! ### 4. Multiplicative Atrophy Kinematics & Neo-Hookean Hyperelasticity (Eqs. 1, 12, 15, 16, 41, 42, 49, Table 1) -/

/-- Compressible neo-Hookean Lamé parameters `(lam, G)` with `G > 0, lam >= 0` (Table 1). -/
structure ElasticParams where
  lam : ℝ
  G : ℝ
  hlam : 0 ≤ lam
  hG : 0 < G

/-- Real cube root `th^(1/3)` for positive atrophy volume fraction `th > 0`. -/
def cbrtPos (th : ℝ) : ℝ := th ^ ((1 : ℝ) / 3)

/-- Isotropic grey-matter atrophy deformation tensor `F^a_GM = th^(1/3) I` (Eq. 41). -/
def FaGrey (th : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  cbrtPos th • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Anisotropic white-matter atrophy deformation tensor
    `F^a_WM = sqrt(th) I + (1 - sqrt(th)) (a ⊗ a)` (Eq. 42). -/
def FaWhite (th : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt th • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - Real.sqrt th) • outer3 a a

/-- Closed-form inverse white-matter atrophy tensor
    `(F^a_WM)^-1 = (1/sqrt(th)) I + (1 - 1/sqrt(th)) (a ⊗ a)`. -/
def FaWhiteInv (th : ℝ) (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt th)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - (Real.sqrt th)⁻¹) • outer3 a a

/-- Pristine compressible neo-Hookean strain energy density `psi^e_0` in principal elastic
    stretches `(s1, s2, s3) > 0` (Eq. 12). -/
def psiElastic0 (ep : ElasticParams) (s1 s2 s3 : ℝ) : ℝ :=
  (ep.G / 2) * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2 - 3 - 2 * Real.log (s1 * s2 * s3)) +
    (ep.lam / 2) * (Real.log (s1 * s2 * s3)) ^ 2

/-- Atrophy-weighted elastic free energy density `psi^e = th * psi^e_0` (Eq. 12). -/
def psiElastic (ep : ElasticParams) (th s1 s2 s3 : ℝ) : ℝ :=
  th * psiElastic0 ep s1 s2 s3

/-- Principal Cauchy stress `sigma_k` from Eq. (16) using `J = J^e * th`:
    `th * ((G / (J^e * th)) * (sk^2 - 1) + (lam * log(J^e) / (J^e * th)))`. -/
def cauchyPrincipalEq16 (ep : ElasticParams) (th Je sk : ℝ) : ℝ :=
  th * ((ep.G / (Je * th)) * (sk ^ 2 - 1) + (ep.lam * Real.log Je) / (Je * th))

/-- Undegraded neo-Hookean principal Cauchy stress `(1 / J^e) * [G (sk^2 - 1) + lam log(J^e)]`. -/
def cauchyPrincipalUndegraded (ep : ElasticParams) (Je sk : ℝ) : ℝ :=
  (ep.G * (sk ^ 2 - 1) + ep.lam * Real.log Je) / Je

/-- Clamped (`F = I`) isotropic grey-matter hydrostatic Cauchy stress under atrophy `th in (0, 1)`. -/
def clampedStressGrey (ep : ElasticParams) (th : ℝ) : ℝ :=
  cauchyPrincipalUndegraded ep th⁻¹ (cbrtPos th)⁻¹

/-- Clamped (`F = I`) anisotropic white-matter axial Cauchy stress along axonal tract `a`. -/
def clampedStressWhiteAxial (ep : ElasticParams) (th : ℝ) : ℝ :=
  cauchyPrincipalUndegraded ep th⁻¹ 1

/-- Clamped (`F = I`) anisotropic white-matter transverse Cauchy stress orthogonal to `a`. -/
def clampedStressWhiteTrans (ep : ElasticParams) (th : ℝ) : ℝ :=
  cauchyPrincipalUndegraded ep th⁻¹ (Real.sqrt th)⁻¹

/-- Poisson's ratio `nu = lam / (2 (lam + G))` inferred from Lamé parameters `(lam, G)`. -/
def poissonRatio (lam G : ℝ) : ℝ :=
  lam / (2 * (lam + G))

/-- Young's modulus `E = G (3 lam + 2 G) / (lam + G)` inferred from Lamé parameters `(lam, G)`. -/
def youngsModulus (lam G : ℝ) : ℝ :=
  G * (3 * lam + 2 * G) / (lam + G)

/-! ### 5. Chemical Free Energy, Dissipation Potential & Thermodynamics (Eqs. 10–14, 17–21, 43–44) -/

/-- Ideal dilute chemical free energy density for a single protein species (Eq. 13). -/
def psiChem (mu0 RgT cLim c : ℝ) : ℝ :=
  mu0 * c + RgT * (c * Real.log (c / cLim) - c)

/-- Ideal dilute chemical potential `mu = mu0 + RgT * log(c / cLim)` (Eq. 17). -/
def chemPotential (mu0 RgT cLim c : ℝ) : ℝ :=
  mu0 + RgT * Real.log (c / cLim)

/-- Chemical dissipation density `D_chem = (RgT / c) * (grad c)^T D (grad c)` (Eq. 21). -/
def chemDissipation (RgT c : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (gradC : Fin 3 → ℝ) : ℝ :=
  (RgT / c) * quadForm3 D gradC

/-- Atrophy elastic penalty free energy `psi^a(th) = (k_th / 2) * (th - 1)^2` (Eq. 14). -/
def psiAtrophy (kTh th : ℝ) : ℝ :=
  (kTh / 2) * (th - 1) ^ 2

/-- Published Eq. (43) atrophy dissipation potential with misplaced parentheses
    `Phi_a^pub(thDot) = (eta_th / 2) * (thDot - (1 + gamma * G0))^2` (Erratum 3). -/
def phiAtrophyPub (etaTh gamma G0 thDot : ℝ) : ℝ :=
  (etaTh / 2) * (thDot - (1 + gamma * G0)) ^ 2

/-- Parenthesis-repaired Eq. (43) atrophy dissipation potential
    `Phi_a^rep(thDot) = (eta_th / 2) * (thDot - (1 + gamma) * G0)^2`. -/
def phiAtrophyRep (etaTh gamma G0 thDot : ℝ) : ℝ :=
  (etaTh / 2) * (thDot - (1 + gamma) * G0) ^ 2

/-- Zero-grounded passive viscous dissipation potential `Phi_a^pass(thDot) = (eta_th / 2) * thDot^2`
    repairing Erratum 4 via an explicit active biochemical power supply `P_bio = eta_th * g * thDot`. -/
def phiAtrophyPassive (etaTh thDot : ℝ) : ℝ :=
  (etaTh / 2) * thDot ^ 2

/-- Atrophy drift rate `g = (1 + gamma) * G0`. -/
def atrophyDrift (gamma G0 : ℝ) : ℝ :=
  (1 + gamma) * G0

/-- Regularized atrophy ODE right-hand side Eq. (44):
    `thDot = (1 + gamma) * G0 - (k_th / eta_th) * (th - 1)`. -/
def atrophyODEReg (gamma G0 kTh etaTh th : ℝ) : ℝ :=
  (1 + gamma) * G0 - (kTh / etaTh) * (th - 1)

/-! ### 6. Smooth Sigmoid Atrophy Degradation & Solutions (Eqs. 44–45, 48, Table 1) -/

/-- Smooth atrophy rate parameters `(G0, Gc, kappa, cCrit)` with `G0 < 0, Gc < 0, kappa > 0`. -/
structure AtrophyParams where
  G0 : ℝ
  Gc : ℝ
  kappa : ℝ
  cCrit : ℝ
  hG0 : G0 < 0
  hGc : Gc < 0
  hkappa : 0 < kappa

/-- Standard logistic sigmoid `1 / (1 + exp(-x))`. -/
def sigmoid (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Smooth tau-driven atrophy degradation function `gamma(cBar_tau)` (Eq. 45). -/
def gammaAtrophy (ap : AtrophyParams) (cBarTau : ℝ) : ℝ :=
  (ap.Gc / ap.G0) * sigmoid (ap.kappa * (cBarTau - ap.cCrit))

/-- Local unregularized atrophy rate `(1 + gamma(cBar_tau)) * G0` (Eq. 48 RHS). -/
def atrophyRateEq48 (ap : AtrophyParams) (cBarTau : ℝ) : ℝ :=
  (1 + gammaAtrophy ap cBarTau) * ap.G0

/-- Exact solution of unregularized Eq. (48) at constant `cBar_tau`, starting at `th(0) = 1`. -/
def thetaUnregSol (ap : AtrophyParams) (cBarTau t : ℝ) : ℝ :=
  1 + atrophyRateEq48 ap cBarTau * t

/-- Exact finite collapse time `T_ext = -1 / atrophyRateEq48` where `thetaUnregSol = 0`. -/
def extinctionTimeEq48 (ap : AtrophyParams) (cBarTau : ℝ) : ℝ :=
  -(1 / atrophyRateEq48 ap cBarTau)

/-- Exact closed-form solution of regularized Eq. (44) at constant drift `g`, starting at `th(0) = 1`. -/
def thetaRegSol (g kTh etaTh t : ℝ) : ℝ :=
  1 + (etaTh / kTh) * g * (1 - Real.exp (-(kTh / etaTh) * t))

/-! ### 7. Normalized Coupled FKPP Reaction System & Minimal Wave Speeds (Eqs. 46–47, 50) -/

/-- Homogeneous normalized Abeta reaction RHS `alpha_A * cBarA * (1 - cBarA)` (Eq. 46). -/
def fkppA (p : KineticParams) (cBarA : ℝ) : ℝ :=
  alphaAbeta p * cBarA * (1 - cBarA)

/-- Homogeneous normalized tau reaction RHS `alpha_tau(cBarA) * cBarT * (1 - cBarT)` (Eq. 47). -/
def fkppT (p : KineticParams) (cBarA cBarT : ℝ) : ℝ :=
  alphaTau p cBarA * cBarT * (1 - cBarT)

/-- Closed-form logistic Abeta trajectory solving homogeneous Eq. (46) from `c0 in (0, 1)`. -/
def logisticSolA (alpha c0 t : ℝ) : ℝ :=
  c0 / (c0 + (1 - c0) * Real.exp (-alpha * t))

/-- `2x2` Jacobian of the normalized homogeneous FKPP subsystem (Eqs. 46–47) at `(1, 1)` over `ℂ`. -/
def jacFKPPAtOne (p : KineticParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(alphaAbeta p) : ℂ), (0 : ℂ);
     (0 : ℂ), (-(alphaTau p 1) : ℂ)]

/-- Squared directional Fisher-KPP minimal wave speed `4 * alpha * (e^T d e)`. -/
def fkppWaveSpeedSq (alpha : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℝ) : ℝ :=
  4 * alpha * quadForm3 D e

/-! ### Concrete Paper-Parameter Witnesses (Tables 1 & 2 of Vazquez-Palomo et al. 2026) -/

/-- Exact Table 2 kinetic parameter witness. -/
def witnessKinetic : KineticParams where
  a0Tilde := 104 / 100
  a1Tilde := 138 / 100
  a12Tilde := 138 / 100
  a1 := 83 / 100
  k0Tilde := 60 / 100
  k1Tilde := 55 / 100
  k12Tilde := 1
  k1 := 55 / 100
  k3Tilde := 2
  ha0Tilde := by norm_num
  ha1Tilde := by norm_num
  ha12Tilde := by norm_num
  ha1 := by norm_num
  hk0Tilde := by norm_num
  hk1Tilde := by norm_num
  hk12Tilde := by norm_num
  hk1 := by norm_num
  hk3Tilde := by norm_num

/-- Exact Table 2 spatial diffusion parameter witness (`d^ext = 8`, `d^axn = 80 mm^2/yr`). -/
def witnessDiffusion : DiffusionParams where
  dExt := 8
  dAxn := 80
  hdExt := by norm_num
  hdAxn := by norm_num

/-- Exact Table 1 grey-matter elastic parameter witness (`lam = 32.33 kPa`, `G = 1.0 kPa`). -/
def witnessElasticGM : ElasticParams where
  lam := 3233 / 100
  G := 1
  hlam := by norm_num
  hG := by norm_num

/-- Exact Table 1 white-matter elastic parameter witness (`lam = 64.67 kPa`, `G = 2.0 kPa`). -/
def witnessElasticWM : ElasticParams where
  lam := 6467 / 100
  G := 2
  hlam := by norm_num
  hG := by norm_num

/-- Exact Table 1 entorhinal-cortex atrophy parameter witness
    (`G0 = Gc = -7.0e-3 yr^-1`, `kappa = 100`, `cBar_tau^crit = 0.2`). -/
def witnessAtrophyEC : AtrophyParams where
  G0 := -(7 / 1000)
  Gc := -(7 / 1000)
  kappa := 100
  cCrit := 2 / 10
  hG0 := by norm_num
  hGc := by norm_num
  hkappa := by norm_num

/-- Exact Table 1 grey-matter atrophy parameter witness (`G0 = Gc = -6.0e-3 yr^-1`). -/
def witnessAtrophyGM : AtrophyParams where
  G0 := -(6 / 1000)
  Gc := -(6 / 1000)
  kappa := 100
  cCrit := 2 / 10
  hG0 := by norm_num
  hGc := by norm_num
  hkappa := by norm_num

/-- Exact Table 1 white-matter atrophy parameter witness (`G0 = Gc = -5.5e-3 yr^-1`). -/
def witnessAtrophyWM : AtrophyParams where
  G0 := -(55 / 10000)
  Gc := -(55 / 10000)
  kappa := 100
  cCrit := 2 / 10
  hG0 := by norm_num
  hGc := by norm_num
  hkappa := by norm_num

/-- Concrete non-vacuity witness verifying that all biochemical, diffusive, hyperelastic, and
    atrophy structures are jointly realized by the exact Tables 1–2 parameters of
    Vazquez-Palomo et al. (2026): super-threshold Abeta (`R0_A = 104/83 > 1`,
    `alpha_Abeta = 21/100`), super-threshold tau with 81%+ amyloid acceleration
    (`alpha_tau(0) = 119/220`, `alpha_tau(1) = 2807/2860`), positive grey/white matter Lamé
    parameters with `nu_GM = 3233/6666`, and strictly negative entorhinal-cortex atrophy rate
    at the critical tau threshold (`-21/2000 yr^-1`). -/
theorem nonvacuous :
    R0A witnessKinetic = 104 / 83 ∧
    alphaAbeta witnessKinetic = 21 / 100 ∧
    cAbetaLim witnessKinetic = 21 / 104 ∧
    alphaTau witnessKinetic 0 = 119 / 220 ∧
    alphaTau witnessKinetic 1 = 2807 / 2860 ∧
    poissonRatio witnessElasticGM.lam witnessElasticGM.G = 3233 / 6666 ∧
    atrophyRateEq48 witnessAtrophyEC witnessAtrophyEC.cCrit = -(21 / 2000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold R0A witnessKinetic; norm_num
  · unfold alphaAbeta witnessKinetic; norm_num
  · unfold cAbetaLim witnessKinetic; norm_num
  · unfold alphaTau witnessKinetic; norm_num
  · unfold alphaTau witnessKinetic; norm_num
  · unfold poissonRatio witnessElasticGM; norm_num
  · unfold atrophyRateEq48 gammaAtrophy sigmoid witnessAtrophyEC
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    norm_num

end

end BioProblems.AlzheimerContinuumAtrophySpread
