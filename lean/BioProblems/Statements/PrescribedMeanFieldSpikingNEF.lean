import Mathlib

/-!
# Obtaining Arbitrary Prescribed Mean Field Dynamics for Recurrently Coupled Networks of Type-I Spiking Neurons with Analytically Determined Weights

Formal specification for Wilten Nicola, Bryan Tripp, and Matthew Scott (2016),
*Frontiers in Computational Neuroscience* 10:15
(DOI:10.3389/fncom.2016.00015, PMC4770054, PMID:26973503).

Encodes:
1. Neural Engineering Framework (NEF) regularized least-squares convex optimality and
   uniqueness of optimal decoders `Phi = (G + lambda I)^{-1} Gamma` (Eqs. `(1)-(5)`),
   exact quadratic integrate-and-fire (QIF) to theta-neuron diffeomorphism `v = tan(theta / 2)`
   and exact improper firing-period integral `int_{-infty}^infty dv / (v^2 + I) = pi / sqrt(I)`
   (Eqs. `(8)`, `(10)-(11)`, `(17)-(18)`), Type-I tuning-curve scale invariance
   (Eqs. `(14)-(15)`, `(27)`), and verbatim audit of the synaptic filter Eq. `(20)` missing
   `1 / tau_s` normalization erratum (`int_0^infty E(t) dt = tau_s = 0.05 != 1` at `tau_s = 50 ms`).
2. Exact single-variable Type-I Abel and Type-II (`c = 0` and `c > 0`) Tuning Curve Transform
   (TCT) inversion theorems for all `C^2([-1, 1])` targets (Eqs. `(34)-(41)`, `(A1)-(A22)`),
   kernel non-uniqueness characterization, and verbatim audit of published errata:
   (a) Eqs. `(38)-(39)` / `(A16)-(A17)` factor-of-2 omission (`M(P^+, P^-) = 2 g(x)`),
   (b) Eqs. `(A13)` & `(A17)` OFF-integrand sign error `g''(-t - a)` vs `g''(t - a)`
       (yielding `3 x^3 - 3 x^2 + 3 x - 1` for `g(x) = x^3`),
   (c) Eq. `(A8)` Laplace second-derivative sign flip (`+ s f(0) + f'(0)` vs `- s f(0) - f'(0)`),
   (d) Eq. `(A21)` Type-II (`c = 0`) `A`/`B` swap, sign, and scaling erratum (yielding `2 x^2 + 2`
       for `g = 1`, `1` for `g = x`, and identically `0` for `g = x^2`).
3. Measure-theoretic `O(1 / N)` mean-squared error and regularized cost convergence for
   single-variable ON/OFF and multivariable scale-invariant decoders (Eqs. `(42)-(45)`, `(51)`),
   intercept PDF normalization `int_{-1}^1 rho_a(a) da = 1` (Eq. `(58)`), non-unique analytical
   Neural Integrator weight surfaces (Eqs. `(59)-(77)`), Dale's principle sign violation
   (Eq. `(76)`), and verbatim audit of Eq. `(65)` (`pi` inverted into numerator, `pi^2` inflation),
   Eqs. `(70)-(71)` / `(75)` (factor-of-4 error yielding `E[g_hat_N(x)] = x / 4` and converting
   the lossless integrator `s' = u` into a leaky filter `s' = -(3 / (4 tau_s)) s + (1 / 4) u`),
   and Eqs. `(72)` / `(77)` (postsynaptic `a_i` vs presynaptic `a_j` swap).
4. Exact 2D polar Fourier-to-polynomial basis mapping (Eq. `(50)`, Table 1) with verbatim audit
   of Table 1 rows 5-6 `sin(2 theta) / pi` vs `cos(2 theta) / pi` swap, exact Van der Pol
   Eq. `(79)` double integrals (including cubic `x y^2` cancellation yielding `x^3 + 3 x`),
   corrected Van der Pol 2D decoders vs verbatim audit of Eqs. `(80)-(81)` factor-of-2 omission
   (yielding `(x / 2, y / 2, x^3 / 2)` and flipping the origin from unstable `tr = mu > 0` to
   locally asymptotically stable `tr = mu / 2 - 1 / tau_s < 0` at both Fig. 8 parameter sets
   `tau_s = 0.05 s`, `mu = 0.7` and `mu = 5`).
5. Exact 3D spherical basis integrals on `[0, pi] x [0, 2 pi]` for Lorenz monomials
   `(x, y, z, x z, x y)` (Eqs. `(85)-(91)`), corrected 3D Lorenz decoders (plus uncontaminated
   `sin(2 theta) cos(psi)` `x z`-decoder), exact Lorenz divergence and symmetric nontrivial
   equilibria `C_+-`, and verbatim audit of Eq. `(88)` (extraneous `1 / pi` on `phi^x, phi^y`
   giving `x / pi, y / pi`, plus extraneous `/ 2` and mismatched `-(3 pi / 4) phi^y` on `phi^{xz}`
   giving `(1 / 2) x z + (3 (pi - 2) / 8) y`) and Eqs. `(89)-(90)` (omitted NEF recurrent `+ s`
   and `tau_s` terms from Eq. `(56)`, shifting divergence from `-(sigma + 1 + beta)` to
   `-(sigma + beta + 4) / tau_s` and pitchfork threshold from `rho = 1` to
   `2 (sigma + 1) / sigma = 2.2` at `sigma = 10`).
-/

namespace BioProblems.PrescribedMeanFieldSpikingNEF

/-! ## Section 2.1: NEF Quadratic Cost, QIF/Theta Neurons, Type-I Scaling & Synaptic Filter -/

/-- Regularized NEF quadratic objective `J(phi) = phi^T G phi - 2 phi^T Gamma + lambda ||phi||^2`
    (Eq. `(2)` up to the decoder-independent constant `int_X g(x)^2 dx`). -/
def nefQuadCost {N : ℕ} (G : Fin N → Fin N → ℝ) (Gamma : Fin N → ℝ) (lam : ℝ)
    (phi : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, phi i * G i j * phi j) -
    2 * (∑ i : Fin N, phi i * Gamma i) +
    lam * (∑ i : Fin N, (phi i) ^ 2)

/-- Exact theta-neuron firing rate `f_theta(I) = sqrt(I) / pi` derived from Eq. `(8)` & `(11)`. -/
noncomputable def thetaFiringRate (I : ℝ) : ℝ :=
  Real.sqrt I / Real.pi

/-- Type-I scale-invariant encoding gain `alpha = s * r^2 / (1 - a)` (Eq. `(14)` with `f(I) = sqrt(I)`). -/
noncomputable def typeIAlpha (s r a : ℝ) : ℝ :=
  s * r ^ 2 / (1 - a)

/-- Type-I scale-invariant encoding bias `beta = -a * r^2 / (1 - a)` (Eq. `(15)` with `f(I) = sqrt(I)`). -/
noncomputable def typeIBeta (r a : ℝ) : ℝ :=
  -(a * r ^ 2) / (1 - a)

/-- Exact unit-area exponential synaptic filter kernel `K_exact(t) = (1 / tau_s) exp(-t / tau_s)`
    solving Eq. `(19)`. -/
noncomputable def synapticKernelExact (tauS t : ℝ) : ℝ :=
  (1 / tauS) * Real.exp (-(t / tauS))

/-- Printed Eq. `(20)` exponential synaptic kernel `E(t) = exp(-t / tau_s)` (missing `1 / tau_s`). -/
noncomputable def synapticKernelPrintedEq20 (tauS t : ℝ) : ℝ :=
  Real.exp (-(t / tauS))

/-! ## Section 2.2-2.3 & Appendix: Single-Variable Type-I and Type-II Tuning Curve Transforms -/

/-- Type-I ON Tuning Curve Transform `L^+(P)(x) = int_{-1}^x P(a) sqrt(x - a) da`
    (Eqs. `(34)`, `(A1)`). -/
noncomputable def tctTypeIPlus (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ a in (-1 : ℝ)..x, P a * Real.sqrt (x - a)

/-- Type-I OFF Tuning Curve Transform `L^-(P)(x) = int_{-1}^{-x} P(a) sqrt(-x - a) da`
    (Eq. `(35)`). -/
noncomputable def tctTypeIMinus (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ a in (-1 : ℝ)..(-x), P a * Real.sqrt (-x - a)

/-- Combined Type-I Tuning Curve Transform `M(P^+, P^-)(x) = L^+(P^+)(x) + L^-(P^-)(x)`
    (Eq. `(36)`). -/
noncomputable def tctTypeI (Pplus Pminus : ℝ → ℝ) (x : ℝ) : ℝ :=
  tctTypeIPlus Pplus x + tctTypeIMinus Pminus x

/-- Corrected exact Type-I ON weighted decoder (1/2 of printed Eq. `(38)` / `(A16)`). -/
noncomputable def typeIDecoderPlusExact (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / Real.pi) * ((g (-1) + g 1) / 2 + g' (-1)) / Real.sqrt (1 + a) +
    ∫ t in (0 : ℝ)..(a + 1), g'' (a - t) / (Real.pi * Real.sqrt t)

/-- Corrected exact Type-I OFF weighted decoder (1/2 of printed Eq. `(39)`). -/
noncomputable def typeIDecoderMinusExact (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / Real.pi) * ((g (-1) + g 1) / 2 - g' 1) / Real.sqrt (1 + a) +
    ∫ t in (0 : ℝ)..(a + 1), g'' (t - a) / (Real.pi * Real.sqrt t)

/-- Printed Eq. `(38)` / `(A16)` Type-I ON weighted decoder (omits factor `1 / 2`). -/
noncomputable def typeIDecoderPlusPrintedEq38 (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  (2 / Real.pi) * ((g (-1) + g 1) / 2 + g' (-1)) / Real.sqrt (1 + a) +
    ∫ t in (0 : ℝ)..(a + 1), g'' (a - t) * (2 / (Real.pi * Real.sqrt t))

/-- Printed Eq. `(39)` Type-I OFF weighted decoder (correct argument `t - a`, omits factor `1 / 2`). -/
noncomputable def typeIDecoderMinusPrintedEq39 (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  (2 / Real.pi) * ((g (-1) + g 1) / 2 - g' 1) / Real.sqrt (1 + a) +
    ∫ t in (0 : ℝ)..(a + 1), g'' (t - a) * (2 / (Real.pi * Real.sqrt t))

/-- Printed Eq. `(A17)` Type-I OFF weighted decoder (omits factor `1 / 2` AND uses `g''(-t - a)`). -/
noncomputable def typeIDecoderMinusPrintedEqA17 (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  (2 / Real.pi) * ((g (-1) + g 1) / 2 - g' 1) / Real.sqrt (1 + a) +
    ∫ t in (0 : ℝ)..(a + 1), g'' (-t - a) * (2 / (Real.pi * Real.sqrt t))

/-- Type-II ON Tuning Curve Transform `L_c^+(P)(x) = int_{-1}^x P(a) (x - a + c) da`
    (Eq. `(A20)`). -/
noncomputable def tctTypeIIPlus (c : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ a in (-1 : ℝ)..x, P a * (x - a + c)

/-- Type-II OFF Tuning Curve Transform `L_c^-(P)(x) = int_{-1}^{-x} P(a) (-x - a + c) da`
    (Eq. `(A20)`). -/
noncomputable def tctTypeIIMinus (c : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ a in (-1 : ℝ)..(-x), P a * (-x - a + c)

/-- Linear remainder constant `A(g)` from Eq. `(A14)`. -/
noncomputable def remainderConstA (g g' : ℝ → ℝ) : ℝ :=
  (g (-1) + g 1) / 2 + (g' (-1) - g' 1) / 2

/-- Linear remainder slope `B(g)` from Eq. `(A14)`. -/
noncomputable def remainderSlopeB (g' : ℝ → ℝ) : ℝ :=
  (g' (-1) + g' 1) / 2

/-- Corrected exact Type-II (`c = 0`) ON weighted decoder. -/
noncomputable def typeIIC0DecoderPlusExact (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * remainderConstA g g' * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 +
    remainderSlopeB g' / 2 + g'' a / 2

/-- Corrected exact Type-II (`c = 0`) OFF weighted decoder. -/
noncomputable def typeIIC0DecoderMinusExact (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * remainderConstA g g' * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 -
    remainderSlopeB g' / 2 + g'' (-a) / 2

/-- Printed Eq. `(A21)` Type-II (`c = 0`) ON weighted decoder (swaps `A, B`, wrong sign/scale). -/
noncomputable def typeIIC0DecoderPlusPrintedEqA21 (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * remainderConstA g g' +
    2 * remainderSlopeB g' * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + g'' a

/-- Printed Eq. `(A21)` Type-II (`c = 0`) OFF weighted decoder. -/
noncomputable def typeIIC0DecoderMinusPrintedEqA21 (g g' g'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * remainderConstA g g' +
    2 * remainderSlopeB g' * a * (a ^ 2 - 3) / (a ^ 2 + 1) ^ 3 + g'' (-a)

/-- Type-II (`c > 0`) ON convolution decoder from Eq. `(A22)`. -/
noncomputable def typeIICPosDecoderPlusEqA22 (c : ℝ) (h'' : ℝ → ℝ) (a : ℝ) : ℝ :=
  (1 / c) * ∫ t in (0 : ℝ)..(a + 1), Real.exp (-(t / c)) * h'' (a - t)

/-! ## Section 3.1: Intercept PDF & Neural Integrator Weight Surfaces -/

/-- Intercept probability density `rho_a(a) = 1 / (2 sqrt(2) sqrt(1 + a))` on `(-1, 1)`
    (Eq. `(58)`). -/
noncomputable def interceptDensityEq58 (a : ℝ) : ℝ :=
  1 / (2 * Real.sqrt 2 * Real.sqrt (1 + a))

/-- Asymptotic expectation of an `N`-neuron 1D ON/OFF network (`N / 2` ON, `N / 2` OFF) with
    firing rates `M sqrt(+-x - a)` and intercept density `rho_a` (Eq. `(58)`). -/
noncomputable def expect1DIntegrator (N M : ℝ) (phiPlus phiMinus : ℝ → ℝ) (x : ℝ) : ℝ :=
  (N / 2) * tctTypeIPlus (fun a => phiPlus a * M * interceptDensityEq58 a) x +
    (N / 2) * tctTypeIMinus (fun a => phiMinus a * M * interceptDensityEq58 a) x

/-- Neural Integrator 1 decoder (Eq. `(63)`): `phi_i^+- = e_i * 4 sqrt(2) / (N M pi)`. -/
noncomputable def integrator1Decoder (N M e : ℝ) : ℝ :=
  e * (4 * Real.sqrt 2 / (N * M * Real.pi))

/-- Neural Integrator 1 synaptic weight (Eq. `(64)` / `(73)`). -/
noncomputable def integrator1Weight (N M ei ej : ℝ) : ℝ :=
  ei * M ^ 2 * integrator1Decoder N M ej

/-- Corrected exact nullspace weighted decoder for `eps(x) = (1 - x^2)^2` (`pi` in denominator). -/
noncomputable def integrator2EpsWeightedExact (M a : ℝ) : ℝ :=
  (32 / (5 * Real.pi * M)) * (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)

/-- Printed Eq. `(65)` nullspace weighted decoder (`pi` inverted into numerator). -/
noncomputable def integrator2EpsWeightedPrintedEq65 (M a : ℝ) : ℝ :=
  (32 * Real.pi / (5 * M)) * (4 * a ^ 2 - 2 * a - 1) * Real.sqrt (1 + a)

/-- Neural Integrator 2 decoder (Eq. `(67)`). -/
noncomputable def integrator2Decoder (N M e a : ℝ) : ℝ :=
  integrator1Decoder N M e +
    e * (64 * Real.sqrt 2 / (5 * M * Real.pi * N)) * (1 + a) * (4 * a ^ 2 - 2 * a - 1)

/-- Neural Integrator 2 synaptic weight (Eq. `(68)` / `(74)`). -/
noncomputable def integrator2Weight (N M ei ej aj : ℝ) : ℝ :=
  ei * M ^ 2 * integrator2Decoder N M ej aj

/-- Corrected exact quadratic-split weighted decoder for `g^+(x) = (1/4)(1 + x)^2`. -/
noncomputable def integrator3WeightedExact (M a : ℝ) : ℝ :=
  (2 / (M * Real.pi)) * Real.sqrt (1 + a)

/-- Printed Eq. `(70)` quadratic-split weighted decoder (half of exact). -/
noncomputable def integrator3WeightedPrintedEq70 (M a : ℝ) : ℝ :=
  (1 / (M * Real.pi)) * Real.sqrt (1 + a)

/-- Corrected exact Neural Integrator 3 decoder (`4x` printed Eq. `(71)`). -/
noncomputable def integrator3DecoderExact (N M e a : ℝ) : ℝ :=
  e * (8 * Real.sqrt 2 * (1 + a) / (M * N * Real.pi))

/-- Printed Eq. `(71)` Neural Integrator 3 decoder (`1/4` of exact). -/
noncomputable def integrator3DecoderPrintedEq71 (N M e a : ℝ) : ℝ :=
  e * (2 * Real.sqrt 2 * (1 + a) / (M * N * Real.pi))

/-- Printed Eq. `(75)` Neural Integrator 3 weight (presynaptic `a_j`, `1/4` of exact). -/
noncomputable def integrator3WeightPrintedEq75 (N M ei ej aj : ℝ) : ℝ :=
  ei * ej * (2 * Real.sqrt 2 * (1 + aj) * M / (N * Real.pi))

/-- Printed Eq. `(72)` Neural Integrator 3 weight (erroneously uses postsynaptic `a_i`). -/
noncomputable def integrator3WeightPrintedEq72 (N M ei ej ai : ℝ) : ℝ :=
  ei * ej * (2 * Real.sqrt 2 * (1 + ai) * M / (N * Real.pi))

/-! ## Section 2.4 & 3.2: 2D Polar Basis (Table 1) & Van der Pol Oscillator -/

/-- 2D polar basis-to-polynomial integral operator `int_0^{2 pi} P(theta) (x cos theta + y sin theta + 1)^n dtheta`
    (Eq. `(50)`, Table 1). -/
noncomputable def polarBasisIntegral (P : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  ∫ th in (0 : ℝ)..(2 * Real.pi), P th * (Real.cos th * x + Real.sin th * y + 1) ^ n

/-- Asymptotic expectation of an `N`-neuron 2D Type-I network under uniform `theta in [0, 2 pi]`
    (`rho_theta = 1 / (2 pi)`) and intercept density `rho_a` (Eq. `(58)`). -/
noncomputable def expect2DTypeI (N M : ℝ) (phi : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (N / (2 * Real.pi)) *
    ∫ th in (0 : ℝ)..(2 * Real.pi),
      tctTypeIPlus (fun a => phi th a * M * interceptDensityEq58 a)
        (Real.cos th * x + Real.sin th * y)

/-- Van der Pol vector field `F(x, y) = mu (x - x^3 / 3 - y)` (Eq. `(78)`). -/
noncomputable def vdpF (mu x y : ℝ) : ℝ := mu * (x - x ^ 3 / 3 - y)

/-- Van der Pol vector field `G(x, y) = x / mu` (Eq. `(78)`). -/
noncomputable def vdpG (mu x : ℝ) : ℝ := x / mu

/-- Printed Eq. `(80)` Van der Pol `x`-decoder (`1/2` of exact). -/
noncomputable def vdpDecoderXPrintedEq80 (N M th : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.cos th / (M * N * Real.pi)

/-- Printed Eq. `(80)` Van der Pol `y`-decoder (`1/2` of exact). -/
noncomputable def vdpDecoderYPrintedEq80 (N M th : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.sin th / (M * N * Real.pi)

/-- Printed Eq. `(81)` Van der Pol `x^3`-decoder (`1/2` of exact). -/
noncomputable def vdpDecoderX3PrintedEq81 (N M th a : ℝ) : ℝ :=
  32 * Real.sqrt 2 * (Real.cos (3 * th) + Real.cos th) * (1 + a) ^ 2 / (Real.pi * M * N) -
    3 * vdpDecoderXPrintedEq80 N M th

/-- Corrected exact Van der Pol `x`-decoder (`2x` printed Eq. `(80)`). -/
noncomputable def vdpDecoderXExact (N M th : ℝ) : ℝ :=
  2 * vdpDecoderXPrintedEq80 N M th

/-- Corrected exact Van der Pol `y`-decoder (`2x` printed Eq. `(80)`). -/
noncomputable def vdpDecoderYExact (N M th : ℝ) : ℝ :=
  2 * vdpDecoderYPrintedEq80 N M th

/-- Corrected exact Van der Pol `x^3`-decoder (`2x` printed Eq. `(81)`). -/
noncomputable def vdpDecoderX3Exact (N M th a : ℝ) : ℝ :=
  2 * vdpDecoderX3PrintedEq81 N M th a

/-! ## Section 3.3: 3D Spherical Basis & Lorenz Chaotic Attractor -/

/-- 3D spherical inner product `e(theta, psi) . (x, y, z)` with
    `e = (sin theta cos psi, sin theta sin psi, cos theta)`. -/
noncomputable def sphereDot (th ps x y z : ℝ) : ℝ :=
  Real.sin th * Real.cos ps * x + Real.sin th * Real.sin ps * y + Real.cos th * z

/-- 3D spherical angular basis integral `int_0^pi int_0^{2 pi} P(theta, psi) (e . x + 1)^n dpsi dtheta`. -/
noncomputable def sphereBasisIntegral (P : ℝ → ℝ → ℝ) (n : ℕ) (x y z : ℝ) : ℝ :=
  ∫ th in (0 : ℝ)..Real.pi,
    ∫ ps in (0 : ℝ)..(2 * Real.pi), P th ps * (sphereDot th ps x y z + 1) ^ n

/-- Asymptotic expectation of an `N`-neuron 3D Type-I network under uniform spherical angles
    `rho(theta, psi) = 1 / (2 pi^2)` on `[0, pi] x [0, 2 pi]` and `rho_a` (Eq. `(58)`). -/
noncomputable def expect3DTypeI (N M : ℝ) (phi : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (N / (2 * Real.pi ^ 2)) *
    ∫ th in (0 : ℝ)..Real.pi,
      ∫ ps in (0 : ℝ)..(2 * Real.pi),
        tctTypeIPlus (fun a => phi th ps a * M * interceptDensityEq58 a) (sphereDot th ps x y z)

/-- Printed Eq. `(88)` Lorenz `x`-decoder (extraneous `1 / pi`). -/
noncomputable def lorenzDecoderXPrintedEq88 (N M _th ps _a : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.cos ps / (N * M * Real.pi)

/-- Printed Eq. `(88)` Lorenz `y`-decoder (extraneous `1 / pi`). -/
noncomputable def lorenzDecoderYPrintedEq88 (N M _th ps _a : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.sin ps / (N * M * Real.pi)

/-- Exact Eq. `(88)` Lorenz `z`-decoder. -/
noncomputable def lorenzDecoderZ (N M th _ps _a : ℝ) : ℝ :=
  8 * Real.sqrt 2 * Real.cos th / (N * M * Real.pi)

/-- Printed Eq. `(88)` Lorenz `x z`-decoder (extraneous `/ 2` and mismatched `-(3 pi / 4) phi^y`). -/
noncomputable def lorenzDecoderXZPrintedEq88 (N M th ps a : ℝ) : ℝ :=
  24 * Real.sqrt 2 * Real.cos (th - ps) * (1 + a) / (2 * N * M) -
    (3 * Real.pi / 4) * lorenzDecoderYPrintedEq88 N M th ps a

/-- Exact Eq. `(88)` Lorenz `x y`-decoder. -/
noncomputable def lorenzDecoderXY (N M _th ps a : ℝ) : ℝ :=
  64 * Real.sqrt 2 * Real.sin (2 * ps) * (1 + a) / (N * M * Real.pi)

/-- Corrected exact Lorenz `x`-decoder. -/
noncomputable def lorenzDecoderXExact (N M _th ps _a : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.cos ps / (N * M)

/-- Corrected exact Lorenz `y`-decoder. -/
noncomputable def lorenzDecoderYExact (N M _th ps _a : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.sin ps / (N * M)

/-- Corrected exact Lorenz `x z`-decoder via `cos(theta - psi)`. -/
noncomputable def lorenzDecoderXZExact (N M th ps a : ℝ) : ℝ :=
  24 * Real.sqrt 2 * Real.cos (th - ps) * (1 + a) / (N * M) -
    (3 * Real.pi / 4) * lorenzDecoderYExact N M th ps a

/-- Uncontaminated exact Lorenz `x z`-decoder via `sin(2 theta) cos(psi)`. -/
noncomputable def lorenzDecoderXZClean (N M th ps a : ℝ) : ℝ :=
  64 * Real.sqrt 2 * Real.sin (2 * th) * Real.cos ps * (1 + a) / (N * M * Real.pi)

/-- Exact Lorenz vector field `(F, G, H)` (Eqs. `(85)-(87)`). -/
def lorenzF (sig x y : ℝ) : ℝ := sig * (y - x)
def lorenzG (rho x y z : ℝ) : ℝ := x * (rho - z) - y
def lorenzH (bet x y z : ℝ) : ℝ := x * y - bet * z

/-- Rate ODE vector field produced when printed Eqs. `(89)-(90)` (missing `+ s` and `tau_s`)
    are substituted into Eq. `(54)`: `s' = (-s + (F, G, H)) / tau_s`. -/
noncomputable def lorenzPrintedRateF (tauS sig x y : ℝ) : ℝ := (-x + lorenzF sig x y) / tauS
noncomputable def lorenzPrintedRateG (tauS rho x y z : ℝ) : ℝ := (-y + lorenzG rho x y z) / tauS
noncomputable def lorenzPrintedRateH (tauS bet x y z : ℝ) : ℝ := (-z + lorenzH bet x y z) / tauS

/-! ## Five Substantive Mathematical Statements -/

/-- Statement 1: NEF regularized convex optimality and uniqueness of `Phi = (G + lambda I)^{-1} Gamma`
    (Eqs. `(2)-(5)`), exact QIF-to-theta diffeomorphism `v = tan(theta / 2)` and firing period
    `pi / sqrt(I)` (Eqs. `(8)`, `(11)`, `(17)-(18)`), Type-I tuning-curve scale invariance
    (Eqs. `(14)-(15)`, `(27)`), and verbatim audit of the Eq. `(20)` synaptic filter missing
    `1 / tau_s` erratum (`int_0^infty E(t) dt = tau_s != 1`, `20x` error at `tau_s = 50 ms`). -/
def StatementNEFOptimalityQIFThetaAndSynapticFilter : Prop :=
  (∀ (N : ℕ) (G : Fin N → Fin N → ℝ) (Gamma Phi : Fin N → ℝ) (lam : ℝ),
    0 < lam →
    (∀ i j, G i j = G j i) →
    (∀ v : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * G i j * v j) →
    (∀ i : Fin N, (∑ j : Fin N, G i j * Phi j) + lam * Phi i = Gamma i) →
    (∀ phi : Fin N → ℝ,
      nefQuadCost G Gamma lam phi - nefQuadCost G Gamma lam Phi =
        (∑ i : Fin N, ∑ j : Fin N, (phi i - Phi i) * G i j * (phi j - Phi j)) +
          lam * (∑ i : Fin N, (phi i - Phi i) ^ 2) ∧
      lam * (∑ i : Fin N, (phi i - Phi i) ^ 2) ≤
        nefQuadCost G Gamma lam phi - nefQuadCost G Gamma lam Phi ∧
      nefQuadCost G Gamma lam Phi ≤ nefQuadCost G Gamma lam phi ∧
      (nefQuadCost G Gamma lam phi = nefQuadCost G Gamma lam Phi ↔ phi = Phi))) ∧
  (∀ (theta : ℝ → ℝ) (I t : ℝ),
    Real.cos (theta t / 2) ≠ 0 →
    HasDerivAt theta (1 - Real.cos (theta t) + (1 + Real.cos (theta t)) * I) t →
    HasDerivAt (fun s => Real.tan (theta s / 2)) ((Real.tan (theta t / 2)) ^ 2 + I) t) ∧
  (∀ I : ℝ, 0 < I →
    (∫ v : ℝ, (v ^ 2 + I)⁻¹) = Real.pi / Real.sqrt I ∧
    (∫ v : ℝ, (v ^ 2 + I)⁻¹)⁻¹ = thetaFiringRate I) ∧
  (∀ s r a x : ℝ, (s = 1 ∨ s = -1) → 0 ≤ r → a < 1 → a ≤ s * x →
    typeIAlpha s r a * (s * a) + typeIBeta r a = 0 ∧
    Real.sqrt (typeIAlpha s r a * s + typeIBeta r a) = r ∧
    Real.sqrt (typeIAlpha s r a * x + typeIBeta r a) =
      (r / Real.sqrt (1 - a)) * Real.sqrt (s * x - a)) ∧
  (∀ tauS : ℝ, 0 < tauS →
    (∀ t : ℝ, HasDerivAt (synapticKernelExact tauS) (-(synapticKernelExact tauS t) / tauS) t) ∧
    synapticKernelExact tauS 0 = 1 / tauS ∧
    (∫ t in Set.Ioi (0 : ℝ), synapticKernelExact tauS t) = 1 ∧
    (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 tauS t) = tauS ∧
    (tauS ≠ 1 → (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 tauS t) ≠ 1)) ∧
  ((∫ t in Set.Ioi (0 : ℝ), synapticKernelExact (1 / 20) t) = 1 ∧
    (∫ t in Set.Ioi (0 : ℝ), synapticKernelPrintedEq20 (1 / 20) t) = 1 / 20)

/-- Statement 2: Single-variable Type-I Abel and Type-II (`c = 0`, `c > 0`) Tuning Curve Transform
    exact inversion theorems (Eqs. `(34)-(41)`, `(A1)-(A22)`), kernel non-uniqueness, and verbatim
    audit of printed errata in Eqs. `(38)-(39)` / `(A16)-(A17)` (factor-of-2 omission),
    Eqs. `(A13)` / `(A17)` (OFF argument `-t - a`), Eq. `(A8)` (Laplace sign flip), and
    Eq. `(A21)` (Type-II `c = 0` `A`/`B` swap and sign/scale error). -/
def StatementSingleVarTCTInversionAndTypeITypeIIErrata : Prop :=
  (∀ u x : ℝ, u < x →
    (2 / Real.pi) * (∫ a in u..x, Real.sqrt (x - a) / Real.sqrt (a - u)) = x - u) ∧
  (∀ (g g' g'' : ℝ → ℝ),
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' u) u) →
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' u) u) →
    ContinuousOn g'' (Set.Icc (-1 : ℝ) 1) →
    ∀ x : ℝ, -1 < x → x < 1 →
      tctTypeI (typeIDecoderPlusExact g g' g'') (typeIDecoderMinusExact g g' g'') x = g x ∧
      tctTypeI (typeIDecoderPlusPrintedEq38 g g' g'')
        (typeIDecoderMinusPrintedEq39 g g' g'') x = 2 * g x) ∧
  (∀ x : ℝ, -1 < x → x < 1 →
    tctTypeI (typeIDecoderPlusPrintedEq38 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u))
      (typeIDecoderMinusPrintedEqA17 (fun u => u ^ 3) (fun u => 3 * u ^ 2) (fun u => 6 * u)) x =
      3 * x ^ 3 - 3 * x ^ 2 + 3 * x - 1) ∧
  (∀ (Pplus Pminus PepsPlus PepsMinus : ℝ → ℝ) (x : ℝ),
    IntervalIntegrable (fun a => Pplus a * Real.sqrt (x - a)) MeasureTheory.volume (-1) x →
    IntervalIntegrable (fun a => PepsPlus a * Real.sqrt (x - a)) MeasureTheory.volume (-1) x →
    IntervalIntegrable (fun a => Pminus a * Real.sqrt (-x - a)) MeasureTheory.volume (-1) (-x) →
    IntervalIntegrable (fun a => PepsMinus a * Real.sqrt (-x - a)) MeasureTheory.volume (-1) (-x) →
    tctTypeIPlus PepsPlus x = tctTypeIMinus PepsMinus x →
    tctTypeI (fun a => Pplus a + PepsPlus a) (fun a => Pminus a - PepsMinus a) x =
      tctTypeI Pplus Pminus x) ∧
  (∀ s : ℝ, 0 < s →
    s ^ 2 * (∫ t in Set.Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-(s * t))) - s * 1 - 0 = 0 ∧
    s ^ 2 * (∫ t in Set.Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-(s * t))) + s * 1 + 0 = 2 * s ∧
    s ^ 2 * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(s * t))) - s * 0 - 1 = 0 ∧
    s ^ 2 * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(s * t))) + s * 0 + 1 = 2) ∧
  (∀ (g g' g'' : ℝ → ℝ),
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' u) u) →
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' u) u) →
    ContinuousOn g'' (Set.Icc (-1 : ℝ) 1) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      tctTypeIIPlus 0 (typeIIC0DecoderPlusExact g g' g'') x +
        tctTypeIIMinus 0 (typeIIC0DecoderMinusExact g g' g'') x = g x) ∧
  (∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    tctTypeIIPlus 0 (typeIIC0DecoderPlusPrintedEqA21 (fun _ => 1) (fun _ => 0) (fun _ => 0)) x +
      tctTypeIIMinus 0 (typeIIC0DecoderMinusPrintedEqA21 (fun _ => 1) (fun _ => 0) (fun _ => 0)) x =
      2 * x ^ 2 + 2 ∧
    tctTypeIIPlus 0 (typeIIC0DecoderPlusPrintedEqA21 (fun u => u) (fun _ => 1) (fun _ => 0)) x +
      tctTypeIIMinus 0 (typeIIC0DecoderMinusPrintedEqA21 (fun u => u) (fun _ => 1) (fun _ => 0)) x =
      1 ∧
    tctTypeIIPlus 0 (typeIIC0DecoderPlusPrintedEqA21 (fun u => u ^ 2) (fun u => 2 * u) (fun _ => 2)) x +
      tctTypeIIMinus 0 (typeIIC0DecoderMinusPrintedEqA21 (fun u => u ^ 2) (fun u => 2 * u) (fun _ => 2)) x =
      0) ∧
  (∀ (c : ℝ) (h h' h'' : ℝ → ℝ), 0 < c →
    h (-1) = 0 → h' (-1) = 0 →
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' u) u) →
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h' (h'' u) u) →
    ContinuousOn h'' (Set.Icc (-1 : ℝ) 1) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      tctTypeIIPlus c (typeIICPosDecoderPlusEqA22 c h'') x = h x)

/-- Statement 3: Measure-theoretic `O(1 / N)` MSE and regularized cost convergence for
    single-variable ON/OFF and multivariable scale-invariant decoders (Eqs. `(42)-(45)`, `(51)`),
    exact Eq. `(58)` intercept PDF normalization, non-unique analytical Neural Integrator weight
    surfaces, Dale's principle sign violation (Eq. `(76)`), and verbatim audit of Eq. `(65)`
    (`pi` in numerator), Eqs. `(70)-(71)` / `(75)` (factor-of-4 error yielding `x / 4` and leaky
    dynamics `s' = -(3 / (4 tau_s)) s + (1 / 4) u`), and Eqs. `(72)` / `(77)` (`a_i` vs `a_j`). -/
def StatementConvergenceRatesAndNeuralIntegratorWeightSurfaces : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (N : ℕ) (Y : Fin N → Ω → ℝ) (g v : ℝ),
    0 < N →
    (∀ i, MeasureTheory.MemLp (Y i) 2 μ) →
    (∀ i j, i ≠ j → ProbabilityTheory.IndepFun (Y i) (Y j) μ) →
    (∀ i, ∫ ω, Y i ω ∂μ = g) →
    (∀ i, ProbabilityTheory.variance (Y i) μ = v) →
    let gHat : Ω → ℝ := fun ω => (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω
    (∫ ω, gHat ω ∂μ = g) ∧
    (∫ ω, (gHat ω - g) ^ 2 ∂μ = v / (N : ℝ))) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (m : ℕ) (Xp Xm : Fin m → Ω → ℝ)
    (gp gm vp vm : ℝ),
    0 < m →
    (∀ i, MeasureTheory.MemLp (Xp i) 2 μ) →
    (∀ i, MeasureTheory.MemLp (Xm i) 2 μ) →
    (∀ i j, i ≠ j → ProbabilityTheory.IndepFun (Xp i) (Xp j) μ) →
    (∀ i j, i ≠ j → ProbabilityTheory.IndepFun (Xm i) (Xm j) μ) →
    ProbabilityTheory.IndepFun (fun ω => ∑ i : Fin m, Xp i ω) (fun ω => ∑ i : Fin m, Xm i ω) μ →
    (∀ i, ∫ ω, Xp i ω ∂μ = gp) →
    (∀ i, ∫ ω, Xm i ω ∂μ = gm) →
    (∀ i, ProbabilityTheory.variance (Xp i) μ = vp) →
    (∀ i, ProbabilityTheory.variance (Xm i) μ = vm) →
    let gHat : Ω → ℝ := fun ω =>
      (1 / (m : ℝ)) * (∑ i : Fin m, Xp i ω) + (1 / (m : ℝ)) * (∑ i : Fin m, Xm i ω)
    (∫ ω, gHat ω ∂μ = gp + gm) ∧
    (∫ ω, (gHat ω - (gp + gm)) ^ 2 ∂μ = (2 / ((2 * m : ℕ) : ℝ)) * (vp + vm))) ∧
  (∀ (vInt lam eGamSq : ℝ), 0 ≤ vInt → 0 ≤ lam → 0 ≤ eGamSq →
    Filter.Tendsto (fun N : ℕ => (vInt + lam * eGamSq) / (N : ℝ)) Filter.atTop (nhds 0)) ∧
  ((∫ a in (-1 : ℝ)..1, interceptDensityEq58 a) = 1) ∧
  (∀ N M x : ℝ, 0 < N → 0 < M → -1 < x → x < 1 →
    expect1DIntegrator N M (fun _ => integrator1Decoder N M 1)
      (fun _ => integrator1Decoder N M (-1)) x = x ∧
    M * tctTypeIPlus (integrator2EpsWeightedExact M) x = (1 - x ^ 2) ^ 2 ∧
    M * tctTypeIMinus (integrator2EpsWeightedExact M) x = (1 - x ^ 2) ^ 2 ∧
    M * tctTypeIPlus (integrator2EpsWeightedPrintedEq65 M) x = Real.pi ^ 2 * (1 - x ^ 2) ^ 2 ∧
    expect1DIntegrator N M (fun a => integrator2Decoder N M 1 a)
      (fun a => integrator2Decoder N M (-1) a) x = x ∧
    M * tctTypeIPlus (integrator3WeightedExact M) x = (1 + x) ^ 2 / 4 ∧
    M * tctTypeIPlus (integrator3WeightedPrintedEq70 M) x = (1 + x) ^ 2 / 8 ∧
    expect1DIntegrator N M (fun a => integrator3DecoderExact N M 1 a)
      (fun a => integrator3DecoderExact N M (-1) a) x = x ∧
    expect1DIntegrator N M (fun a => integrator3DecoderPrintedEq71 N M 1 a)
      (fun a => integrator3DecoderPrintedEq71 N M (-1) a) x = x / 4) ∧
  (∀ tauS s u : ℝ, 0 < tauS →
    (-s + (s + tauS * u) / 4) / tauS = -(3 / (4 * tauS)) * s + u / 4) ∧
  (∀ N M : ℝ, 0 < N → 0 < M →
    N * integrator1Weight N M 1 1 ≠ N * integrator2Weight N M 1 1 0 ∧
    integrator1Weight N M 1 1 * integrator1Weight N M (-1) 1 < 0 ∧
    (∀ ai aj : ℝ, ai ≠ aj →
      integrator3WeightPrintedEq72 N M 1 1 ai ≠ integrator3WeightPrintedEq75 N M 1 1 aj))

/-- Statement 4: 2D polar Fourier-to-polynomial basis mapping (Eq. `(50)`, Table 1), verbatim
    refutation of Table 1 rows 5-6 `sin(2 theta) / pi` vs `cos(2 theta) / pi` swap, exact
    Van der Pol Eq. `(79)` double integrals (including cubic `x y^2` cancellation), corrected
    Van der Pol 2D decoders vs verbatim audit of Eqs. `(80)-(81)` factor-of-2 omission and
    origin stabilization at Fig. 8 parameter regimes (`tau_s = 0.05 s`, `mu = 0.7` and `mu = 5`). -/
def StatementPolarBasisTable1AndVanDerPolErrata : Prop :=
  (∀ x y : ℝ,
    polarBasisIntegral (fun _ => 1 / (2 * Real.pi)) 1 x y = 1 ∧
    polarBasisIntegral (fun th => Real.cos th / Real.pi) 1 x y = x ∧
    polarBasisIntegral (fun th => Real.sin th / Real.pi) 1 x y = y ∧
    polarBasisIntegral (fun _ => 1 / Real.pi) 2 x y = x ^ 2 + y ^ 2 + 2 ∧
    polarBasisIntegral (fun th => Real.sin (2 * th) / Real.pi) 2 x y = x * y ∧
    polarBasisIntegral (fun th => Real.cos (2 * th) / Real.pi) 2 x y = (x ^ 2 - y ^ 2) / 2) ∧
  (polarBasisIntegral (fun th => Real.sin (2 * th) / Real.pi) 2 1 0 ≠ ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 ∧
    polarBasisIntegral (fun th => Real.cos (2 * th) / Real.pi) 2 1 0 ≠ (1 : ℝ) * 0) ∧
  (∀ z : ℝ, -1 < z →
    tctTypeIPlus (fun a => 2 / (Real.pi * Real.sqrt (1 + a))) z = z + 1 ∧
    tctTypeIPlus (fun a => 16 * (Real.sqrt (1 + a)) ^ 3 / Real.pi) z = (z + 1) ^ 3) ∧
  (∀ x y : ℝ,
    polarBasisIntegral (fun th => (Real.cos (3 * th) + Real.cos th) / Real.pi) 3 x y =
      x ^ 3 + 3 * x) ∧
  (∀ N M x y : ℝ, 0 < N → 0 < M → x ^ 2 + y ^ 2 < 1 →
    expect2DTypeI N M (fun th _ => vdpDecoderXExact N M th) x y = x ∧
    expect2DTypeI N M (fun th _ => vdpDecoderYExact N M th) x y = y ∧
    expect2DTypeI N M (fun th a => vdpDecoderX3Exact N M th a) x y = x ^ 3 ∧
    expect2DTypeI N M (fun th _ => vdpDecoderXPrintedEq80 N M th) x y = x / 2 ∧
    expect2DTypeI N M (fun th _ => vdpDecoderYPrintedEq80 N M th) x y = y / 2 ∧
    expect2DTypeI N M (fun th a => vdpDecoderX3PrintedEq81 N M th a) x y = x ^ 3 / 2) ∧
  (∀ tauS mu x y : ℝ, 0 < tauS → 0 < mu →
    (-x + (x + tauS * vdpF mu x y) / 2) / tauS = -(1 / (2 * tauS)) * x + vdpF mu x y / 2 ∧
    (-y + (y + tauS * vdpG mu x) / 2) / tauS = -(1 / (2 * tauS)) * y + vdpG mu x / 2 ∧
    (vdpF mu x y = 0 ∧ vdpG mu x = 0 ↔ x = 0 ∧ y = 0)) ∧
  (let tauS : ℝ := 1 / 20
   ∀ mu : ℝ, mu = 7 / 10 ∨ mu = 5 →
     0 < mu ∧
     mu / 2 - 1 / tauS < 0 ∧
     0 < (-(1 / (2 * tauS)) + mu / 2) * (-(1 / (2 * tauS))) + 1 / 4)

/-- Statement 5: Exact 3D spherical basis integrals on `[0, pi] x [0, 2 pi]` for Lorenz monomials
    `(x, y, z, x z, x y)` (Eqs. `(85)-(91)`), corrected 3D Lorenz decoders and clean
    `sin(2 theta) cos(psi)` `x z`-decoder, exact Lorenz divergence and symmetric nontrivial
    equilibria `C_+-`, and verbatim audit of printed Eq. `(88)` (`phi^x -> x / pi`,
    `phi^y -> y / pi`, `phi^{xz} -> (1/2) x z + (3 (pi - 2) / 8) y`) and printed Eqs. `(89)-(90)`
    (missing NEF `+ s` and `tau_s`, shifting divergence and raising the pitchfork threshold from
    `rho = 1` to `rho = 2 (sigma + 1) / sigma = 2.2` at `sigma = 10`). -/
def StatementSphericalBasisLorenzAttractorsAndEq88_90Errata : Prop :=
  (∀ x y z : ℝ,
    sphereBasisIntegral (fun _ ps => Real.cos ps) 1 x y z = 2 * Real.pi * x ∧
    sphereBasisIntegral (fun _ ps => Real.sin ps) 1 x y z = 2 * Real.pi * y ∧
    sphereBasisIntegral (fun th _ => Real.cos th) 1 x y z = Real.pi ^ 2 * z ∧
    sphereBasisIntegral (fun _ ps => Real.sin (2 * ps)) 2 x y z = Real.pi ^ 2 * x * y / 2 ∧
    sphereBasisIntegral (fun th ps => Real.cos (th - ps)) 2 x y z =
      4 * Real.pi * x * z / 3 + Real.pi ^ 2 * y ∧
    sphereBasisIntegral (fun th ps => Real.sin (2 * th) * Real.cos ps) 2 x y z =
      Real.pi ^ 2 * x * z / 2) ∧
  (∀ N M x y z : ℝ, 0 < N → 0 < M → x ^ 2 + y ^ 2 + z ^ 2 < 1 →
    expect3DTypeI N M (lorenzDecoderXExact N M) x y z = x ∧
    expect3DTypeI N M (lorenzDecoderYExact N M) x y z = y ∧
    expect3DTypeI N M (lorenzDecoderZ N M) x y z = z ∧
    expect3DTypeI N M (lorenzDecoderXZExact N M) x y z = x * z ∧
    expect3DTypeI N M (lorenzDecoderXZClean N M) x y z = x * z ∧
    expect3DTypeI N M (lorenzDecoderXY N M) x y z = x * y ∧
    expect3DTypeI N M (lorenzDecoderXPrintedEq88 N M) x y z = x / Real.pi ∧
    expect3DTypeI N M (lorenzDecoderYPrintedEq88 N M) x y z = y / Real.pi ∧
    expect3DTypeI N M (lorenzDecoderXZPrintedEq88 N M) x y z =
      x * z / 2 + (3 * Real.pi / 8 - 3 / 4) * y) ∧
  (0 < expect3DTypeI 1000 60 (lorenzDecoderXZPrintedEq88 1000 60) 0 (1 / 2) 0) ∧
  (∀ sig rho bet : ℝ, 0 < sig → 0 < bet → 1 < rho →
    let c := Real.sqrt (bet * (rho - 1))
    lorenzF sig 0 0 = 0 ∧ lorenzG rho 0 0 0 = 0 ∧ lorenzH bet 0 0 0 = 0 ∧
    lorenzF sig c c = 0 ∧ lorenzG rho c c (rho - 1) = 0 ∧ lorenzH bet c c (rho - 1) = 0 ∧
    lorenzF sig (-c) (-c) = 0 ∧ lorenzG rho (-c) (-c) (rho - 1) = 0 ∧
      lorenzH bet (-c) (-c) (rho - 1) = 0 ∧
    (-sig) + (-1) + (-bet) = -(sig + 1 + bet)) ∧
  (∀ tauS sig rho bet x y z : ℝ, 0 < tauS → 0 < sig → 0 < bet →
    lorenzPrintedRateF tauS sig x y = 0 ∧
    lorenzPrintedRateG tauS rho x y z = 0 ∧
    lorenzPrintedRateH tauS bet x y z = 0 →
    (x = 0 ∧ y = 0 ∧ z = 0) ∨
      (2 * (sig + 1) / sig ≤ rho ∧
       y = ((sig + 1) / sig) * x ∧
       z = rho - 2 * (sig + 1) / sig)) ∧
  (∀ x y z : ℝ,
    lorenzPrintedRateF (1 / 20) 10 x y = 0 ∧
    lorenzPrintedRateG (1 / 20) 2 x y z = 0 ∧
    lorenzPrintedRateH (1 / 20) (8 / 3) x y z = 0 →
    x = 0 ∧ y = 0 ∧ z = 0)

theorem nonvacuous :
    ∃ (N M tauS mu sig rho bet : ℝ),
      0 < N ∧ 0 < M ∧ 0 < tauS ∧ 0 < mu ∧ 0 < sig ∧ 1 < rho ∧ 0 < bet ∧
      synapticKernelExact tauS 0 = 1 / tauS ∧
      integrator1Weight N M 1 1 * integrator1Weight N M (-1) 1 < 0 ∧
      vdpF mu 0 0 = 0 ∧ vdpG mu 0 = 0 ∧
      lorenzF sig 0 0 = 0 ∧ lorenzG rho 0 0 0 = 0 ∧ lorenzH bet 0 0 0 = 0 := by
  refine ⟨5000, 60, 1 / 20, 7 / 10, 10, 28, 8 / 3,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold synapticKernelExact; norm_num
  · unfold integrator1Weight integrator1Decoder
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [mul_pos (div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hsq)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5000) (by norm_num : (0 : ℝ) < 60)) hpi))
      (div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hsq)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5000) (by norm_num : (0 : ℝ) < 60)) hpi))]
  · unfold vdpF; norm_num
  · unfold vdpG; norm_num
  · unfold lorenzF; norm_num
  · unfold lorenzG; norm_num
  · unfold lorenzH; norm_num

end BioProblems.PrescribedMeanFieldSpikingNEF
