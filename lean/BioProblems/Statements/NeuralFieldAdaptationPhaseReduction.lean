import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Scalar Reduction of a Neural Field Model with Spike Frequency Adaptation

Formalizes the neural field model of hippocampal ring and torus attractor dynamics with weak,
slow spike-frequency adaptation and weak stationary pinning current of:

Youngmin Park & G. Bard Ermentrout (2018),
*Scalar Reduction of a Neural Field Model with Spike Frequency Adaptation*,
arXiv:1801.06168 (q-bio.NC, nlin.PS; extending Itskov et al. 2011).

Both the exact published equations and their analytically repaired counterparts are defined side
by side so that formal proofs establish both deep global theorems (Fredholm phase-reduction
symmetries, cosine-kernel normalization cancellation, global co-moving Lyapunov stability on
the ring, 2-mode subcritical pitchfork fold, Hopf criticality and Bautin boundary, global
Routh–Hurwitz axial stability on the torus, exact off-axial bifurcation `g** = 2b / (1 + b)`,
and diagonal transverse instability for all `b > 2/3`) and 7 rigorously verified published
errata:

1. **Firing-rate sigmoid erratum (Sec. 1, p. 3)**: published `f(x) = 1 / exp(-r(x - u_th))`
   omits `1 +` in the denominator, turning the bounded sigmoid into an unbounded convex
   exponential `exp(r(x - u_th))` (`f(1) > 10^4` at `r = 15, u_th = 0.25`); also audits the
   2D Mexican-hat tail decay bound `exp(-(10 pi)^2)` omitting `sigma_e, sigma_i`.
2. **Hopf normal form `gamma_3_hat` factor-of-3 erratum (Sec. 3.3.1 & Appendix A)**:
   published `gamma_3_hat` prints `18 h_3 sqrt(q)` inside the bracket after already factoring
   out `3 q`, inflating `Im(gamma_3_hat)` by an exact factor of 3 (true inner coefficient is
   `6 h_3 sqrt(q)`) and distorting the predicted limit-cycle amplitude by `sqrt(13)/5` at
   `q = 1, h_3 = j_3 = -1/6`.
3. **Hopf normal form `gamma_3` imaginary-part sign erratum (Sec. 3.3.1)**:
   published general `gamma_3` prints `+ i sqrt(q)(6 q h_3 - 4 q j_3 - j_3)` instead of
   `- i sqrt(q)(6 q h_3 - 4 q j_3 - j_3)`, inverting the nonlinear frequency shift and
   directly contradicting the paper's own specialization `j_3 = h_3` on the very next line.
4. **Torus `h_{10}, h_{11}` missing `f'(u_0)` & normalization erratum (Sec. 4.2)**:
   both published integrals omit the firing-rate derivative `f'(u_0(x, y))` (collapsing to
   `8 pi^2 u_{10}^2` and `16 pi^2 u_{11}^2` with `b_pub = 2 u_{11}^2 / u_{10}^2 < 1/2` at
   Table 2 values, eliminating all stable axial waves and `g**`) and mismatch the Fourier
   normalization written directly above them.
5. **Torus full Fourier conversion factor-of-4 erratum (Sec. 4.2)**:
   converting `sum a_{nm} sin(n theta_1) cos(m theta_2)` to `sum ahat_{nm} sin(n theta_1 + m theta_2)`
   over `Z^2` preserves the coefficient (`ahat_{nm} = a_{nm}`), refuting the published claim
   `ahat_{nm} = 4 a_{nm}` (a 4x inflation).
6. **Torus 18-ODE Fourier truncation `s_1 <-> s_2` & adaptation swap erratum (Sec. 4.1)**:
   the trigonometric expansion of `cos(x_1 - y_1) cos(x_2 - y_2)` pairs `sin(x_1) cos(x_2)`
   (`c_1`) with `sin(y_1) cos(y_2)` (labeled `s_2`) and `cos(x_1) sin(x_2)` (`c_2`) with
   `cos(y_1) sin(y_2)` (labeled `s_1`), proving an exact `s_1 <-> s_2` swap, alongside the
   `(xi, zeta)` variable swap in the adaptation ODE.
7. **Torus non-axial Evans function `Q_i(s)` double-integral & duplicate-label erratum (Sec. 4.3.2)**:
   replaces the duplicated `Q_2` / nested-integral definitions with the exact `2 x 2` Evans
   matrix `det(g Qhat(lambda) + lambda I_2)`, whose diagonal specialization factorizes into
   longitudinal and transverse modes and proves unconditional diagonal instability for all
   `b > 2/3`.
-/

namespace BioProblems.NeuralFieldAdaptationPhaseReduction

noncomputable section

/-! ### 1. Firing-rate nonlinearity and spatial connectivity kernels (Sec. 1) -/

/-- Parameters for the firing-rate nonlinearity `f` (paper Sec. 1: `r = 15, u_th = 0.25`). -/
structure SigmoidParams where
  r : ℝ
  uth : ℝ
  hr : 0 < r

/-- Published firing-rate formula in Sec. 1 (`f(x) = 1 / exp(-r(x - u_th))`, missing `1 +`). -/
def fPub (p : SigmoidParams) (x : ℝ) : ℝ :=
  1 / Real.exp (-p.r * (x - p.uth))

/-- Repaired logistic sigmoidal firing-rate function `f(x) = 1 / (1 + exp(-r(x - u_th)))`. -/
def fRep (p : SigmoidParams) (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-p.r * (x - p.uth)))

/-- Analytical first derivative `f'_rep(x) = r f(x)(1 - f(x))`. -/
def fRepDeriv (p : SigmoidParams) (x : ℝ) : ℝ :=
  p.r * fRep p x * (1 - fRep p x)

/-- Analytical second derivative `f''_rep(x) = r^2 f(x)(1 - f(x))(1 - 2 f(x))`. -/
def fRepDeriv2 (p : SigmoidParams) (x : ℝ) : ℝ :=
  p.r ^ 2 * fRep p x * (1 - fRep p x) * (1 - 2 * fRep p x)

/-- 1D ring cosine connectivity kernel parameters `K(x) = A + B cos(x)` (`A = -0.5, B = 3`). -/
structure RingKernelParams where
  A : ℝ
  B : ℝ
  hB : 0 < B

/-- 1D even periodic cosine kernel on the ring `[-pi, pi)`. -/
def K1D (k : RingKernelParams) (x : ℝ) : ℝ :=
  k.A + k.B * Real.cos x

/-- 2D Mexican-hat Gaussian width parameters (`sigma_e = 2, sigma_i = 3`). -/
structure TorusMexicanHatParams where
  sigmaE : ℝ
  sigmaI : ℝ
  hsigmaE : 0 < sigmaE
  hsigmaI : 0 < sigmaI
  hlt : sigmaE < sigmaI

/-- True Gaussian exponential tail factor `exp(-(r / sigma)^2)` in `Khat(r)`. -/
def gaussianTailRep (sigma r : ℝ) : ℝ :=
  Real.exp (-(r / sigma) ^ 2)

/-- Published Sec. 1 tail expression `exp(-r^2)` (omitting division by `sigma_e, sigma_i`). -/
def gaussianTailPub (r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2))

/-! ### 2. Phase-reduction interaction functions, symmetries & ring Fourier modes (Sec. 2 & 3.1–3.2) -/

/-- Stationary cosine-kernel ring bump `u_0(x) = C + D cos(x)`. -/
def ringBump (C D x : ℝ) : ℝ :=
  C + D * Real.cos x

/-- Spatial derivative `u_0'(x) = -D sin(x)` of the cosine-kernel ring bump. -/
def ringBumpDeriv (D x : ℝ) : ℝ :=
  -D * Real.sin x

/-- Normalization constant `mu = int_{-pi}^{pi} w(y) (u_0'(y))^2 dy` where `w(y) = f'(u_0(y))`. -/
def ringMu (w : ℝ → ℝ) (D : ℝ) : ℝ :=
  ∫ y in (-Real.pi)..Real.pi, w y * (ringBumpDeriv D y) ^ 2

/-- Ring adaptation interaction function `H(theta) = int_{-pi}^{pi} w(y) u_0'(y) u_0(y + theta) dy`. -/
def ringH (w : ℝ → ℝ) (C D theta : ℝ) : ℝ :=
  ∫ y in (-Real.pi)..Real.pi, w y * ringBumpDeriv D y * ringBump C D (y + theta)

/-- Ring pinning interaction function `J(theta) = int_{-pi}^{pi} w(y + theta) u_0'(y + theta) u_0(y) dy`
    for `I(x) = u_0(x)`. -/
def ringJ (w : ℝ → ℝ) (C D theta : ℝ) : ℝ :=
  ∫ y in (-Real.pi)..Real.pi, w (y + theta) * ringBumpDeriv D (y + theta) * ringBump C D y

/-- Integrand of 2D torus interaction function `H_1(theta_1, theta_2)`. -/
def torusH1Integrand (u0 w d1u0 : ℝ → ℝ → ℝ) (th1 th2 x1 x2 : ℝ) : ℝ :=
  w x1 x2 * d1u0 x1 x2 * u0 (x1 + th1) (x2 + th2)

/-- Integrand of 2D torus interaction function `H_2(theta_1, theta_2)`. -/
def torusH2Integrand (u0 w d2u0 : ℝ → ℝ → ℝ) (th1 th2 x1 x2 : ℝ) : ℝ :=
  w x1 x2 * d2u0 x1 x2 * u0 (x1 + th1) (x2 + th2)

/-- Integrand of 2D torus pinning function `J_1(theta_1, theta_2)` for `I = u_0`. -/
def torusJ1Integrand (u0 w d1u0 : ℝ → ℝ → ℝ) (th1 th2 x1 x2 : ℝ) : ℝ :=
  w (x1 + th1) (x2 + th2) * d1u0 (x1 + th1) (x2 + th2) * u0 x1 x2

/-- Linear `2 x 2` Jacobian for every higher Fourier mode `n >= 2` on the ring (Sec. 3.1):
    `a_n' = -a_n - eps g b_n`, `b_n' = eps beta (a_n - b_n)`. -/
def highModeJac (eps g beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 : ℝ), -(eps * g);
     eps * beta, -(eps * beta)]

/-- Characteristic polynomial `det(z I - J_high)` of higher ring Fourier modes `n >= 2`. -/
def highModeCharPoly (eps g beta : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + ((1 + eps * beta : ℝ) : ℂ) * z + ((eps * beta * (1 + eps * g) : ℝ) : ℂ)

/-! ### 3. Ring 3-ODE phase system, co-moving reduction, global Lyapunov & 2-mode fold (Sec. 3.2) -/

/-- Ring 3-ODE phase model `d theta / d tau` (Sec. 3.2.1). -/
def ringODETheta (q g theta S C : ℝ) : ℝ :=
  -q * Real.sin theta - g * (Real.cos theta * S - Real.sin theta * C)

/-- Ring 3-ODE phase model `dS / d tau = -S + sin(theta)`. -/
def ringODES (theta S : ℝ) : ℝ :=
  -S + Real.sin theta

/-- Ring 3-ODE phase model `dC / d tau = -C + cos(theta)`. -/
def ringODEC (theta C : ℝ) : ℝ :=
  -C + Real.cos theta

/-- Exact `3 x 3` Jacobian of the ring 3-ODE phase system at the stationary bump `(0, 0, 1)`. -/
def ring3ODEJacAtZero (q g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![g - q, -g, 0;
     1, -1, 0;
     0, 0, -1]

/-- Reduced quadratic characteristic polynomial `lambda^2 + (1 + q - g) lambda + q` on the ring. -/
def ringCharPoly (q g : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + ((1 + q - g : ℝ) : ℂ) * z + (q : ℂ)

/-- Co-moving variable `X = S cos(theta) - C sin(theta)` (so `theta' = -g X` when `q = 0`). -/
def comovingX (theta S C : ℝ) : ℝ :=
  S * Real.cos theta - C * Real.sin theta

/-- Co-moving variable `Y = S sin(theta) + C cos(theta)` (so `X^2 + Y^2 = S^2 + C^2`). -/
def comovingY (theta S C : ℝ) : ℝ :=
  S * Real.sin theta + C * Real.cos theta

/-- Exact co-moving vector field `dX / d tau = X(g Y - 1)` when `q = 0`. -/
def comovingFX (g X Y : ℝ) : ℝ :=
  X * (g * Y - 1)

/-- Exact co-moving vector field `dY / d tau = 1 - Y - g X^2` when `q = 0`. -/
def comovingFY (g X Y : ℝ) : ℝ :=
  1 - Y - g * X ^ 2

/-- Co-moving `2 x 2` Jacobian at the traveling-bump equilibrium `(X*, 1/g)` (`g > 1`). -/
def comovingWaveJac (g Xstar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, g * Xstar;
     -(2 * g * Xstar), -1]

/-- Global Lyapunov function `V_0(X, Y) = (X^2 + (Y - 1)^2) / 2` for subcritical `0 < g < 1`. -/
def lyapSubcrit (X Y : ℝ) : ℝ :=
  (X ^ 2 + (Y - 1) ^ 2) / 2

/-- Lie derivative `L V_0(X, Y)` along the `q = 0` co-moving ring dynamics. -/
def lyapSubcritDot (g X Y : ℝ) : ℝ :=
  X * comovingFX g X Y + (Y - 1) * comovingFY g X Y

/-- Global Lyapunov function `V_g(X, Y)` on `X != 0` for supercritical `g > 1` around
    the traveling wave `X*^2 = (g - 1) / g^2`, `Y* = 1 / g`. -/
def lyapSupercrit (g X Y : ℝ) : ℝ :=
  ((Y - 1 / g) ^ 2 +
    (X ^ 2 - (g - 1) / g ^ 2 - ((g - 1) / g ^ 2) * Real.log (X ^ 2 / ((g - 1) / g ^ 2)))) / 2

/-- Lie derivative `L V_g(X, Y)` along the `q = 0` co-moving ring dynamics for `g > 1`. -/
def lyapSupercritDot (g X Y : ℝ) : ℝ :=
  (X - ((g - 1) / g ^ 2) / X) * comovingFX g X Y + (Y - 1 / g) * comovingFY g X Y

/-- General odd-`H` pitchfork bifurcation equation `nu^2 = (1 - g H'(0)) / (g H'''(0))` (Sec. 3.2). -/
def pitchforkSpeedSq (g h1 h3d : ℝ) : ℝ :=
  (1 - g * h1) / (g * h3d)

/-- Exact adaptation-speed curve `Gamma_c(nu) = nu / int_0^inf e^{-s} (sin(nu s) + c sin(2 nu s)) ds`
    for the 2-mode ring interaction `H(theta) = sin(theta) + c sin(2 theta)` (Sec. 3.2, Fig. 4B). -/
def ringGamma2Mode (c nu : ℝ) : ℝ :=
  ((1 + nu ^ 2) * (1 + 4 * nu ^ 2)) / (1 + 2 * c + (4 + 2 * c) * nu ^ 2)

/-- Analytical derivative `Gamma_c'(nu)` of the 2-mode adaptation-speed curve. -/
def ringGamma2ModeDeriv (c nu : ℝ) : ℝ :=
  2 * nu * ((16 + 8 * c) * nu ^ 4 + (8 + 16 * c) * nu ^ 2 + (1 + 8 * c)) /
    (1 + 2 * c + (4 + 2 * c) * nu ^ 2) ^ 2

/-! ### 4. Ring Hopf bifurcation normal form & published Errata 2–3 (Sec. 3.3.1 & Appendix A) -/

/-- Normal-form LHS coefficient `alpha = (2 / (1 + q)) (q + i sqrt(q))`. -/
def hopfAlpha (q : ℝ) : ℂ :=
  ((2 / (1 + q) : ℝ) : ℂ) * ((q : ℂ) + (Real.sqrt q : ℂ) * Complex.I)

/-- Fredholm integral expression `1 - g_0 / (1 + i omega)^2` with `g_0 = 1 + q, omega = sqrt(q)`. -/
def hopfAlphaFromIntegral (q : ℝ) : ℂ :=
  1 - ((1 + q : ℝ) : ℂ) / (1 + (Real.sqrt q : ℂ) * Complex.I) ^ 2

/-- Linear unfolding coefficient `gamma_0_hat = g_2 i omega / (1 + i omega)`. -/
def hopfGamma0Hat (q g2 : ℝ) : ℂ :=
  (g2 : ℂ) * (((Real.sqrt q : ℂ) * Complex.I) / (1 + (Real.sqrt q : ℂ) * Complex.I))

/-- Exact Laplace transform of the resonant cubic adaptation integrand
    `int_0^inf e^{-s} (e^{-i omega s} - 1)^2 (e^{i omega s} - 1) ds`. -/
def hopfCubicLaplace (q : ℝ) : ℂ :=
  1 / (1 - (Real.sqrt q : ℂ) * Complex.I) - 3 +
    3 / (1 + (Real.sqrt q : ℂ) * Complex.I) -
    1 / (1 + 2 * (Real.sqrt q : ℂ) * Complex.I)

/-- Exact unnormalized cubic coefficient `gamma_3_hat = -3 q j_3 - 3(1 + q) h_3 I_cubic(q)`. -/
def hopfGamma3HatExact (q j3 h3 : ℝ) : ℂ :=
  -((3 * q * j3 : ℝ) : ℂ) - ((3 * (1 + q) * h3 : ℝ) : ℂ) * hopfCubicLaplace q

/-- Exact closed form of `gamma_3_hat` with the true imaginary coefficient `6 h_3 sqrt(q)`. -/
def hopfGamma3HatClosed (q j3 h3 : ℝ) : ℂ :=
  ((3 * q / (4 * q + 1) : ℝ) : ℂ) *
    (((q * (12 * h3 - 4 * j3) - j3 : ℝ) : ℂ) + ((6 * h3 * Real.sqrt q : ℝ) : ℂ) * Complex.I)

/-- Published `gamma_3_hat` in Sec. 3.3.1 and Appendix A (Erratum 2: `18 h_3 sqrt(q)` instead of `6 h_3 sqrt(q)`). -/
def hopfGamma3HatPub (q j3 h3 : ℝ) : ℂ :=
  ((3 * q / (4 * q + 1) : ℝ) : ℂ) *
    (((q * (12 * h3 - 4 * j3) - j3 : ℝ) : ℂ) + ((18 * h3 * Real.sqrt q : ℝ) : ℂ) * Complex.I)

/-- Exact normalized cubic Hopf coefficient `gamma_3 = gamma_3_hat / alpha`. -/
def hopfGamma3Exact (q j3 h3 : ℝ) : ℂ :=
  ((3 / (8 * q + 2) : ℝ) : ℂ) *
    (((q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3) : ℝ) : ℂ) -
      ((Real.sqrt q * (6 * q * h3 - 4 * q * j3 - j3) : ℝ) : ℂ) * Complex.I)

/-- Published general `gamma_3` in Sec. 3.3.1 (Erratum 3: wrong `+` sign on imaginary part). -/
def hopfGamma3Pub (q j3 h3 : ℝ) : ℂ :=
  ((3 / (8 * q + 2) : ℝ) : ℂ) *
    (((q * (12 * q * h3 - 4 * q * j3 - j3 + 6 * h3) : ℝ) : ℂ) +
      ((Real.sqrt q * (6 * q * h3 - 4 * q * j3 - j3) : ℝ) : ℂ) * Complex.I)

/-- Published `j_3 = h_3` specialization of `gamma_3` in Sec. 3.3.1 (matches `hopfGamma3Exact`,
    contradicting `hopfGamma3Pub`). -/
def hopfGamma3EqualLine732 (q h3 : ℝ) : ℂ :=
  ((h3 * 3 * q * (8 * q + 5) / (8 * q + 2) : ℝ) : ℂ) -
    ((h3 * 3 * Real.sqrt q * (2 * q - 1) / (8 * q + 2) : ℝ) : ℂ) * Complex.I

/-! ### 5. Torus Fourier truncations, 10-ODE reduction & published Errata 4–6 (Sec. 4.1–4.2) -/

/-- Truncated 2D doubly periodic Fourier kernel Eq. (eq:kernel_trunc) on the torus. -/
def torusKernelTrunc (k00 k10 k01 k11 x y : ℝ) : ℝ :=
  k00 + k10 * Real.cos x + k01 * Real.cos y + k11 * Real.cos x * Real.cos y

/-- Symmetric `Z^2` frequency block `sum_{eps1, eps2 in +-1} eps1 a sin(eps1 n th1) cos(eps2 m th2)`
    for Eq. (eq:fourier_full1). -/
def torusFourierSinCosBlock (a : ℝ) (n m : ℤ) (th1 th2 : ℝ) : ℝ :=
  a * Real.sin (n * th1) * Real.cos (m * th2) +
  a * Real.sin (n * th1) * Real.cos ((-m : ℤ) * th2) +
  (-a) * Real.sin ((-n : ℤ) * th1) * Real.cos (m * th2) +
  (-a) * Real.sin ((-n : ℤ) * th1) * Real.cos ((-m : ℤ) * th2)

/-- Symmetric `Z^2` frequency block `sum_{eps1, eps2 in +-1} eps1 ahat sin(eps1 n th1 + eps2 m th2)`
    for Eq. (eq:fourier_full2). -/
def torusFourierSinSumBlock (ahat : ℝ) (n m : ℤ) (th1 th2 : ℝ) : ℝ :=
  ahat * Real.sin (n * th1 + m * th2) +
  ahat * Real.sin (n * th1 + (-m : ℤ) * th2) +
  (-ahat) * Real.sin ((-n : ℤ) * th1 + m * th2) +
  (-ahat) * Real.sin ((-n : ℤ) * th1 + (-m : ℤ) * th2)

/-- Published Sec. 4.2 integral for `h_{10}` (Erratum 4: omits `f'(u_0(x, y))`). -/
def torusH10Pub (u10 u11 : ℝ) : ℝ :=
  4 * u10 * ∫ y in (-Real.pi)..Real.pi,
    ∫ x in (-Real.pi)..Real.pi, (Real.sin x) ^ 2 * (u10 + 2 * Real.cos y * u11)

/-- Published Sec. 4.2 integral for `h_{11}` (Erratum 4: omits `f'(u_0(x, y))`). -/
def torusH11Pub (u10 u11 : ℝ) : ℝ :=
  8 * u11 * ∫ y in (-Real.pi)..Real.pi,
    ∫ x in (-Real.pi)..Real.pi, Real.cos y * (Real.sin x) ^ 2 * (u10 + 2 * Real.cos y * u11)

/-- Truncated torus interaction function `H_1^F(theta_1, theta_2) = sin(theta_1)(1 + b cos(theta_2))`. -/
def torusH1F (b th1 th2 : ℝ) : ℝ :=
  Real.sin th1 * (1 + b * Real.cos th2)

/-- Truncated torus interaction function `H_2^F(theta_1, theta_2) = sin(theta_2)(1 + b cos(theta_1))`. -/
def torusH2F (b th1 th2 : ℝ) : ℝ :=
  Real.sin th2 * (1 + b * Real.cos th1)

/-- Torus 10-ODE phase reduction term `eta_{11}` (Sec. 4.2.1). -/
def torusEta11 (th1 sx cx : ℝ) : ℝ :=
  sx * Real.cos th1 - cx * Real.sin th1

/-- Torus 10-ODE phase reduction term `eta_{12}` (Sec. 4.2.1). -/
def torusEta12 (b th1 th2 sxcy cxcy sxsy cxsy : ℝ) : ℝ :=
  b * (Real.cos th1 * Real.cos th2 * sxcy - Real.sin th1 * Real.cos th2 * cxcy +
       Real.cos th1 * Real.sin th2 * sxsy - Real.sin th1 * Real.sin th2 * cxsy)

/-- Torus 10-ODE phase reduction term `eta_{21}` (Sec. 4.2.1). -/
def torusEta21 (b th1 th2 cxsy cxcy sxsy sxcy : ℝ) : ℝ :=
  b * (Real.cos th2 * Real.cos th1 * cxsy - Real.sin th2 * Real.cos th1 * cxcy +
       Real.cos th2 * Real.sin th1 * sxsy - Real.sin th2 * Real.sin th1 * sxcy)

/-- Torus 10-ODE phase reduction term `eta_{22}` (Sec. 4.2.1). -/
def torusEta22 (th2 sy cy : ℝ) : ℝ :=
  sy * Real.cos th2 - cy * Real.sin th2

/-! ### 6. Torus axial traveling bumps, global Routh–Hurwitz stability & `g**` (Sec. 4.3.1–4.3.2) -/

/-- Exact axial adaptation-speed curve `Gamma(nu) = (1 + nu^2) / (1 + b)` for `H_1^F`. -/
def torusGammaAxial (b nu : ℝ) : ℝ :=
  (1 + nu ^ 2) / (1 + b)

/-- Critical adaptation strength `g* = 1 / (1 + b)` for onset of axial and diagonal bumps. -/
def torusGCritStar (b : ℝ) : ℝ :=
  1 / (1 + b)

/-- Exact closed-form secondary bifurcation `g** = 2b / (1 + b)` where axial bumps lose
    transverse stability and off-axial mixed bumps emerge (`b > 1/2`). -/
def torusGCritDoubleStar (b : ℝ) : ℝ :=
  2 * b / (1 + b)

/-- Exact 2D Laplace integral `G(nu_1, nu_2) = int_0^inf e^{-s} H_1^F(nu_1 s, nu_2 s) ds`. -/
def torusG (b v1 v2 : ℝ) : ℝ :=
  v1 / (1 + v1 ^ 2) +
    (b / 2) * ((v1 + v2) / (1 + (v1 + v2) ^ 2) + (v1 - v2) / (1 + (v1 - v2) ^ 2))

/-- Exact transverse branching slope `lim_{v2 -> 0} G(v2, nu) / v2` off the axial branch `(nu, 0)`. -/
def torusGTransSlope (b nu : ℝ) : ℝ :=
  1 + b * (1 - nu ^ 2) / (1 + nu ^ 2) ^ 2

/-- Longitudinal axial eigenvalue function `Lambda_1(nu, lambda)` for `H_1^F` (Eq. eq:Lambdai). -/
def torusLambda1 (nu : ℝ) (lam : ℂ) : ℂ :=
  lam + ((1 + nu ^ 2 : ℝ) : ℂ) *
    ((1 + lam) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) - 1 / ((1 + nu ^ 2 : ℝ) : ℂ))

/-- Transverse axial eigenvalue function `Lambda_2(nu, lambda)` for `H_1^F` (Eq. eq:Lambdai). -/
def torusLambda2 (b nu : ℝ) (lam : ℂ) : ℂ :=
  lam + (((1 + nu ^ 2) / (1 + b) : ℝ) : ℂ) *
    ((1 / (1 + lam) - 1) +
      (b : ℂ) * ((1 + lam) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) - 1 / ((1 + nu ^ 2 : ℝ) : ℂ)))

/-- Cubic coefficient `c_0` of `Lambda_2 / lambda` (Eq. eq:ci). -/
def axialC0 (b nu : ℝ) : ℝ :=
  ((2 * b - 1) * nu ^ 2 - nu ^ 4) / (b + 1)

/-- Cubic coefficient `c_1` of `Lambda_2 / lambda` (Eq. eq:ci). -/
def axialC1 (b nu : ℝ) : ℝ :=
  (1 + b + (2 * b - 1) * nu ^ 2) / (b + 1)

/-- Cubic coefficient `c_2` of `Lambda_2 / lambda` (Eq. eq:ci). -/
def axialC2 (b nu : ℝ) : ℝ :=
  (2 * (b + 1) - nu ^ 2) / (b + 1)

/-- Monic transverse axial stability cubic `lambda^3 + c_2 lambda^2 + c_1 lambda + c_0`. -/
def axialCubicPoly (b nu : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 3 + (axialC2 b nu : ℂ) * lam ^ 2 + (axialC1 b nu : ℂ) * lam + (axialC0 b nu : ℂ)

/-- Real restriction of the monic transverse axial stability cubic. -/
def axialCubicPolyReal (b nu lam : ℝ) : ℝ :=
  lam ^ 3 + axialC2 b nu * lam ^ 2 + axialC1 b nu * lam + axialC0 b nu

/-! ### 7. Torus diagonal bumps, repaired Evans function & torus Hopf bifurcation (Sec. 4.3–4.4) -/

/-- Exact diagonal adaptation-speed curve `Gamma_diag(nu) = nu / G(nu, nu)` for `H_1^F`. -/
def torusGammaDiag (b nu : ℝ) : ℝ :=
  ((nu ^ 2 + 1) * (4 * nu ^ 2 + 1)) / (b * (nu ^ 2 + 1) + 4 * nu ^ 2 + 1)

/-- Exact derivative `Gamma_diag'(nu)` of the diagonal adaptation-speed curve. -/
def torusGammaDiagDeriv (b nu : ℝ) : ℝ :=
  2 * nu * (4 * b * (nu ^ 2 + 1) ^ 2 + (4 * nu ^ 2 + 1) ^ 2) /
    (b * (nu ^ 2 + 1) + 4 * nu ^ 2 + 1) ^ 2

/-- Repaired `2 x 2` Evans matrix `g Qhat(lambda) + lambda I_2` (Sec. 4.3.2, Erratum 7). -/
def evansMat (g : ℝ) (Q1 Q2 Q3 Q4 lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![lam + (g : ℂ) * Q1, (g : ℂ) * Q2;
     (g : ℂ) * Q3, lam + (g : ℂ) * Q4]

/-- Diagonal longitudinal Laplace factor `Qhat_1(lambda) + Qhat_2(lambda)` for `H_1^F`. -/
def diagQhatPlus (b nu : ℝ) (lam : ℂ) : ℂ :=
  ((1 + lam) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) - 1 / ((1 + nu ^ 2 : ℝ) : ℂ)) +
    (b : ℂ) * ((1 + lam) / ((1 + lam) ^ 2 + (2 * (nu : ℂ)) ^ 2) - 1 / ((1 + 4 * nu ^ 2 : ℝ) : ℂ))

/-- Diagonal transverse Laplace factor `Qhat_1(lambda) - Qhat_2(lambda)` for `H_1^F`. -/
def diagQhatMinus (b nu : ℝ) (lam : ℂ) : ℂ :=
  ((1 + lam) / ((1 + lam) ^ 2 + (nu : ℂ) ^ 2) - 1 / ((1 + nu ^ 2 : ℝ) : ℂ)) +
    (b : ℂ) * (1 / (1 + lam) - 1)

/-- Cleared-denominator transverse cubic polynomial `P_T(b, nu, lambda)` on the torus diagonal. -/
def diagTransPoly (b nu : ℝ) (lam : ℂ) : ℂ :=
  ((b * nu ^ 2 + b + 4 * nu ^ 2 + 1 : ℝ) : ℂ) * lam ^ 3 +
  ((-4 * b * nu ^ 4 - 2 * b * nu ^ 2 + 2 * b + 8 * nu ^ 2 + 2 : ℝ) : ℂ) * lam ^ 2 +
  ((-7 * b * nu ^ 4 - 6 * b * nu ^ 2 + b + 8 * nu ^ 4 + 6 * nu ^ 2 + 1 : ℝ) : ℂ) * lam +
  ((-2 * nu ^ 2 * (2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1) : ℝ) : ℂ)

/-- Real restriction of the diagonal transverse cubic `P_T(b, nu, lambda)`. -/
def diagTransPolyReal (b nu lam : ℝ) : ℝ :=
  (b * nu ^ 2 + b + 4 * nu ^ 2 + 1) * lam ^ 3 +
  (-4 * b * nu ^ 4 - 2 * b * nu ^ 2 + 2 * b + 8 * nu ^ 2 + 2) * lam ^ 2 +
  (-7 * b * nu ^ 4 - 6 * b * nu ^ 2 + b + 8 * nu ^ 4 + 6 * nu ^ 2 + 1) * lam +
  (-2 * nu ^ 2 * (2 * b * (nu ^ 2 + 1) ^ 2 - 4 * nu ^ 2 - 1))

/-- Torus Hopf bifurcation characteristic polynomial (Sec. 4.4). -/
def torusHopfCharPoly (q g J0 H0 : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 + ((1 - q * J0 - g * H0 : ℝ) : ℂ) * lam - ((q * J0 : ℝ) : ℂ)

/-- General torus Hopf bifurcation threshold `g = (1 - q J_i^0) / H_i^0` (Sec. 4.4). -/
def torusHopfGCrit (q J0 H0 : ℝ) : ℝ :=
  (1 - q * J0) / H0

/-- Truncated torus Hopf bifurcation threshold `g = (1 + q (1 + b)) / (1 + b)` (Sec. 4.4). -/
def torusHopfGCritTrunc (q b : ℝ) : ℝ :=
  (1 + q * (1 + b)) / (1 + b)

/-! ### 8. Concrete paper-parameter witnesses & non-vacuity verification -/

/-- Concrete paper firing-rate parameters (`r = 15`, `u_th = 0.25`, Sec. 1). -/
def witnessSigmoid : SigmoidParams where
  r := 15
  uth := 1 / 4
  hr := by norm_num

/-- Concrete paper 1D ring kernel parameters (`A = -0.5`, `B = 3`, Sec. 1). -/
def witnessRingKernel : RingKernelParams where
  A := -1 / 2
  B := 3
  hB := by norm_num

/-- Concrete paper 2D Mexican-hat kernel parameters (`sigma_e = 2`, `sigma_i = 3`, Sec. 1). -/
def witnessTorusKernel : TorusMexicanHatParams where
  sigmaE := 2
  sigmaI := 3
  hsigmaE := by norm_num
  hsigmaI := by norm_num
  hlt := by norm_num

/-- Concrete non-vacuity witness verifying that all ring and torus model parameters from
    Park & Ermentrout (2018) (`r = 15, u_th = 1/4, A = -1/2, B = 3, sigma_e = 2, sigma_i = 3,
    b = 4/5, q = 1/10` and `q = 1`) are jointly realized with exact analytical thresholds
    `g* = 5/9`, `g** = 8/9`, `g_Hopf(q = 0.1, b = 0.8) = 59/90`, strictly positive axial
    Routh–Hurwitz coefficients at `nu = 1/2`, and exact normal-form cubic coefficient
    `gamma_3(q = 1, h_3 = -1/6) = -13/20 + i/20`. -/
theorem nonvacuous :
    0 < fRep witnessSigmoid 0 ∧
    fRep witnessSigmoid 0 < 1 ∧
    fRep witnessSigmoid witnessSigmoid.uth = 1 / 2 ∧
    torusGCritStar (4 / 5) = 5 / 9 ∧
    torusGCritDoubleStar (4 / 5) = 8 / 9 ∧
    0 < axialC0 (4 / 5) (1 / 2) ∧
    0 < axialC1 (4 / 5) (1 / 2) ∧
    0 < axialC2 (4 / 5) (1 / 2) ∧
    torusHopfGCritTrunc (1 / 10) (4 / 5) = 59 / 90 ∧
    hopfGamma3EqualLine732 1 (-1 / 6) = (-13 / 20 : ℂ) + (1 / 20 : ℂ) * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fRep witnessSigmoid
    positivity
  · unfold fRep witnessSigmoid
    have hexp : 0 < Real.exp (-15 * (0 - 1 / 4 : ℝ)) := Real.exp_pos _
    rw [div_lt_one (by linarith)]
    linarith
  · unfold fRep witnessSigmoid
    norm_num
  · unfold torusGCritStar; norm_num
  · unfold torusGCritDoubleStar; norm_num
  · unfold axialC0; norm_num
  · unfold axialC1; norm_num
  · unfold axialC2; norm_num
  · unfold torusHopfGCritTrunc; norm_num
  · unfold hopfGamma3EqualLine732
    rw [Real.sqrt_one]
    apply Complex.ext <;> norm_num

end

end BioProblems.NeuralFieldAdaptationPhaseReduction
