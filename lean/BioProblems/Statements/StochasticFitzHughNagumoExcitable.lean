import Mathlib

/-!
# The Stochastic FitzHugh-Nagumo Neuron Model in the Excitable Regime Embeds a Leaky Integrate-and-Fire Model

Formal specification for Marius E. Yamakou, Tat Dat Tran, Luu Hoang Duc, and Jürgen Jost (2019),
*Journal of Mathematical Biology* 79:509-532
(DOI:10.1007/s00285-019-01366-z, PMC6647150, PMID:31049662).

Encodes five core mathematical pillars of the paper together with verbatim audits of six
published mathematical/typographical errata:
1. Deterministic FitzHugh-Nagumo critical manifold `C_0` (Eqs. `(2.1)-(2.2)`), fold knees and
   branch stability, depressed-cubic equilibrium and Cardano uniqueness for `Delta > 0`
   (Eqs. `(2.3)-(2.4)`), Jacobian focus eigenvalues `-mu ± i nu`, rational parameter enclosures
   for `(I, alpha, beta, eps) = (0.265, 0.7, 0.75, 0.08)`, and verbatim audit of **Erratum 1**
   (Appendix Proof of Theorem 3.2 printed eigenvalues `-0.0730077 ± 0.31615 i` vs exact
   `-0.0312496 ± 0.281378 i`).
2. Global weak dissipativity of the FHN drift and global Lipschitz diffusion (Eqs. `(3.3)-(3.5)`),
   Wiener shift group property (Eq. `(3.6)`), additive-noise Lyapunov ODE comparison
   (Eqs. `(5.1)-(5.2)`), multiplicative-noise random differential equation (Eq. `(5.5)`) with
   corrected quadratic barrier and temperedness bound, and verbatim audits of **Errata 2-4**
   (Appendix Proof of Theorem 3.1: multiplicative completing-the-square `+ 6` sign error and
   additive `||Y_t|| <= R_t` missing square; missing factor of `2` in `d/dt ||Y_t||^2` breaking
   printed Eq. `(5.6)` for `sigma_0 z > (7/4) eps beta`; Birkhoff limit `(1/t) int_t^0` sign flip).
3. Exact cubic Taylor remainder and `gamma(r) = r^2 / 3 + |v_e| r` bound (Eq. `(3.8)`),
   normal-form similarity `Q^{-1} M Q = A` (Eqs. `(4.2)`, `(5.7)-(5.9)`), rigorous integrating-
   factor proof of Theorem 3.2's additive-noise linearization bound (Eq. `(3.10)`), and verbatim
   audit of **Erratum 5** (Appendix Proof of Theorem 3.2 multiplicative Stratonovich-to-Ito matrix
   `(1/2) B_1^T B_1` vs exact `(1/2) B_1^2 = (1/2) sigma_0 B_1`, together with the exact
   sum-of-squares rescue inequality `<z, B_1^2 z> + ||B_1 z||^2 <= 2 sigma_0^2 (1 + k^2) ||z||^2`).
4. Embedded 1D radial Ornstein-Uhlenbeck LIF reduction (Eqs. `(4.1)-(4.4)`): exact noise-strength
   cancellation `||h_e||^2 = (-m_12 / (nu^2 m_21)) sigma_0^2`, rotation ODE and exact period-
   averaging equivalence between Eqs. `(4.4)` and `(4.3)`, Rayleigh stationary Fokker-Planck
   density and second moment `sigma^2 / mu`, exact multivariate Ito generator for polar
   `(R, theta)`, and verbatim audit of **Erratum 6** (Section 4 `d theta_t` omitting the
   tangential Ito drift `-(<h_e, theta> / R^2)(h_e - <h_e, theta> theta)`, proving sphere
   invariance and exact zero period average).
5. Sigmoidal conditional firing probability and coordinate invariance (Eqs. `(4.5)-(4.6)`),
   logistic derivative and zero-noise step-function limit, conditional hazard rate (Eq. `(4.7)`),
   pathwise survival-analysis FTC identity and universal mean-ISI lower bound `>= 2 pi / nu`
   (Eq. `(4.8)`), trapezoidal quadrature bounds, and Table 1 / Eq. `(4.4)` scaling enclosure.
-/

namespace BioProblems.StochasticFitzHughNagumoExcitable

/-! ## 1. Deterministic FHN model, critical manifold, Cardano root, and Jacobian -/

/-- Fast membrane-potential drift `f(v, w) = v - v^3 / 3 - w + I` (Eq. `(2.1)`). -/
noncomputable def fhnDriftV (I v w : ℝ) : ℝ :=
  v - v ^ 3 / 3 - w + I

/-- Slow recovery-current drift `g(v, w) = eps * (v + alpha - beta * w)` (Eq. `(2.1)`). -/
def fhnDriftW (eps alpha beta v w : ℝ) : ℝ :=
  eps * (v + alpha - beta * w)

/-- Deterministic critical manifold (`v`-nullcline) `w = v - v^3 / 3 + I` (Eq. `(2.2)`). -/
noncomputable def criticalManifold (I v : ℝ) : ℝ :=
  v - v ^ 3 / 3 + I

/-- Depressed-cubic linear coefficient `p = 3 * (1 / beta - 1)` (Sec. 2). -/
noncomputable def cubicP (beta : ℝ) : ℝ :=
  3 * (1 / beta - 1)

/-- Depressed-cubic constant coefficient `q = 3 * (alpha / beta - I)` (Sec. 2). -/
noncomputable def cubicQ (I alpha beta : ℝ) : ℝ :=
  3 * (alpha / beta - I)

/-- Cardano discriminant `Delta = (1 / beta - 1)^3 + (9 / 4) * (alpha / beta - I)^2` (Sec. 2). -/
noncomputable def cardanoDiscriminant (I alpha beta : ℝ) : ℝ :=
  (1 / beta - 1) ^ 3 + (9 / 4 : ℝ) * (alpha / beta - I) ^ 2

/-- Real signed cube root `cbrt(x)` on `ℝ`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- Cardano formula for the equilibrium membrane potential `v_e` (Eq. `(2.4)`). -/
noncomputable def cardanoRootV (I alpha beta : ℝ) : ℝ :=
  let q := cubicQ I alpha beta
  let d := cardanoDiscriminant I alpha beta
  realCbrt (-q / 2 - Real.sqrt d) + realCbrt (-q / 2 + Real.sqrt d)

/-- Equilibrium recovery variable `w_e = (v_e + alpha) / beta` (Eq. `(2.4)`). -/
noncomputable def cardanoRootW (I alpha beta : ℝ) : ℝ :=
  (cardanoRootV I alpha beta + alpha) / beta

/-- Jacobian trace `tr(DF(v_e, w_e)) = 1 - v_e^2 - eps * beta`. -/
def fhnJacTrace (eps beta ve : ℝ) : ℝ :=
  1 - ve ^ 2 - eps * beta

/-- Jacobian determinant `det(DF(v_e, w_e)) = eps * (1 - beta * (1 - v_e^2))`. -/
def fhnJacDet (eps beta ve : ℝ) : ℝ :=
  eps * (1 - beta * (1 - ve ^ 2))

/-- Complex-focus discriminant `4 * eps - (1 - v_e^2 + eps * beta)^2`. -/
def fhnJacDisc (eps beta ve : ℝ) : ℝ :=
  4 * eps - (1 - ve ^ 2 + eps * beta) ^ 2

/-- Linearized decay rate `mu = -(1/2) * (1 - v_e^2 - eps * beta)` (Sec. 2). -/
noncomputable def focusMu (eps beta ve : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 - ve ^ 2 - eps * beta)

/-- Linearized angular frequency `nu = (1/2) * sqrt(4 * eps - (1 - v_e^2 + eps * beta)^2)` (Sec. 2). -/
noncomputable def focusNu (eps beta ve : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (fhnJacDisc eps beta ve)

/-! ## 2. Weak dissipativity, Wiener shift, and Theorem 3.1 pullback barriers -/

/-- Weak-dissipativity additive constant `a` (Eq. `(3.4)`). -/
noncomputable def dissA (eps beta : ℝ) : ℝ :=
  3 * (1 + eps * beta / 2 + (1 - eps) ^ 2 / (2 * eps * beta)) ^ 2

/-- Weak-dissipativity contraction rate `b = eps * beta / 2` (Eq. `(3.4)`). -/
noncomputable def dissB (eps beta : ℝ) : ℝ :=
  eps * beta / 2

/-- Canonical Wiener shift `(theta_t m)(u) = m(t + u) - m(t)` (Eq. `(3.6)`). -/
def wienerShift (t : ℝ) (m : ℝ → ℝ) : ℝ → ℝ :=
  fun u => m (t + u) - m t

/-- Multiplicative-noise transformed RDE first component `G_1(z, v, wbar)` (Eq. `(5.5)`). -/
noncomputable def multRdeV (I sig0 z v wb : ℝ) : ℝ :=
  v - v ^ 3 / 3 - Real.exp (sig0 * z) * wb + I

/-- Multiplicative-noise transformed RDE second component `G_2(z, v, wbar)` (Eq. `(5.5)`). -/
noncomputable def multRdeW (eps alpha beta sig0 z v wb : ℝ) : ℝ :=
  Real.exp (-(sig0 * z)) * eps * v + (sig0 * z - eps * beta) * wb +
    eps * alpha * Real.exp (-(sig0 * z))

/-- Intermediate quadratic coefficient `c(z)` in the multiplicative-noise proof of Theorem 3.1. -/
noncomputable def multCoeffC (eps beta sig0 z : ℝ) : ℝ :=
  1 + (eps * Real.exp (-(sig0 * z)) - Real.exp (sig0 * z)) ^ 2 / (2 * eps * beta) -
    sig0 * z + eps * beta / 2

/-- Printed forcing `p_printed(z)` in Appendix Proof of Theorem 3.1 (Eq. `(5.6)`, missing factor `2`). -/
noncomputable def multBarrierPrintedP (I eps alpha beta sig0 z : ℝ) : ℝ :=
  3 * (multCoeffC eps beta sig0 z) ^ 2 +
    (4 / (eps * beta)) * (I ^ 2 + eps ^ 2 * alpha ^ 2 * Real.exp (-(2 * sig0 * z)))

/-- Printed damping coefficient `q_printed(z) = sigma_0 z - eps beta / 4` (missing factor `2`). -/
noncomputable def multBarrierPrintedQ (eps beta sig0 z : ℝ) : ℝ :=
  sig0 * z - eps * beta / 4

/-- Corrected forcing `p_corr(z)` retaining the factor of `2` in `d/dt ||Y_t||^2`. -/
noncomputable def multBarrierCorrP (I eps alpha beta sig0 z : ℝ) : ℝ :=
  6 * (multCoeffC eps beta sig0 z) ^ 2 +
    (2 / (eps * beta)) * (I ^ 2 + eps ^ 2 * alpha ^ 2 * Real.exp (-(2 * sig0 * z)))

/-- Corrected damping coefficient `q_corr(z) = 2 sigma_0 z - eps beta / 2`. -/
noncomputable def multBarrierCorrQ (eps beta sig0 z : ℝ) : ℝ :=
  2 * sig0 * z - eps * beta / 2

/-! ## 3. Normal form, Taylor remainder, similarity transform, and Theorem 3.2 -/

/-- Exact cubic Taylor remainder first component `Fbar_1(v - v_e) = -(1/3) (v + 2 v_e) (v - v_e)^2`. -/
noncomputable def taylorRemV (ve v : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * (v + 2 * ve) * (v - ve) ^ 2

/-- Nonlinear remainder modulus `gamma(r) = r^2 / 3 + |v_e| r` (Sec. 3.2). -/
noncomputable def gammaBound (ve r : ℝ) : ℝ :=
  r ^ 2 / 3 + |ve| * r

/-- Similarity matrix `Q = [[-nu, m11 + mu], [0, m21]]` (Sec. 4, Appendix Proof of Thm. 3.2). -/
def matQ (m11 m21 mu nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-nu, m11 + mu; 0, m21]

/-- Explicit inverse `Q^{-1} = [[-1/nu, (m11 + mu)/(nu m21)], [0, 1/m21]]`. -/
noncomputable def matQInv (m11 m21 mu nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / nu, (m11 + mu) / (nu * m21); 0, 1 / m21]

/-- Normal-form focus matrix `A = [[-mu, nu], [-nu, -mu]]` (Eq. `(4.2)`). -/
def normalFormA (mu nu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-mu, nu; -nu, -mu]

/-- Multiplicative-noise channel matrix `B = [[0, 0], [0, sigma_0]]` (Eq. `(3.2)`). -/
def matB (sig0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, sig0]

/-- Transformed noise matrix `B_1 = Q^{-1} B Q = sigma_0 * [[0, k], [0, 1]]` with `k = (m11+mu)/nu`. -/
def matB1 (sig0 k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, sig0 * k; 0, sig0]

/-! ## 4. Embedded radial Ornstein-Uhlenbeck LIF and polar Ito generator -/

/-- Transformed noise vector `h_e = Q^{-1} (0, sigma_0)^T` (Sec. 4). -/
noncomputable def noiseVecH (m11 m21 mu nu sig0 : ℝ) : ℝ × ℝ :=
  (sig0 * (m11 + mu) / (nu * m21), sig0 / m21)

/-- Planar rotation matrix `Rot_s = [[cos s, -sin s], [sin s, cos s]]` (Sec. 4). -/
noncomputable def rotMat (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos s, -Real.sin s; Real.sin s, Real.cos s]

/-- Fast-angle unit vector approximation `theta(t) = (sin(nu t), cos(nu t))` (Sec. 4). -/
noncomputable def fastAngle (nu t : ℝ) : ℝ × ℝ :=
  (Real.sin (nu * t), Real.cos (nu * t))

/-- Rayleigh stationary density `p(r) = (2 mu / sigma^2) r exp(-mu r^2 / sigma^2)` of Eq. `(4.3)`. -/
noncomputable def rayleighDensity (mu sig r : ℝ) : ℝ :=
  (2 * mu / sig ^ 2) * r * Real.exp (-(mu * r ^ 2 / sig ^ 2))

/-- Exact polar radial Ito drift `(||h||^2 - <h, theta>^2) / (2 R) - mu R` (Sec. 4). -/
noncomputable def polarRadialDrift (mu h1 h2 r th1 th2 : ℝ) : ℝ :=
  ((h1 ^ 2 + h2 ^ 2) - (h1 * th1 + h2 * th2) ^ 2) / (2 * r) - mu * r

/-- Printed Section 4 polar angular drift `(A + mu I) theta - ((||h||^2 - <h, theta>^2)/(2 R^2)) theta`. -/
noncomputable def polarAngleDriftPrinted (nu h1 h2 r th1 th2 : ℝ) : ℝ × ℝ :=
  let c := ((h1 ^ 2 + h2 ^ 2) - (h1 * th1 + h2 * th2) ^ 2) / (2 * r ^ 2)
  (nu * th2 - c * th1, -nu * th1 - c * th2)

/-- Omitted tangential Ito drift `-(<h, theta> / R^2) (h - <h, theta> theta)` in `d theta_t`. -/
noncomputable def polarAngleMissingDrift (h1 h2 r th1 th2 : ℝ) : ℝ × ℝ :=
  let hd := h1 * th1 + h2 * th2
  (-(hd / r ^ 2) * (h1 - hd * th1), -(hd / r ^ 2) * (h2 - hd * th2))

/-- Exact polar angular Ito drift `polarAngleDriftPrinted + polarAngleMissingDrift`. -/
noncomputable def polarAngleDriftExact (nu h1 h2 r th1 th2 : ℝ) : ℝ × ℝ :=
  let p := polarAngleDriftPrinted nu h1 h2 r th1 th2
  let m := polarAngleMissingDrift h1 h2 r th1 th2
  (p.1 + m.1, p.2 + m.2)

/-- Polar angular diffusion vector `(1 / R) (h - <h, theta> theta)` (Sec. 4). -/
noncomputable def polarAngleDiff (h1 h2 r th1 th2 : ℝ) : ℝ × ℝ :=
  let hd := h1 * th1 + h2 * th2
  ((h1 - hd * th1) / r, (h2 - hd * th2) / r)

/-! ## 5. Sigmoidal firing probability, hazard rate, survival density, and quadrature -/

/-- Sigmoidal conditional firing probability `p(l) = 1 / (1 + exp((a - l) / b))` (Eqs. `(4.5)-(4.6)`). -/
noncomputable def sigmoidProb (a b l : ℝ) : ℝ :=
  1 / (1 + Real.exp ((a - l) / b))

/-- Conditional firing hazard rate `alpha(r) = (nu / (2 pi)) * p(r)` (Eq. `(4.7)`). -/
noncomputable def hazardRate (nu aStar bStar r : ℝ) : ℝ :=
  (nu / (2 * Real.pi)) * sigmoidProb aStar bStar r

/-- Pathwise survival function `S_h(t) = exp(-int_0^t h(s) ds)` (Eq. `(4.8)`). -/
noncomputable def survivalFn (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, h s))

/-- Pathwise first-firing density `g_h(t) = h(t) * exp(-int_0^t h(s) ds)` (Eq. `(4.8)`). -/
noncomputable def firingDensity (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  h t * survivalFn h t

/-- Trapezoidal hazard-integral approximation `(t / n) sum_{i=0}^{n-1} (a(i+1) + a(i)) / 2` (Sec. 4.2). -/
noncomputable def trapezoidSum (n : ℕ) (t : ℝ) (a : ℕ → ℝ) : ℝ :=
  (t / (n : ℝ)) * ∑ i ∈ Finset.range n, (a (i + 1) + a i) / 2

/-! ## The 5 Formal Statements -/

/-- Statement 1: Deterministic FHN critical manifold and fold stability (Eqs. `(2.1)-(2.2)`),
    depressed-cubic equilibrium and Cardano existence/uniqueness for all `Delta > 0`
    (Eqs. `(2.3)-(2.4)`), Jacobian focus eigenvalue identities, rigorous rational enclosures
    at the paper's excitable parameter set `(I, alpha, beta, eps) = (0.265, 0.7, 0.75, 0.08)`,
    and verbatim refutation of **Erratum 1** (Appendix Proof of Theorem 3.2 printed eigenvalues
    `-0.0730077 ± 0.31615 i` contradicting exact `-0.0312496 ± 0.281378 i`). -/
def StatementDeterministicFHNExcitableGeometryAndEigenvalues : Prop :=
  (∀ I v w : ℝ,
    fhnDriftV I v (criticalManifold I v) = 0 ∧
    HasDerivAt (fun x => fhnDriftV I x w) (1 - v ^ 2) v ∧
    (1 - v ^ 2 < 0 ↔ 1 < |v|) ∧
    (0 < 1 - v ^ 2 ↔ |v| < 1) ∧
    criticalManifold I (-1) = I - 2 / 3 ∧
    criticalManifold I 1 = I + 2 / 3) ∧
  (∀ I alpha beta eps v w : ℝ, beta ≠ 0 → eps ≠ 0 →
    ((fhnDriftV I v w = 0 ∧ fhnDriftW eps alpha beta v w = 0) ↔
      (w = (v + alpha) / beta ∧ v ^ 3 + cubicP beta * v + cubicQ I alpha beta = 0))) ∧
  (∀ I alpha beta : ℝ, beta ≠ 0 →
    cardanoDiscriminant I alpha beta =
      (cubicP beta / 3) ^ 3 + (cubicQ I alpha beta / 2) ^ 2 ∧
    (0 < cardanoDiscriminant I alpha beta →
      let ve := cardanoRootV I alpha beta
      let we := cardanoRootW I alpha beta
      (∀ eps : ℝ, fhnDriftV I ve we = 0 ∧ fhnDriftW eps alpha beta ve we = 0) ∧
      (∀ v : ℝ, v ^ 3 + cubicP beta * v + cubicQ I alpha beta = 0 → v = ve))) ∧
  (∀ eps beta ve : ℝ,
    4 * fhnJacDet eps beta ve - (fhnJacTrace eps beta ve) ^ 2 = fhnJacDisc eps beta ve ∧
    (0 < fhnJacDisc eps beta ve →
      let mu := focusMu eps beta ve
      let nu := focusNu eps beta ve
      0 < nu ∧
      fhnJacTrace eps beta ve = -(2 * mu) ∧
      fhnJacDet eps beta ve = mu ^ 2 + nu ^ 2 ∧
      (((-mu : ℂ) + (nu : ℂ) * Complex.I) ^ 2 -
          (fhnJacTrace eps beta ve : ℂ) * ((-mu : ℂ) + (nu : ℂ) * Complex.I) +
          (fhnJacDet eps beta ve : ℂ) = 0))) ∧
  (let I0 : ℝ := 53 / 200
   let al0 : ℝ := 7 / 10
   let be0 : ℝ := 3 / 4
   let ep0 : ℝ := 2 / 25
   let ve := cardanoRootV I0 al0 be0
   let we := cardanoRootW I0 al0 be0
   let mu := focusMu ep0 be0 ve
   let nu := focusNu ep0 be0 ve
   cubicP be0 = 1 ∧
   cubicQ I0 al0 be0 = 401 / 200 ∧
   1 < cardanoDiscriminant I0 al0 be0 ∧
   -(100125 / 100000 : ℝ) < ve ∧ ve < -(1001248 / 1000000 : ℝ) ∧
   -(401667 / 1000000 : ℝ) < we ∧ we < -(401664 / 1000000 : ℝ) ∧
   (3124 / 100000 : ℝ) < mu ∧ mu < (3126 / 100000 : ℝ) ∧
   (2813 / 10000 : ℝ) < nu ∧ nu < (2815 / 10000 : ℝ) ∧
   mu / nu < 112 / 1000 ∧
   (2 * mu < (730077 / 10000000 : ℝ) ∧
    nu < (31615 / 100000 : ℝ) ∧
    fhnJacDet ep0 be0 ve < (1 / 10 : ℝ) ∧
    (1 / 10 : ℝ) < (730077 / 10000000 : ℝ) ^ 2 + (31615 / 100000 : ℝ) ^ 2))

/-- Statement 2: Global weak dissipativity (Eqs. `(3.3)-(3.4)`) and global Lipschitz diffusion
    (Eq. `(3.5)`), Wiener shift group property (Eq. `(3.6)`), additive-noise Lyapunov comparison
    ODE (Eqs. `(5.1)-(5.2)`), multiplicative-noise RDE (Eq. `(5.5)`) corrected quadratic barrier
    and temperedness bound, and verbatim audits of **Errata 2-4** (Appendix Proof of Theorem 3.1:
    completing-the-square `+ 6` sign error and additive `||Y_t|| <= R_t` typo; missing factor
    of `2` in `d/dt ||Y_t||^2` violating Eq. `(5.6)` for `sigma_0 z > (7/4) eps beta`; and
    Birkhoff ergodic limit `(1/t) int_t^0` sign flip for `t < 0`). -/
def StatementWeakDissipativityPullbackBarrierAndThm31Errata : Prop :=
  (∀ I eps alpha beta v1 w1 v2 w2 : ℝ, 0 < eps → 0 < beta →
    (v1 - v2) * (fhnDriftV I v1 w1 - fhnDriftV I v2 w2) +
      (w1 - w2) * (fhnDriftW eps alpha beta v1 w1 - fhnDriftW eps alpha beta v2 w2) ≤
      dissA eps beta - dissB eps beta * ((v1 - v2) ^ 2 + (w1 - w2) ^ 2)) ∧
  (∀ sig0 v1 w1 v2 w2 : ℝ,
    (sig0 * w1 - sig0 * w2) ^ 2 ≤ sig0 ^ 2 * ((v1 - v2) ^ 2 + (w1 - w2) ^ 2)) ∧
  (∀ (m : ℝ → ℝ) (t s : ℝ),
    wienerShift t (wienerShift s m) = wienerShift (t + s) m ∧
    (m 0 = 0 → wienerShift 0 m = m)) ∧
  (∀ I eps alpha beta y1 y2 e1 e2 : ℝ, 0 < eps → 0 < beta →
    2 * (y1 * (fhnDriftV I (y1 + e1) (y2 + e2) + e1) +
        y2 * (fhnDriftW eps alpha beta (y1 + e1) (y2 + e2) + e2)) ≤
      2 * dissA eps beta +
        ((fhnDriftV I e1 e2 + e1) ^ 2 + (fhnDriftW eps alpha beta e1 e2 + e2) ^ 2) /
          dissB eps beta -
        dissB eps beta * (y1 ^ 2 + y2 ^ 2)) ∧
  (∀ (u R phi : ℝ → ℝ) (b T : ℝ), 0 ≤ T → u 0 ≤ R 0 →
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ u' R' : ℝ, HasDerivAt u u' t ∧ HasDerivAt R R' t ∧
        u' ≤ phi t - b * u t ∧ R' = phi t - b * R t) →
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ R t) ∧
  (∃ y0 R0 : ℝ, 0 < y0 ∧ y0 ^ 2 ≤ R0 ∧ R0 < y0) ∧
  (∀ I eps alpha beta sig0 z v1 w1 v2 w2 : ℝ, 0 < eps → 0 < beta →
    (v1 - v2) * (multRdeV I sig0 z v1 w1 - multRdeV I sig0 z v2 w2) +
      (w1 - w2) * (multRdeW eps alpha beta sig0 z v1 w1 - multRdeW eps alpha beta sig0 z v2 w2) ≤
      3 * (multCoeffC eps beta sig0 z) ^ 2 +
        (sig0 * z - eps * beta / 2) * ((v1 - v2) ^ 2 + (w1 - w2) ^ 2)) ∧
  (∀ u c : ℝ,
    (-(1 / 12 : ℝ) * u ^ 4 + c * u ^ 2) - (-(1 / 12 : ℝ) * (u ^ 2 + 6 * c) ^ 2 + 3 * c ^ 2) =
      2 * c * u ^ 2 ∧
    (0 < c → u ≠ 0 → -(1 / 12 : ℝ) * (u ^ 2 + 6 * c) ^ 2 + 3 * c ^ 2 < -(1 / 12 : ℝ) * u ^ 4 + c * u ^ 2)) ∧
  (∀ eps beta sig0 : ℝ, 0 < eps → 0 < beta → 1 < multCoeffC eps beta sig0 0) ∧
  (∀ I eps alpha beta sig0 z v w : ℝ, 0 < eps → 0 < beta →
    2 * (v * multRdeV I sig0 z v w + w * multRdeW eps alpha beta sig0 z v w) ≤
      multBarrierCorrP I eps alpha beta sig0 z +
        multBarrierCorrQ eps beta sig0 z * (v ^ 2 + w ^ 2)) ∧
  (∀ I eps alpha beta sig0 z : ℝ, 0 < eps → 0 < beta → 0 < sig0 →
    (7 / 4 : ℝ) * eps * beta < sig0 * z →
    ∃ w : ℝ, 0 < w ∧
      multBarrierPrintedP I eps alpha beta sig0 z +
          multBarrierPrintedQ eps beta sig0 z * w ^ 2 <
        2 * (w * multRdeW eps alpha beta sig0 z 0 w)) ∧
  (∀ eps beta t : ℝ, 0 < eps → 0 < beta → t < 0 →
    (1 / t) * ∫ _u in t..(0 : ℝ), (-(eps * beta / 4)) = eps * beta / 4 ∧
    (1 / (-t)) * ∫ _u in t..(0 : ℝ), (-(eps * beta / 4)) = -(eps * beta / 4)) ∧
  (∀ sig0 z : ℝ, 0 ≤ sig0 →
    (1 / 2 : ℝ) * Real.log (1 + Real.exp (-(2 * sig0 * z))) ≤ (1 / 2 : ℝ) * (1 + 2 * sig0 * |z|))

/-- Statement 3: Exact cubic Taylor remainder and `gamma(r)` bound (Eq. `(3.8)`), normal-form
    similarity `Q^{-1} M Q = A` and skew-cancellation `<z, A z> = -mu ||z||^2` (Eqs. `(4.2)`,
    `(5.7)-(5.9)`), rigorous integrating-factor proof of Theorem 3.2's additive-noise
    approximation bound (Eq. `(3.10)`), and verbatim audit of **Erratum 5** (Appendix Proof of
    Theorem 3.2 Stratonovich-to-Ito matrix `(1/2) B_1^T B_1` vs exact `(1/2) B_1^2`, plus the
    exact sum-of-squares rescue inequality). -/
def StatementNormalFormLinearizationErrorAndThm32Erratum : Prop :=
  (∀ I ve we v w : ℝ,
    fhnDriftV I v w - fhnDriftV I ve we - ((1 - ve ^ 2) * (v - ve) - (w - we)) =
      taylorRemV ve v) ∧
  (∀ ve we v w r : ℝ, 0 ≤ r → (v - ve) ^ 2 + (w - we) ^ 2 ≤ r ^ 2 →
    |taylorRemV ve v| ≤ gammaBound ve r * Real.sqrt ((v - ve) ^ 2 + (w - we) ^ 2)) ∧
  (∀ ve : ℝ, gammaBound ve 0 = 0 ∧
    ∀ r1 r2 : ℝ, 0 ≤ r1 → r1 < r2 → gammaBound ve r1 < gammaBound ve r2) ∧
  (∀ m11 m12 m21 m22 mu nu : ℝ, m21 ≠ 0 → nu ≠ 0 →
    m11 + m22 = -(2 * mu) → m11 * m22 - m12 * m21 = mu ^ 2 + nu ^ 2 →
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![m11, m12; m21, m22]
    let Q := matQ m11 m21 mu nu
    let Qi := matQInv m11 m21 mu nu
    Qi * Q = 1 ∧ Q * Qi = 1 ∧ Qi * M * Q = normalFormA mu nu) ∧
  (∀ mu nu z1 z2 : ℝ,
    z1 * (-mu * z1 + nu * z2) + z2 * (-nu * z1 - mu * z2) = -mu * (z1 ^ 2 + z2 ^ 2)) ∧
  (∀ (Z1 Z2 F11 F12 : ℝ → ℝ) (mu nu K T : ℝ),
    0 < mu → 0 ≤ K → 0 ≤ T → Z1 0 = 0 → Z2 0 = 0 →
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt Z1 (-mu * Z1 t + nu * Z2 t + F11 t) t ∧
      HasDerivAt Z2 (-nu * Z1 t - mu * Z2 t + F12 t) t ∧
      (F11 t) ^ 2 + (F12 t) ^ 2 ≤ K ^ 2) →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (Z1 t) ^ 2 + (Z2 t) ^ 2 ≤ (K / mu) ^ 2 * (1 - Real.exp (-(mu * t))) ∧
      Real.sqrt ((Z1 t) ^ 2 + (Z2 t) ^ 2) ≤ K / mu) ∧
  (∀ m11 m21 mu nu sig0 : ℝ, m21 ≠ 0 → nu ≠ 0 →
    let k := (m11 + mu) / nu
    let B1 := matB1 sig0 k
    matQInv m11 m21 mu nu * matB sig0 * matQ m11 m21 mu nu = B1 ∧
    B1 * B1 = sig0 • B1 ∧
    (B1 * B1 = B1.transpose * B1 ↔ sig0 = 0 ∨ k = 0) ∧
    (∀ z1 z2 : ℝ,
      let qTrue := sig0 ^ 2 * (k * z1 * z2 + z2 ^ 2) + sig0 ^ 2 * (1 + k ^ 2) * z2 ^ 2
      qTrue ≤ 2 * sig0 ^ 2 * (1 + k ^ 2) * (z1 ^ 2 + z2 ^ 2))) ∧
  (∀ sig0 k : ℝ, sig0 ≠ 0 → (1 / 10 : ℝ) < k → k < (11 / 100 : ℝ) →
    2 * (sig0 ^ 2 * (1 + k ^ 2) * (1 : ℝ) ^ 2) < sig0 ^ 2 * (k * 11 * 1 + (1 : ℝ) ^ 2))

/-- Statement 4: Embedded radial Ornstein-Uhlenbeck LIF (Eqs. `(4.1)-(4.4)`): exact noise-strength
    cancellation `||h_e||^2 = (-m_12 / (nu^2 m_21)) sigma_0^2`, rotation ODE and exact period-
    averaging equivalence between Eqs. `(4.4)` and `(4.3)`, radial Laplacian and Rayleigh
    stationary Fokker-Planck density with exact normalization and second moment `sigma^2 / mu`,
    exact multivariate Ito generator for polar `(R, theta)`, and verbatim audit of **Erratum 6**
    (Section 4 `d theta_t` omitting the tangential Ito drift `-(<h_e, theta>/R^2)(h_e - <h_e, theta> theta)`,
    preserving `||theta||^2 = 1` and having zero period average). -/
def StatementEmbeddedRadialOUPolarItoAndSec4Erratum : Prop :=
  (∀ m11 m12 m21 m22 mu nu sig0 : ℝ, m21 ≠ 0 → nu ≠ 0 →
    m11 + m22 = -(2 * mu) → m11 * m22 - m12 * m21 = mu ^ 2 + nu ^ 2 →
    let h := noiseVecH m11 m21 mu nu sig0
    (m11 + mu) ^ 2 + nu ^ 2 = -(m12 * m21) ∧
    h.1 ^ 2 + h.2 ^ 2 = (-m12 / (nu ^ 2 * m21)) * sig0 ^ 2 ∧
    (1 / 2 : ℝ) * (h.1 ^ 2 + h.2 ^ 2) = (-m12 / (2 * nu ^ 2 * m21)) * sig0 ^ 2) ∧
  (∀ nu s u1 u2 : ℝ,
    (rotMat s).transpose * rotMat s = 1 ∧
    HasDerivAt (fun t => (fastAngle nu t).1) (nu * (fastAngle nu s).2) s ∧
    HasDerivAt (fun t => (fastAngle nu t).2) (-nu * (fastAngle nu s).1) s ∧
    (fastAngle nu s).1 ^ 2 + (fastAngle nu s).2 ^ 2 = 1 ∧
    (Real.cos s * u1 - Real.sin s * u2) ^ 2 + (Real.sin s * u1 + Real.cos s * u2) ^ 2 =
      u1 ^ 2 + u2 ^ 2) ∧
  (∀ nu h1 h2 : ℝ, 0 < nu →
    (nu / (2 * Real.pi)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi / nu),
        (h1 * (fastAngle nu t).1 + h2 * (fastAngle nu t).2) ^ 2 =
      (h1 ^ 2 + h2 ^ 2) / 2 ∧
    (nu / (2 * Real.pi)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi / nu),
        ((h1 ^ 2 + h2 ^ 2) - (h1 * (fastAngle nu t).1 + h2 * (fastAngle nu t).2) ^ 2) =
      (h1 ^ 2 + h2 ^ 2) / 2) ∧
  (∀ mu sig : ℝ, 0 < mu → 0 < sig →
    (∀ r : ℝ, 0 < r →
      HasDerivAt (rayleighDensity mu sig)
        ((2 / sig ^ 2) * (sig ^ 2 / (2 * r) - mu * r) * rayleighDensity mu sig r) r) ∧
    (∫ r in Set.Ioi (0 : ℝ), rayleighDensity mu sig r = 1) ∧
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * rayleighDensity mu sig r = sig ^ 2 / mu)) ∧
  (∀ mu nu h1 h2 y1 y2 : ℝ, 0 < y1 ^ 2 + y2 ^ 2 →
    let r := Real.sqrt (y1 ^ 2 + y2 ^ 2)
    let th1 := y1 / r
    let th2 := y2 / r
    let gR1 := y1 / r
    let gR2 := y2 / r
    let hR11 := y2 ^ 2 / r ^ 3
    let hR12 := -(y1 * y2) / r ^ 3
    let hR22 := y1 ^ 2 / r ^ 3
    HasDerivAt (fun x => Real.sqrt (x ^ 2 + y2 ^ 2)) gR1 y1 ∧
    HasDerivAt (fun x => Real.sqrt (y1 ^ 2 + x ^ 2)) gR2 y2 ∧
    HasDerivAt (fun x => x / Real.sqrt (x ^ 2 + y2 ^ 2)) hR11 y1 ∧
    HasDerivAt (fun x => y1 / Real.sqrt (y1 ^ 2 + x ^ 2)) hR12 y2 ∧
    HasDerivAt (fun x => x / Real.sqrt (y1 ^ 2 + x ^ 2)) hR22 y2 ∧
    hR11 + hR22 = 1 / r ∧
    gR1 * (-mu * y1 + nu * y2) + gR2 * (-nu * y1 - mu * y2) +
      (1 / 2 : ℝ) * (hR11 * h1 ^ 2 + 2 * hR12 * h1 * h2 + hR22 * h2 ^ 2) =
      polarRadialDrift mu h1 h2 r th1 th2 ∧
    let gt1_1 := y2 ^ 2 / r ^ 3
    let gt1_2 := -(y1 * y2) / r ^ 3
    let ht1_11 := -(3 * y1 * y2 ^ 2) / r ^ 5
    let ht1_12 := (2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5
    let ht1_22 := (2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5
    let gt2_1 := -(y1 * y2) / r ^ 3
    let gt2_2 := y1 ^ 2 / r ^ 3
    let ht2_11 := (2 * y1 ^ 2 * y2 - y2 ^ 3) / r ^ 5
    let ht2_12 := (2 * y1 * y2 ^ 2 - y1 ^ 3) / r ^ 5
    let ht2_22 := -(3 * y1 ^ 2 * y2) / r ^ 5
    HasDerivAt (fun x => y2 ^ 2 / (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3) ht1_11 y1 ∧
    HasDerivAt (fun x => x ^ 2 / (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3) ht1_12 y2 ∧
    HasDerivAt (fun x => -(y1 * x) / (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3) ht1_22 y2 ∧
    HasDerivAt (fun x => -(x * y2) / (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3) ht2_11 y1 ∧
    HasDerivAt (fun x => x ^ 2 / (Real.sqrt (x ^ 2 + y2 ^ 2)) ^ 3) ht2_12 y1 ∧
    HasDerivAt (fun x => y1 ^ 2 / (Real.sqrt (y1 ^ 2 + x ^ 2)) ^ 3) ht2_22 y2 ∧
    (gt1_1 * (-mu * y1 + nu * y2) + gt1_2 * (-nu * y1 - mu * y2) +
        (1 / 2 : ℝ) * (ht1_11 * h1 ^ 2 + 2 * ht1_12 * h1 * h2 + ht1_22 * h2 ^ 2) =
        (polarAngleDriftExact nu h1 h2 r th1 th2).1 ∧
     gt2_1 * (-mu * y1 + nu * y2) + gt2_2 * (-nu * y1 - mu * y2) +
        (1 / 2 : ℝ) * (ht2_11 * h1 ^ 2 + 2 * ht2_12 * h1 * h2 + ht2_22 * h2 ^ 2) =
        (polarAngleDriftExact nu h1 h2 r th1 th2).2) ∧
    (th1 * (polarAngleMissingDrift h1 h2 r th1 th2).1 +
      th2 * (polarAngleMissingDrift h1 h2 r th1 th2).2 = 0) ∧
    (2 * (th1 * (polarAngleDriftExact nu h1 h2 r th1 th2).1 +
        th2 * (polarAngleDriftExact nu h1 h2 r th1 th2).2) +
      ((polarAngleDiff h1 h2 r th1 th2).1 ^ 2 + (polarAngleDiff h1 h2 r th1 th2).2 ^ 2) = 0) ∧
    (2 * (th1 * (polarAngleDriftPrinted nu h1 h2 r th1 th2).1 +
        th2 * (polarAngleDriftPrinted nu h1 h2 r th1 th2).2) +
      ((polarAngleDiff h1 h2 r th1 th2).1 ^ 2 + (polarAngleDiff h1 h2 r th1 th2).2 ^ 2) = 0)) ∧
  (∀ nu h1 h2 : ℝ, 0 < nu →
    (∫ t in (0 : ℝ)..(2 * Real.pi / nu),
      (polarAngleMissingDrift h1 h2 1 (fastAngle nu t).1 (fastAngle nu t).2).1 = 0) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi / nu),
      (polarAngleMissingDrift h1 h2 1 (fastAngle nu t).1 (fastAngle nu t).2).2 = 0)) ∧
  (polarAngleMissingDrift (127722 / 100000) (25 / 2) 1 (1 / Real.sqrt 2) (1 / Real.sqrt 2) ≠ (0, 0))

/-- Statement 5: Sigmoidal conditional firing probability and coordinate invariance
    (Eqs. `(4.5)-(4.6)`), logistic derivative and zero-noise step-function limit, conditional
    hazard rate bounds (Eq. `(4.7)`), pathwise survival-analysis FTC identity and universal
    mean-ISI lower bound `>= 2 pi / nu` (Eq. `(4.8)`), constant-hazard exponential exactness,
    trapezoidal quadrature bounds (Sec. 4.2), and Table 1 / Eq. `(4.4)` scaling enclosure. -/
def StatementSigmoidFiringHazardSurvivalAndISIBounds : Prop :=
  (∀ a b l kappa : ℝ, 0 < b → 0 < kappa →
    sigmoidProb (kappa * a) (kappa * b) (kappa * l) = sigmoidProb a b l ∧
    0 < sigmoidProb a b l ∧ sigmoidProb a b l < 1 ∧
    sigmoidProb a b a = 1 / 2 ∧
    (∀ delta : ℝ, sigmoidProb a b (a + delta) + sigmoidProb a b (a - delta) = 1) ∧
    HasDerivAt (sigmoidProb a b) ((1 / b) * sigmoidProb a b l * (1 - sigmoidProb a b l)) l ∧
    (∀ l1 l2 : ℝ, l1 < l2 → sigmoidProb a b l1 < sigmoidProb a b l2)) ∧
  (∀ a l : ℝ,
    (l < a → Filter.Tendsto (fun b => sigmoidProb a b l) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (a < l → Filter.Tendsto (fun b => sigmoidProb a b l) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))) ∧
  (∀ nu aStar bStar r : ℝ, 0 < nu → 0 < bStar →
    0 < hazardRate nu aStar bStar r ∧
    hazardRate nu aStar bStar r < nu / (2 * Real.pi) ∧
    hazardRate nu aStar bStar aStar = nu / (4 * Real.pi)) ∧
  (∀ (h : ℝ → ℝ) (lam T : ℝ), Continuous h → 0 < lam → 0 ≤ T →
    (∀ s : ℝ, 0 ≤ h s ∧ h s ≤ lam) →
    (∀ t : ℝ, HasDerivAt (fun x => 1 - survivalFn h x) (firingDensity h t) t) ∧
    (∫ t in (0 : ℝ)..T, firingDensity h t = 1 - survivalFn h T) ∧
    (∀ t : ℝ, 0 ≤ t → Real.exp (-(lam * t)) ≤ survivalFn h t) ∧
    ((1 - Real.exp (-(lam * T))) / lam ≤ ∫ t in (0 : ℝ)..T, survivalFn h t)) ∧
  (∀ alpha0 : ℝ, 0 < alpha0 →
    (∫ t in Set.Ioi (0 : ℝ), alpha0 * Real.exp (-(alpha0 * t)) = 1) ∧
    (∫ t in Set.Ioi (0 : ℝ), t * (alpha0 * Real.exp (-(alpha0 * t))) = 1 / alpha0)) ∧
  (∀ (n : ℕ) (t lam : ℝ) (a : ℕ → ℝ), 0 < n → 0 < t → 0 < lam →
    (∀ i ≤ n, 0 < a i ∧ a i < lam) →
    0 < trapezoidSum n t a ∧
    trapezoidSum n t a < lam * t ∧
    trapezoidSum n t a =
      (t / (n : ℝ)) * ((a 0 + a n) / 2 + ∑ i ∈ Finset.Ico 1 n, a i)) ∧
  (let ep0 : ℝ := 2 / 25
   let be0 : ℝ := 3 / 4
   let ve := cardanoRootV (53 / 200) (7 / 10) be0
   let nu := focusNu ep0 be0 ve
   let kappaSq := (1 : ℝ) / (ep0 * nu ^ 2)
   (1578 / 10 : ℝ) < kappaSq ∧ kappaSq < (158 : ℝ) ∧
   (1256 / 100 : ℝ) < Real.sqrt kappaSq ∧ Real.sqrt kappaSq < (1257 / 100 : ℝ))

theorem nonvacuous :
    ∃ (I alpha beta eps sig0 : ℝ),
      0 < eps ∧ 0 < beta ∧ 0 < sig0 ∧
      cubicP beta = 1 ∧
      cubicQ I alpha beta = 401 / 200 ∧
      1 < cardanoDiscriminant I alpha beta ∧
      0 < dissB eps beta ∧
      sigmoidProb (5 / 100) (1 / 100) (5 / 100) = 1 / 2 := by
  refine ⟨53 / 200, 7 / 10, 3 / 4, 2 / 25, 1 / 100, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold cubicP; norm_num
  · unfold cubicQ; norm_num
  · unfold cardanoDiscriminant; norm_num
  · unfold dissB; norm_num
  · unfold sigmoidProb; norm_num

end BioProblems.StochasticFitzHughNagumoExcitable
