import Mathlib

/-!
# Theoretical Role of Astrocytic Activity in Neuronal Hyperexcitability

Formal specification for A. Garnier, A. Vidal, and H. Benali (2016),
*Journal of Mathematical Neuroscience* 6:12 (DOI:10.1186/s13408-016-0042-0,
PMID:28004309, PMC5177605).

Encodes and audits all core equations, propositions, and published errata:
1. Synaptic and glial release Green functions (Eqs. (1a)-(1b), Sect. 2.2), exact
   Jansen-Rit coordinate equivalence (Eqs. (2a)-(2c) <-> (3a)-(3f)), equilibrium locus
   `p = f(y0, v1, v2)` (Eqs. (6)-(7)), and the exact 6D NMM Jacobian determinant identity
   `det(J6) = A^2 a^2 b^2 s_P * df/dy0` with uniform dissipation `tr(J6) = -(4a + 2b)`.
2. Astrocytic glutamate and GABA compartment equilibria (Eqs. (4), (5d)-(5i)), sharp
   necessary and sufficient existence/uniqueness/positivity/stability criteria, and verbatim
   refutation of the Sect. 2.5 claim that the astrocytic compartment admits a unique stable
   singular point for any neural state (using exact Table 1 parameters).
3. Proposition 3.1 (Sect. 3, Eqs. (6)-(9c)): exact additive separation `f = (a/A) v2 + q`,
   `v2`-invariance of `y_SNIC`, exact affine activation-threshold increase
   `p_SNIC = (a/A) v2 + q(y_SNIC, v1)` (slope `a/A = 400/13` for Table 1), and the full
   astrocytic GABA uptake deficiency monotonicity chain (`V_gamma^ae` decrease ->
   `[GABA]_e^*` increase -> `v2` increase -> `p_SNIC` increase -> reduced firing).
4. Proposition 4.1 (Sect. 4, Eqs. (10)-(18)): exact `dg/dv1` critical quadratic Eq. (15)
   and roots `V_+, V_-, v1^*, v1^{**}` (Eqs. (16)-(18)), exact bordered-Hessian cancellation
   identity `g_yy g_vv - g_vy^2 = Psi'(y0) g_vv`, complete corrected proof of Proposition 4.1
   (including boundary `mu = chi` and same-`y0^*` SN1 pairing), and verbatim refutation of two
   published proof errata: (i) `dg/dv1` vanishes at `v1 = v0 - C3 y0` when `mu = chi`, and
   (ii) SN2 misattribution and sign-reversal at `v1^{**}` on SN1 with an exact positive-rational
   NMM counterexample where `g_yy = -352/9 < 0`, `g_vv = -8/3 < 0`, yet `p_SNIC''(v1^{**}) = 8/33 > 0`
   (strict local minimum rather than maximum).
5. Glutamate uptake deficiency three-regime trichotomy (Sect. 4, Eqs. (19)-(20b)): exact
   unimodality of `h(y0, v1)` with refutation of the verbatim Sect. 4 claim that `h` is
   strictly increasing on `[0, m_G^I]` for any `y0` (using exact Table 1 parameters at
   `y0 = 0.155`), exact fixed-`y0^*` equivalence under the sharp condition
   `C3 y0^* <= v0 - m_G^I`, and the non-circular branch-level three-regime trichotomy with
   `mu`-independent exact thresholds `I1_exact = 4 chi h(y(0), 0)` and
   `I2_exact = 4 chi h(y(m_G^I), m_G^I)`.
-/

namespace BioProblems.NeuronAstrocyteHyperexcitability

/-- Neuronal compartment parameters of the double-feedback Neural Mass Model (Table 1). -/
structure NMMParams where
  A : ℝ
  B : ℝ
  a : ℝ
  b : ℝ
  e0 : ℝ
  v0 : ℝ
  r : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  C4 : ℝ
  G : ℝ

/-- Positivity and biophysical admissibility of NMM parameters. -/
def NMMParams.Valid (P : NMMParams) : Prop :=
  0 < P.A ∧ 0 < P.B ∧ 0 < P.a ∧ 0 < P.b ∧ 0 < P.e0 ∧ 0 < P.r ∧
  0 < P.C1 ∧ 0 < P.C2 ∧ 0 < P.C3 ∧ 0 < P.C4 ∧ 0 ≤ P.G

/-- Exact published Table 1 neuronal parameters of Garnier, Vidal, and Benali (2016). -/
noncomputable def table1NMM : NMMParams :=
  { A := 13 / 4, B := 22, a := 100, b := 50,
    e0 := 5 / 2, v0 := 6, r := 14 / 25,
    C1 := 135, C2 := 108, C3 := 135 / 4, C4 := 135 / 4, G := 40 }

/-- Exact positive-rational NMM parameter witness exhibiting SN1 sign-reversal
    (local minimum rather than local maximum) at the `v1^{**}` (`V_-`) critical point. -/
noncomputable def counterexNMM : NMMParams :=
  { A := 1, B := 1, a := 1, b := 1,
    e0 := 1, v0 := 10, r := 1,
    C1 := 20 / 3, C2 := 1 / 5, C3 := 4, C4 := 18, G := 34 }

/-- Glial compartment and feedback parameters of the neuron-astrocyte mass model (Table 1). -/
structure GliaParams where
  W : ℝ
  Z : ℝ
  w1 : ℝ
  w2 : ℝ
  z1 : ℝ
  z2 : ℝ
  VGne : ℝ
  VGae : ℝ
  sg : ℝ
  rg : ℝ
  VgamAe : ℝ
  KgamAe : ℝ
  VgamNe : ℝ
  KgamNe : ℝ
  VGc : ℝ
  VgamC : ℝ
  vG : ℝ
  rG : ℝ
  mGP : ℝ
  mGI : ℝ
  vgam : ℝ
  rgam : ℝ
  mgam : ℝ

/-- Exact published Table 1 glial and feedback numerical values (Garnier et al. 2016). -/
noncomputable def table1Glia : GliaParams :=
  { W := 268 / 5, Z := 268 / 5, w1 := 90, w2 := 33, z1 := 90, z2 := 33,
    VGne := 1 / 2, VGae := 9 / 2, sg := 6, rg := 9 / 10,
    VgamAe := 2, KgamAe := 8, VgamNe := 5, KgamNe := 24,
    VGc := 9, VgamC := 9,
    vG := 30, rG := 3 / 20, mGP := 5 / 2, mGI := 1,
    vgam := 25, rgam := 3 / 25, mgam := 1 }

/-- Logistic sigmoid `S(x, x_th, r_sl) = (1 + exp(r_sl (x_th - x)))^{-1}` (Sect. 2.1). -/
noncomputable def sigmoid (x xth rsl : ℝ) : ℝ :=
  1 / (1 + Real.exp (rsl * (xth - x)))

/-- Firing-rate conversion sigmoid `S_hat(x, v) = 2 e0 S(x, v, r)` (Sect. 2.1). -/
noncomputable def sigmoidHat (e0 r x v : ℝ) : ℝ :=
  2 * e0 * sigmoid x v r

/-- Derivative of `S_hat(x, v)` with respect to membrane potential `x`. -/
noncomputable def sigmoidHatDerivX (e0 r x v : ℝ) : ℝ :=
  2 * e0 * r * sigmoid x v r * (1 - sigmoid x v r)

/-- Michaelis-Menten uptake function `H(x, k) = x / (x + k)` (Eq. (4)). -/
noncomputable def michaelisMenten (x k : ℝ) : ℝ :=
  x / (x + k)

/-- Van Rotterdam synaptic alpha-function `h_E(t) = A a t exp(-a t)` (Sect. 2.1, Eq. (1a)). -/
noncomputable def synapticGreen (A a t : ℝ) : ℝ :=
  A * a * t * Real.exp (-a * t)

/-- Glial neurotransmitter release bi-exponential Green function `h_G(t)` (Sect. 2.2). -/
noncomputable def gliaGreen (W w1 w2 t : ℝ) : ℝ :=
  W * w1 / (w1 - w2) * (Real.exp (-w2 * t) - Real.exp (-w1 * t))

/-- Equilibrium graph `p = f(y0, v1, v2)` of the NMM with astrocytic feedback (Eq. (7)),
    parameterized by feedback gain ratio `mu = m_G^P / m_G^I`. -/
noncomputable def nmmEqF (P : NMMParams) (mu y0 v1 v2 : ℝ) : ℝ :=
  (P.a / P.A) * (P.v0 - mu * v1 + v2) -
    (P.a / (P.A * P.r)) * Real.log ((2 * P.A * P.e0 - P.a * y0) / (P.a * y0)) -
    (P.a * P.G / P.A) * y0 -
    P.C2 * sigmoidHat P.e0 P.r (P.C1 * y0) P.v0 +
    (P.a * P.B / (P.b * P.A)) * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) (P.v0 - v1)

/-- `v2`-independent component `q(y0, v1) = f(y0, v1, 0)` in Eq. (8). -/
noncomputable def nmmEqQ (P : NMMParams) (mu y0 v1 : ℝ) : ℝ :=
  nmmEqF P mu y0 v1 0

/-- Critical glutamate feedback ratio threshold `chi = B e0 r C4 / (2 b)` (Proposition 4.1). -/
noncomputable def nmmChi (P : NMMParams) : ℝ :=
  P.B * P.e0 * P.r * P.C4 / (2 * P.b)

/-- Bell-shaped sensitivity factor `h(y0, v1) = (1 - S(C3 y0, v0 - v1, r)) S(C3 y0, v0 - v1, r)`
    appearing in Eq. (19). -/
noncomputable def nmmH (P : NMMParams) (y0 v1 : ℝ) : ℝ :=
  let s := sigmoid (P.C3 * y0) (P.v0 - v1) P.r
  (1 - s) * s

/-- `v1`-independent component `Psi(y0)` of `df/dy0(y0, v1, v2)`. -/
noncomputable def nmmPsi (P : NMMParams) (y0 : ℝ) : ℝ :=
  let s1 := sigmoid (P.C1 * y0) P.v0 P.r
  2 * P.a * P.e0 / (P.r * y0 * (2 * P.A * P.e0 - P.a * y0)) -
    P.a * P.G / P.A -
    2 * P.e0 * P.r * P.C1 * P.C2 * s1 * (1 - s1)

/-- Exact derivative `Psi'(y0)` of `nmmPsi P`. -/
noncomputable def nmmPsiDeriv (P : NMMParams) (y0 : ℝ) : ℝ :=
  let X1 := Real.exp (P.r * (P.v0 - P.C1 * y0))
  2 * P.a * P.e0 * (2 * P.a * y0 - 2 * P.A * P.e0) /
      (P.r * y0 ^ 2 * (2 * P.A * P.e0 - P.a * y0) ^ 2) -
    2 * P.e0 * P.r ^ 2 * P.C1 ^ 2 * P.C2 * X1 * (X1 - 1) / (1 + X1) ^ 3

/-- Exact partial derivative `df/dy0(y0, v1, v2)` (independent of `mu` and `v2`). -/
noncomputable def nmmDfDy0 (P : NMMParams) (y0 v1 : ℝ) : ℝ :=
  nmmPsi P y0 + (P.a * P.C3 / P.A) * 4 * nmmChi P * nmmH P y0 v1

/-- Exact partial derivative `dg/dv1(y0, v1)` (Sect. 4, Proposition 4.1). -/
noncomputable def nmmDgDv1 (P : NMMParams) (mu y0 v1 : ℝ) : ℝ :=
  (P.a / P.A) * (4 * nmmChi P * nmmH P y0 v1 - mu)

/-- Exact second partial derivative `d^2 g / dv1^2 (y0, v1)`. -/
noncomputable def nmmD2gDv12 (P : NMMParams) (y0 v1 : ℝ) : ℝ :=
  let X := Real.exp (P.r * (P.v0 - v1 - P.C3 * y0))
  (P.a / P.A) * 4 * nmmChi P * P.r * X * (X - 1) / (1 + X) ^ 3

/-- Exact mixed partial derivative `d^2 g / (dv1 dy0) (y0, v1) = C3 * d^2 g / dv1^2`. -/
noncomputable def nmmD2gDv1Dy0 (P : NMMParams) (y0 v1 : ℝ) : ℝ :=
  P.C3 * nmmD2gDv12 P y0 v1

/-- Exact second partial derivative `d^2 g / dy0^2 (y0, v1) = Psi'(y0) + C3^2 * d^2 g / dv1^2`. -/
noncomputable def nmmD2gDy02 (P : NMMParams) (y0 v1 : ℝ) : ℝ :=
  nmmPsiDeriv P y0 + P.C3 ^ 2 * nmmD2gDv12 P y0 v1

/-- Lower-left `3 x 3` stiffness block `K` of the 6D NMM Jacobian of Eqs. (3a)-(3f). -/
def nmmStiffnessBlock (P : NMMParams) (sP sPp sI : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(P.a ^ 2), P.A * P.a * sP, -(P.A * P.a * sP);
     P.A * P.a * P.C1 * P.C2 * sPp, P.A * P.a * P.G * sP - P.a ^ 2, -(P.A * P.a * P.G * sP);
     P.B * P.b * P.C3 * P.C4 * sI, 0, -(P.b ^ 2)]

/-- Lower-right `3 x 3` damping block `D` of the 6D NMM Jacobian of Eqs. (3a)-(3f). -/
def nmmDampingBlock (P : NMMParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(2 * P.a), 0, 0;
     0, -(2 * P.a), 0;
     0, 0, -(2 * P.b)]

/-- Full `6 x 6` NMM Jacobian `J6 = fromBlocks 0 I K D` for `(y0, y1, y2, y3, y4, y5)`
    in Eqs. (3a)-(3f). -/
def nmmJacobian (P : NMMParams) (sP sPp sI : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 1 (nmmStiffnessBlock P sP sPp sI) (nmmDampingBlock P)

/-- Bordered Hessian matrix `H_bar` of the constrained Lagrangian at `lambda = 0`
    in the proof of Proposition 4.1. -/
def borderedHessian (gyy gvy gvv : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, gyy, gvy;
     gyy, gyy, gvy;
     gvy, gvy, gvv]

/-- Upper quadratic root `V_+` of Eq. (15) defined in Eq. (16). -/
noncomputable def critVPlus (chi mu : ℝ) : ℝ :=
  2 * (chi / mu) - 1 + 2 * Real.sqrt ((chi / mu) * (chi / mu - 1))

/-- Lower quadratic root `V_-` of Eq. (15) defined in Eq. (16). -/
noncomputable def critVMinus (chi mu : ℝ) : ℝ :=
  2 * (chi / mu) - 1 - 2 * Real.sqrt ((chi / mu) * (chi / mu - 1))

/-- Critical modulation `v1^*(y0)` corresponding to `V_+` (Eq. (17)). -/
noncomputable def critV1Star (P : NMMParams) (mu y0 : ℝ) : ℝ :=
  P.v0 - P.C3 * y0 - Real.log (critVPlus (nmmChi P) mu) / P.r

/-- Critical modulation `v1^{**}(y0)` corresponding to `V_-` (Eq. (18)). -/
noncomputable def critV1StarStar (P : NMMParams) (mu y0 : ℝ) : ℝ :=
  P.v0 - P.C3 * y0 - Real.log (critVMinus (nmmChi P) mu) / P.r

/-- Total extracellular GABA uptake rate `Phi_GABA(u)` in Eq. (5h). -/
noncomputable def gabaUptake (Vae Kae Vne Kne u : ℝ) : ℝ :=
  Vae * michaelisMenten u Kae + Vne * michaelisMenten u Kne

/-- Exact derivative `Phi_GABA'(u)` of total extracellular GABA uptake. -/
noncomputable def gabaUptakeDeriv (Vae Kae Vne Kne u : ℝ) : ℝ :=
  Vae * Kae / (u + Kae) ^ 2 + Vne * Kne / (u + Kne) ^ 2

/-- Closed-form nonnegative extracellular GABA equilibrium `[GABA]_e^*` solving Eq. (5h)
    for `0 <= J < Vae + Vne`. -/
noncomputable def gabaEquilPos (Vae Kae Vne Kne J : ℝ) : ℝ :=
  let Aq := Vae + Vne - J
  let Bq := Vae * Kne + Vne * Kae - J * (Kae + Kne)
  let Cq := -(J * Kae * Kne)
  (-Bq + Real.sqrt (Bq ^ 2 - 4 * Aq * Cq)) / (2 * Aq)

/-- Closed-form extracellular glutamate equilibrium `[Glu]_e^*` solving Eq. (5e)
    for `0 < JG < VGae + VGne`. -/
noncomputable def gluEquil (VGae VGne sg rg JG : ℝ) : ℝ :=
  sg - Real.log ((VGae + VGne) / JG - 1) / rg

/-- Statement 1: Synaptic and glial Green functions (Eqs. (1a)-(1b), Sect. 2.2), exact
    Jansen-Rit coordinate reduction (Eqs. (2a)-(2c) <-> (3a)-(3f)), equilibrium locus
    `p = f(y0, v1, v2)` (Eqs. (6)-(7)), exact `df/dy0` derivative, and the exact 6D NMM
    Jacobian trace and determinant identity `det(J6) = A^2 a^2 b^2 s_P * df/dy0`. -/
def StatementNMMReductionAndJacobianSaddleNode : Prop :=
  (∀ A a t : ℝ, 0 < A → 0 < a →
    let h := synapticGreen A a
    let h' := fun s => A * a * (1 - a * s) * Real.exp (-a * s)
    let h'' := fun s => A * a ^ 2 * (a * s - 2) * Real.exp (-a * s)
    HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t ∧
    (1 / A) * ((1 / a) * h'' t + 2 * h' t + a * h t) = 0 ∧
    h 0 = 0 ∧ h' 0 = A * a) ∧
  (∀ W w1 w2 t : ℝ, 0 < W → 0 < w1 → 0 < w2 → w1 ≠ w2 →
    let h := gliaGreen W w1 w2
    let h' := fun s => W * w1 / (w1 - w2) * (-w2 * Real.exp (-w2 * s) + w1 * Real.exp (-w1 * s))
    let h'' := fun s => W * w1 / (w1 - w2) * (w2 ^ 2 * Real.exp (-w2 * s) - w1 ^ 2 * Real.exp (-w1 * s))
    HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t ∧
    (1 / W) * ((1 / w1) * h'' t + ((w1 + w2) / w1) * h' t + w2 * h t) = 0 ∧
    h 0 = 0 ∧ h' 0 = W * w1 ∧ (0 < t → 0 < h t)) ∧
  (∀ (P : NMMParams) (mu v1 v2 p y0 y1 y2 y3 y4 y5 : ℝ),
    P.Valid → 0 < y0 → y0 < 2 * P.A * P.e0 / P.a →
    let vP := P.v0 + v2 - mu * v1
    let vI := P.v0 - v1
    (y3 = 0 ∧ y4 = 0 ∧ y5 = 0 ∧
     P.A * P.a * sigmoidHat P.e0 P.r (y1 - y2) vP - 2 * P.a * y3 - P.a ^ 2 * y0 = 0 ∧
     P.A * P.a * P.C2 * sigmoidHat P.e0 P.r (P.C1 * y0) P.v0 +
       P.A * P.a * P.G * sigmoidHat P.e0 P.r (y1 - y2) vP -
       2 * P.a * y4 - P.a ^ 2 * y1 + P.A * P.a * p = 0 ∧
     P.B * P.b * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) vI - 2 * P.b * y5 - P.b ^ 2 * y2 = 0) ↔
    (y3 = 0 ∧ y4 = 0 ∧ y5 = 0 ∧
     y2 = (P.B / P.b) * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) vI ∧
     y1 = y2 + vP - Real.log ((2 * P.A * P.e0 - P.a * y0) / (P.a * y0)) / P.r ∧
     p = nmmEqF P mu y0 v1 v2)) ∧
  (∀ (P : NMMParams) (mu y0 v1 v2 : ℝ),
    P.Valid → 0 < y0 → y0 < 2 * P.A * P.e0 / P.a →
    let sP := P.r * P.a * y0 * (2 * P.A * P.e0 - P.a * y0) / (2 * P.A ^ 2 * P.e0)
    let sPp := sigmoidHatDerivX P.e0 P.r (P.C1 * y0) P.v0
    let sI := sigmoidHatDerivX P.e0 P.r (P.C3 * y0) (P.v0 - v1)
    HasDerivAt (fun y => nmmEqF P mu y v1 v2) (nmmDfDy0 P y0 v1) y0 ∧
    0 < sP ∧
    Matrix.trace (nmmJacobian P sP sPp sI) = -(4 * P.a + 2 * P.b) ∧
    (nmmJacobian P sP sPp sI).det = P.A ^ 2 * P.a ^ 2 * P.b ^ 2 * sP * nmmDfDy0 P y0 v1 ∧
    ((nmmJacobian P sP sPp sI).det = 0 ↔ nmmDfDy0 P y0 v1 = 0))

/-- Statement 2: Astrocytic glutamate and GABA compartment equilibria (Eqs. (4), (5d)-(5i)),
    sharp necessary-and-sufficient existence, uniqueness, positivity, and local stability
    criteria, plus verbatim Table 1 counterexamples refuting the Sect. 2.5 claim that the
    astrocytic compartment admits a unique stable singular point for any neural state. -/
def StatementAstrocyticCompartmentEquilibriaAndErratum : Prop :=
  (∀ VGae VGne sg rg VGc JG : ℝ,
    0 < VGae + VGne → 0 < rg → 0 < VGc →
    ((∃ u : ℝ, JG - (VGae + VGne) * sigmoid u sg rg = 0) ↔
      0 < JG ∧ JG < VGae + VGne) ∧
    (0 < JG → JG < VGae + VGne →
      let uStar := gluEquil VGae VGne sg rg JG
      JG - (VGae + VGne) * sigmoid uStar sg rg = 0 ∧
      (∀ u : ℝ, JG - (VGae + VGne) * sigmoid u sg rg = 0 → u = uStar) ∧
      (0 < uStar ↔ (VGae + VGne) * sigmoid 0 sg rg < JG) ∧
      0 < (VGae + VGne) * rg * sigmoid uStar sg rg * (1 - sigmoid uStar sg rg)) ∧
    (VGae + VGne ≤ JG → ∀ u : ℝ, 0 < JG - (VGae + VGne) * sigmoid u sg rg) ∧
    (JG < (VGae + VGne) * sigmoid 0 sg rg →
      JG - (VGae + VGne) * sigmoid 0 sg rg < 0)) ∧
  (∀ Vae Kae Vne Kne J : ℝ,
    0 < Vae → 0 < Kae → 0 < Vne → 0 < Kne →
    ((∃ u : ℝ, 0 ≤ u ∧ J - gabaUptake Vae Kae Vne Kne u = 0) ↔
      0 ≤ J ∧ J < Vae + Vne) ∧
    (0 ≤ J → J < Vae + Vne →
      let uStar := gabaEquilPos Vae Kae Vne Kne J
      0 ≤ uStar ∧ (0 < J → 0 < uStar) ∧
      J - gabaUptake Vae Kae Vne Kne uStar = 0 ∧
      (∀ u : ℝ, 0 ≤ u → J - gabaUptake Vae Kae Vne Kne u = 0 → u = uStar) ∧
      HasDerivAt (gabaUptake Vae Kae Vne Kne) (gabaUptakeDeriv Vae Kae Vne Kne uStar) uStar ∧
      0 < gabaUptakeDeriv Vae Kae Vne Kne uStar) ∧
    (Vae + Vne ≤ J → ∀ u : ℝ, 0 ≤ u → 0 < J - gabaUptake Vae Kae Vne Kne u)) ∧
  (let G := table1Glia
   let sMax := 2 * table1NMM.e0
   let JG_hi := (G.W / G.w2) * 4
   let JG_def := (G.W / G.w2) * (1 / 2)
   let JG_lo := (G.W / G.w2) * (1 / 100)
   let Jgam_hi := (G.Z / G.z2) * (9 / 2)
   (4 : ℝ) < sMax ∧ (1 / 2 : ℝ) < sMax ∧ (1 / 100 : ℝ) < sMax ∧ (9 / 2 : ℝ) < sMax ∧
   (∀ u : ℝ, 0 < JG_hi - (G.VGae + G.VGne) * sigmoid u G.sg G.rg) ∧
   (∀ u : ℝ, 0 < JG_def - (0 + G.VGne) * sigmoid u G.sg G.rg) ∧
   (0 < JG_lo ∧ JG_lo < G.VGae + G.VGne ∧ gluEquil G.VGae G.VGne G.sg G.rg JG_lo < 0) ∧
   (∀ u : ℝ, 0 ≤ u → 0 < Jgam_hi - gabaUptake G.VgamAe G.KgamAe G.VgamNe G.KgamNe u))

/-- Statement 3: Proposition 3.1 (Sect. 3, Eqs. (6)-(9c)) — exact additive separation
    `f(y0, v1, v2) = (a/A) v2 + q(y0, v1)`, `v2`-invariance of `df/dy0` and `d^2 f/dy0^2`,
    exact linear growth of `p_SNIC` in `v2` with positive slope `a/A` (`400/13` for Table 1),
    and the end-to-end GABA uptake deficiency monotonicity chain (`V_gamma^ae` reduction ->
    higher `[GABA]_e^*` -> higher `v2` -> higher `p_SNIC`). -/
def StatementProp31GABAAffineThresholdAndFeedbackBounds : Prop :=
  (∀ (P : NMMParams) (mu y0 v1 v2 : ℝ),
    nmmEqF P mu y0 v1 v2 = (P.a / P.A) * v2 + nmmEqQ P mu y0 v1) ∧
  (∀ (P : NMMParams) (mu y0 v1 v2 : ℝ),
    P.Valid →
    HasDerivAt (fun w => nmmEqF P mu y0 v1 w) (P.a / P.A) v2 ∧
    0 < P.a / P.A ∧
    (∀ v2' : ℝ, v2 < v2' → nmmEqF P mu y0 v1 v2 < nmmEqF P mu y0 v1 v2')) ∧
  (∀ (P : NMMParams) (mu y0 v1 mGam : ℝ),
    P.Valid → 0 < mGam →
    nmmEqF P mu y0 v1 mGam - nmmEqF P mu y0 v1 0 = (P.a / P.A) * mGam) ∧
  (table1NMM.a / table1NMM.A = 400 / 13) ∧
  (∀ (P : NMMParams) (mu y0 v1 Vae1 Vae2 Kae Vne Kne J vgam rgam mgam : ℝ),
    P.Valid →
    0 < Vae1 → Vae1 < Vae2 → 0 < Kae → 0 < Vne → 0 < Kne →
    0 < J → J < Vae1 + Vne → 0 < rgam → 0 < mgam →
    let u1 := gabaEquilPos Vae1 Kae Vne Kne J
    let u2 := gabaEquilPos Vae2 Kae Vne Kne J
    let v2_1 := mgam * sigmoid u1 vgam rgam
    let v2_2 := mgam * sigmoid u2 vgam rgam
    0 < u2 ∧ u2 < u1 ∧
    0 < v2_2 ∧ v2_2 < v2_1 ∧ v2_1 < mgam ∧
    nmmEqF P mu y0 v1 v2_2 < nmmEqF P mu y0 v1 v2_1)

/-- Statement 4: Proposition 4.1 (Sect. 4, Eqs. (10)-(18)) — exact critical-point quadratic
    Eq. (15) and roots `V_+, V_-, v1^*, v1^{**}`, exact bordered-Hessian cancellation identity
    `g_yy g_vv - g_vy^2 = Psi'(y0) g_vv`, complete corrected proof of Proposition 4.1
    (including boundary `mu = chi` strict decrease and same-`y0^*` SN1 pairing with exact gap
    `v1^{**} - v1^* = (2/r) ln(V_+) > 0`), plus verbatim refutation of the two published proof
    errata: (i) `dg/dv1 = 0` at `v1 = v0 - C3 y0` when `mu = chi`, and (ii) SN2 misattribution
    and sign-reversal at `v1^{**}` on SN1 with the exact positive-rational witness `counterexNMM`. -/
def StatementProp41CriticalPointsAndBorderedHessianCancellation : Prop :=
  (∀ (P : NMMParams) (mu y0 v1 v2 : ℝ),
    P.Valid → 0 < y0 → y0 < 2 * P.A * P.e0 / P.a →
    HasDerivAt (fun w => nmmEqF P mu y0 w v2) (nmmDgDv1 P mu y0 v1) v1 ∧
    HasDerivAt (fun w => nmmDgDv1 P mu y0 w) (nmmD2gDv12 P y0 v1) v1 ∧
    HasDerivAt (fun w => nmmDfDy0 P y0 w) (nmmD2gDv1Dy0 P y0 v1) v1 ∧
    HasDerivAt (fun y => nmmDfDy0 P y v1) (nmmD2gDy02 P y0 v1) y0 ∧
    nmmD2gDv1Dy0 P y0 v1 = P.C3 * nmmD2gDv12 P y0 v1 ∧
    nmmD2gDy02 P y0 v1 = nmmPsiDeriv P y0 + P.C3 ^ 2 * nmmD2gDv12 P y0 v1) ∧
  (∀ (P : NMMParams) (mu y0 v1 : ℝ),
    P.Valid →
    let X := Real.exp (P.r * (P.v0 - v1 - P.C3 * y0))
    (nmmDgDv1 P mu y0 v1 = 0 ↔ mu * X ^ 2 + 2 * (mu - 2 * nmmChi P) * X + mu = 0)) ∧
  (∀ (P : NMMParams) (mu y0 : ℝ),
    P.Valid → 0 < mu → mu < nmmChi P →
    let chi := nmmChi P
    let Vp := critVPlus chi mu
    let Vm := critVMinus chi mu
    let vs := critV1Star P mu y0
    let vss := critV1StarStar P mu y0
    1 < Vp ∧ 0 < Vm ∧ Vm < 1 ∧ Vp * Vm = 1 ∧
    nmmDgDv1 P mu y0 vs = 0 ∧ nmmDgDv1 P mu y0 vss = 0 ∧
    0 < nmmD2gDv12 P y0 vs ∧ nmmD2gDv12 P y0 vss = -(nmmD2gDv12 P y0 vs) ∧
    vss - vs = 2 * Real.log Vp / P.r ∧ vs < vss ∧
    nmmDfDy0 P y0 vs = nmmDfDy0 P y0 vss) ∧
  (∀ (P : NMMParams) (y0 : ℝ),
    P.Valid →
    nmmDgDv1 P (nmmChi P) y0 (P.v0 - P.C3 * y0) = 0 ∧
    ∀ mu v1 : ℝ, nmmChi P ≤ mu → nmmDgDv1 P mu y0 v1 ≤ 0) ∧
  (∀ (P : NMMParams) (mu v2 a0 b0 : ℝ) (y y' : ℝ → ℝ),
    P.Valid → nmmChi P ≤ mu → a0 < b0 →
    (∀ v1 ∈ Set.Ioo a0 b0,
      0 < y v1 ∧ y v1 < 2 * P.A * P.e0 / P.a ∧
      HasDerivAt y (y' v1) v1 ∧
      nmmDfDy0 P (y v1) v1 = 0 ∧
      nmmD2gDy02 P (y v1) v1 < 0) →
    StrictAntiOn (fun v1 => nmmEqF P mu (y v1) v1 v2) (Set.Ioo a0 b0)) ∧
  (∀ (P : NMMParams) (y0 v1 : ℝ),
    let gyy := nmmD2gDy02 P y0 v1
    let gvy := nmmD2gDv1Dy0 P y0 v1
    let gvv := nmmD2gDv12 P y0 v1
    (borderedHessian gyy gvy gvv).det = -gyy * (gyy * gvv - gvy ^ 2) ∧
    gyy * gvv - gvy ^ 2 = nmmPsiDeriv P y0 * gvv ∧
    (borderedHessian gyy gvy gvv).det = -gyy * nmmPsiDeriv P y0 * gvv) ∧
  (∀ (P : NMMParams) (mu y0 : ℝ),
    P.Valid → 0 < mu → mu < nmmChi P →
    let vs := critV1Star P mu y0
    let vss := critV1StarStar P mu y0
    nmmDfDy0 P y0 vs = 0 → nmmD2gDy02 P y0 vs < 0 →
    nmmPsiDeriv P y0 < 0 ∧
    (borderedHessian (nmmD2gDy02 P y0 vs) (nmmD2gDv1Dy0 P y0 vs) (nmmD2gDv12 P y0 vs)).det < 0 ∧
    0 < nmmPsiDeriv P y0 * nmmD2gDv12 P y0 vs / nmmD2gDy02 P y0 vs ∧
    nmmDfDy0 P y0 vss = 0 ∧
    nmmD2gDy02 P y0 vss < 0 ∧
    0 < (borderedHessian (nmmD2gDy02 P y0 vss) (nmmD2gDv1Dy0 P y0 vss) (nmmD2gDv12 P y0 vss)).det ∧
    nmmPsiDeriv P y0 * nmmD2gDv12 P y0 vss / nmmD2gDy02 P y0 vss < 0) ∧
  (let P := counterexNMM
   let mu : ℝ := 8
   let y0 : ℝ := 3 / 2
   let vss := critV1StarStar P mu y0
   P.Valid ∧ 0 < y0 ∧ y0 < 2 * P.A * P.e0 / P.a ∧
   0 < mu ∧ mu < nmmChi P ∧
   vss = 4 + Real.log 2 ∧
   nmmDfDy0 P y0 vss = 0 ∧
   nmmDgDv1 P mu y0 vss = 0 ∧
   nmmD2gDv12 P y0 vss = -(8 / 3) ∧
   nmmPsiDeriv P y0 = 32 / 9 ∧
   nmmD2gDy02 P y0 vss = -(352 / 9) ∧
   (borderedHessian (nmmD2gDy02 P y0 vss) (nmmD2gDv1Dy0 P y0 vss) (nmmD2gDv12 P y0 vss)).det =
     -(90112 / 243) ∧
   nmmPsiDeriv P y0 * nmmD2gDv12 P y0 vss / nmmD2gDy02 P y0 vss = 8 / 33)

/-- Statement 5: Glutamate uptake deficiency three-regime trichotomy (Sect. 4, Eqs. (19)-(20b)) —
    exact unimodality of `h(y0, v1)`, sharp necessary-and-sufficient monotonicity condition
    `C3 y0 <= v0 - mGI` with explicit Table 1 refutation of the verbatim Sect. 4 claim that
    `h` is strictly increasing on `[0, mGI]` for any `y0`, fixed-`y0^*` equivalence of
    Eqs. (20a)-(20b) under `C3 y0^* <= v0 - mGI`, and the non-circular branch-level
    three-regime trichotomy with `mu`-independent exact thresholds
    `I1_exact = 4 chi h(y(0), 0)` and `I2_exact = 4 chi h(y(mGI), mGI)`. -/
def StatementGlutamateRegimeTrichotomyAndMonotonicityErratum : Prop :=
  (∀ (P : NMMParams) (y0 : ℝ),
    P.Valid →
    let peak := P.v0 - P.C3 * y0
    StrictMonoOn (nmmH P y0) (Set.Iic peak) ∧
    StrictAntiOn (nmmH P y0) (Set.Ici peak) ∧
    nmmH P y0 peak = 1 / 4 ∧
    ∀ v1 : ℝ, nmmH P y0 v1 ≤ 1 / 4) ∧
  (∀ (P : NMMParams) (y0 mGI : ℝ),
    P.Valid → 0 < mGI →
    (StrictMonoOn (nmmH P y0) (Set.Icc 0 mGI) ↔ P.C3 * y0 ≤ P.v0 - mGI)) ∧
  (let P := table1NMM
   let mGI := table1Glia.mGI
   let y0 : ℝ := 31 / 200
   0 < y0 ∧ y0 < 2 * P.A * P.e0 / P.a ∧
   0 ≤ (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) < (1 : ℝ) ∧ (1 : ℝ) ≤ mGI ∧
   nmmH P y0 1 < nmmH P y0 (4 / 5)) ∧
  (∀ (P : NMMParams) (mu y0 mGI : ℝ),
    P.Valid → 0 < mGI → 0 < mu → mu < nmmChi P → P.C3 * y0 ≤ P.v0 - mGI →
    let I1 := 4 * nmmChi P * nmmH P y0 0
    let I2 := 4 * nmmChi P * nmmH P y0 mGI
    let vs := critV1Star P mu y0
    0 < I1 ∧ I1 < I2 ∧ I2 ≤ nmmChi P ∧
    (0 ≤ vs ∧ vs ≤ mGI ↔ I1 ≤ mu ∧ mu ≤ I2) ∧
    (vs < 0 ↔ mu < I1) ∧
    (mGI < vs ↔ I2 < mu)) ∧
  (∀ (P : NMMParams) (mu v2 mGI : ℝ) (y y' : ℝ → ℝ),
    P.Valid → 0 < mGI →
    (∀ v1 ∈ Set.Icc 0 mGI,
      0 < y v1 ∧ y v1 < 2 * P.A * P.e0 / P.a ∧
      HasDerivAt y (y' v1) v1 ∧
      nmmDfDy0 P (y v1) v1 = 0 ∧
      nmmD2gDy02 P (y v1) v1 < 0 ∧
      P.C3 * y v1 < P.v0 - v1) →
    let M := fun v1 => 4 * nmmChi P * nmmH P (y v1) v1
    let pSNIC := fun v1 => nmmEqF P mu (y v1) v1 v2
    let I1 := M 0
    let I2 := M mGI
    StrictMonoOn M (Set.Icc 0 mGI) ∧
    0 < I1 ∧ I1 < I2 ∧ I2 < nmmChi P ∧
    (mu < I1 → StrictMonoOn pSNIC (Set.Icc 0 mGI)) ∧
    (I2 < mu → StrictAntiOn pSNIC (Set.Icc 0 mGI)) ∧
    (I1 < mu → mu < I2 →
      ∃! v1s ∈ Set.Ioo 0 mGI,
        nmmDgDv1 P mu (y v1s) v1s = 0 ∧
        StrictAntiOn pSNIC (Set.Icc 0 v1s) ∧
        StrictMonoOn pSNIC (Set.Icc v1s mGI) ∧
        ∀ v1 ∈ Set.Icc 0 mGI, v1 ≠ v1s → pSNIC v1s < pSNIC v1))

theorem nonvacuous :
    table1NMM.Valid ∧
    nmmChi table1NMM = 2079 / 200 ∧
    table1NMM.a / table1NMM.A = 400 / 13 ∧
    counterexNMM.Valid ∧
    nmmChi counterexNMM = 9 ∧
    critVPlus 9 8 = 2 ∧
    critVMinus 9 8 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold table1NMM NMMParams.Valid; norm_num
  · unfold nmmChi table1NMM; norm_num
  · unfold table1NMM; norm_num
  · unfold counterexNMM NMMParams.Valid; norm_num
  · unfold nmmChi counterexNMM; norm_num
  · unfold critVPlus
    have hsq : Real.sqrt ((9 / 8 : ℝ) * (9 / 8 - 1)) = 3 / 8 := by
      rw [show (9 / 8 : ℝ) * (9 / 8 - 1) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · unfold critVMinus
    have hsq : Real.sqrt ((9 / 8 : ℝ) * (9 / 8 - 1)) = 3 / 8 := by
      rw [show (9 / 8 : ℝ) * (9 / 8 - 1) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

end BioProblems.NeuronAstrocyteHyperexcitability
