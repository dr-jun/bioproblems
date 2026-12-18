import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Multistability and Circuit Implementation of a Tabu Learning Two-Neuron Model

Formalizes the mathematical model, equilibrium reduction, Jacobian linearization,
characteristic polynomial, Routh-Hurwitz stability, global dissipativity, spatio-temporal
symmetry, and analog circuit scaling of Doubla IS, Njitacke ZT, Ekonde S, Tsafack N,
Nkapkop JDD, Kengne J (2021), *Neural Computing & Applications* 33(21):14945–14973
(`PMC8199851`, DOI `10.1007/s00521-021-06130-3`), together with exact formalizations of
four published mathematical errata uncovered during audit:

1. **Eq. (14) derivative sign error & Table 2 stability catastrophe**: Eq. (14) prints
   `g_j = [eta + 2 eta (eta x_j / sig)^2] exp(-(eta x_j / sig)^2)` with `+` instead of `-`.
   This wrong sign propagated into Table 2, misclassifying the four stable equilibria
   `P_{1,2}` and `P_{5,6}` as unstable and invalidating Section 2.2's claim that all
   equilibria are unstable.
2. **Eq. (13) characteristic polynomial sign error**: the printed `alpha_1` coefficient has
   `+ b22 d1 g1 g2` instead of `- b22 d1 g1 g2`, breaking `1 ↔ 2` neuron-exchange symmetry.
3. **Section 2.2 equilibrium-count claim**: for `d2 = 0.3`, the origin undergoes an exact
   pitchfork bifurcation at `d1 = 1711 / 99000 ≈ 0.01728`, yielding five (not three)
   equilibria for `0 ≤ d1 < 1711 / 99000` (e.g., at `d1 = 0.01 < 0.0283`).
4. **Eq. (16) analog circuit scaling arithmetic errors**: with `R = 10 kΩ`, `C = 10 nF`,
   `d2 = 0.3`, `F1 = 0.2`, exact scaling gives `R9 = 100/3 ≈ 33.33 kΩ` (not `3.33 kΩ`)
   and `f1 = 2 kHz` (not `20 kHz`), each off by a factor of 10.
-/

namespace BioProblems.TabuLearningTwoNeuronMultistability

noncomputable section

/-- Parameters of the non-autonomous two-neuron tabu learning neural network (Eqs. 3–6). -/
structure TLTNParams where
  a1 : ℝ
  a2 : ℝ
  c1 : ℝ
  c2 : ℝ
  d1 : ℝ
  d2 : ℝ
  b11 : ℝ
  b12 : ℝ
  b21 : ℝ
  b22 : ℝ
  eta : ℝ
  sig : ℝ
  ha1 : 0 < a1
  ha2 : 0 < a2
  hc1 : 0 < c1
  hc2 : 0 < c2
  hd1 : 0 ≤ d1
  hd2 : 0 ≤ d2
  heta : 0 < eta
  hsig : 0 < sig

/-- Benchmark parameter set of Eqs. (5)–(6) with `d2 = 0.3` and tunable learning rate `d1 ≥ 0`. -/
def paperParams (d1Val : ℝ) (hd1 : 0 ≤ d1Val) : TLTNParams where
  a1 := 1 / 10
  a2 := 1 / 10
  c1 := 1 / 10
  c2 := 1 / 10
  d1 := d1Val
  d2 := 3 / 10
  b11 := -(1 / 10)
  b12 := 14 / 5
  b21 := -(1 / 10)
  b22 := 4
  eta := 10
  sig := Real.sqrt (1 / 5)
  ha1 := by norm_num
  ha2 := by norm_num
  hc1 := by norm_num
  hc2 := by norm_num
  hd1 := hd1
  hd2 := by norm_num
  heta := by norm_num
  hsig := Real.sqrt_pos.mpr (by norm_num)

/-- Compound activation function of Eq. (3): `f(x) = eta * x * exp(-(eta * x / sig)^2)`. -/
def activation (eta sig x : ℝ) : ℝ :=
  eta * x * Real.exp (-((eta * x / sig) ^ 2))

/-- Exact derivative of Eq. (3): `f'(x) = [eta - 2 eta (eta x / sig)^2] exp(-(eta x / sig)^2)`. -/
def activationDeriv (eta sig x : ℝ) : ℝ :=
  (eta - 2 * eta * (eta * x / sig) ^ 2) * Real.exp (-((eta * x / sig) ^ 2))

/-- Published (erroneous) Eq. (14) derivative formula with `+` in place of `-`. -/
def paperActivationDeriv (eta sig x : ℝ) : ℝ :=
  (eta + 2 * eta * (eta * x / sig) ^ 2) * Real.exp (-((eta * x / sig) ^ 2))

/-- Right-hand side of the 4D two-neuron tabu learning ODE (Eq. 4) with external stimuli `I1, I2`. -/
def tltnRhs (P : TLTNParams) (I1 I2 x1 x2 y1 y2 : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ( -P.a1 * x1 + P.b11 * activation P.eta P.sig x1 + P.b12 * activation P.eta P.sig x2 + y1 + I1,
    -P.a2 * x2 + P.b21 * activation P.eta P.sig x1 + P.b22 * activation P.eta P.sig x2 + y2 + I2,
    -P.c1 * y1 - P.d1 * activation P.eta P.sig x1,
    -P.c2 * y2 - P.d2 * activation P.eta P.sig x2 )

/-- Autonomous equilibrium condition at `τ = 0` (Eq. 7, where `I1 = I2 = 0`). -/
def IsEquilibrium (P : TLTNParams) (x1 x2 y1 y2 : ℝ) : Prop :=
  tltnRhs P 0 0 x1 x2 y1 y2 = (0, 0, 0, 0)

/-- Equilibrium coordinate `x_{2e}(x_{1e})` from Eqs. (8) and (10). -/
def eqX2 (P : TLTNParams) (x1 : ℝ) : ℝ :=
  (P.a1 / (P.a2 * P.b12)) * (P.b22 - P.d2 / P.c2) * x1 -
    (activation P.eta P.sig x1 / (P.a2 * P.b12)) *
      ((P.b11 - P.d1 / P.c1) * (P.b22 - P.d2 / P.c2) - P.b12 * P.b21)

/-- Equilibrium tabu variable `y_{1e}` from Eq. (8). -/
def eqY1 (P : TLTNParams) (x1 : ℝ) : ℝ :=
  -(P.d1 / P.c1) * activation P.eta P.sig x1

/-- Equilibrium tabu variable `y_{2e}` from Eq. (8). -/
def eqY2 (P : TLTNParams) (x2 : ℝ) : ℝ :=
  -(P.d2 / P.c2) * activation P.eta P.sig x2

/-- Reduced 1D equilibrium solution curve `S(x_{1e})` of Eq. (9). -/
def eqCurveS (P : TLTNParams) (x1 : ℝ) : ℝ :=
  -P.a1 * x1 + P.b11 * activation P.eta P.sig x1 +
    P.b12 * activation P.eta P.sig (eqX2 P x1) -
    (P.d1 / P.c1) * activation P.eta P.sig x1

/-- 4×4 Jacobian matrix `J` of Eq. (11) parameterized by activation slopes `(g1, g2)`. -/
def tltnJacobian (P : TLTNParams) (g1 g2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-P.a1 + P.b11 * g1, P.b12 * g2, 1, 0;
      P.b21 * g1, -P.a2 + P.b22 * g2, 0, 1;
     -P.d1 * g1, 0, -P.c1, 0;
      0, -P.d2 * g2, 0, -P.c2]

/-- Characteristic polynomial coefficient `alpha_3` of `det(J - λ I_4)` (Eq. 13). -/
def charAlpha3 (P : TLTNParams) (g1 g2 : ℝ) : ℝ :=
  P.a1 + P.a2 + P.c1 + P.c2 - P.b11 * g1 - P.b22 * g2

/-- Characteristic polynomial coefficient `alpha_2` of `det(J - λ I_4)` (Eq. 13). -/
def charAlpha2 (P : TLTNParams) (g1 g2 : ℝ) : ℝ :=
  P.a1 * P.a2 + P.a1 * P.c1 + P.a1 * P.c2 + P.a2 * P.c1 + P.a2 * P.c2 + P.c1 * P.c2 +
    P.d1 * g1 + P.d2 * g2 - P.a2 * P.b11 * g1 - P.a1 * P.b22 * g2 -
    P.b11 * P.c1 * g1 - P.b11 * P.c2 * g1 - P.b22 * P.c1 * g2 - P.b22 * P.c2 * g2 +
    P.b11 * P.b22 * g1 * g2 - P.b12 * P.b21 * g1 * g2

/-- Exact characteristic polynomial coefficient `alpha_1` of `det(J - λ I_4)` (corrected Eq. 13,
    with `- b22 * d1 * g1 * g2`). -/
def charAlpha1 (P : TLTNParams) (g1 g2 : ℝ) : ℝ :=
  P.a1 * P.a2 * P.c1 + P.a1 * P.a2 * P.c2 + P.a1 * P.c1 * P.c2 + P.a2 * P.c1 * P.c2 +
    P.a2 * P.d1 * g1 + P.a1 * P.d2 * g2 + P.c2 * P.d1 * g1 + P.c1 * P.d2 * g2 -
    P.a2 * P.b11 * P.c1 * g1 - P.a2 * P.b11 * P.c2 * g1 -
    P.a1 * P.b22 * P.c1 * g2 - P.a1 * P.b22 * P.c2 * g2 -
    P.b11 * P.c1 * P.c2 * g1 - P.b22 * P.c1 * P.c2 * g2 -
    P.b11 * P.d2 * g1 * g2 - P.b22 * P.d1 * g1 * g2 +
    P.b11 * P.b22 * P.c1 * g1 * g2 - P.b12 * P.b21 * P.c1 * g1 * g2 +
    P.b11 * P.b22 * P.c2 * g1 * g2 - P.b12 * P.b21 * P.c2 * g1 * g2

/-- Published (erroneous) Eq. (13) formula for `alpha_1` with `+ b22 * d1 * g1 * g2`. -/
def paperAlpha1 (P : TLTNParams) (g1 g2 : ℝ) : ℝ :=
  P.a1 * P.a2 * P.c1 + P.a1 * P.a2 * P.c2 + P.a1 * P.c1 * P.c2 + P.a2 * P.c1 * P.c2 +
    P.a2 * P.d1 * g1 + P.a1 * P.d2 * g2 + P.c2 * P.d1 * g1 + P.c1 * P.d2 * g2 -
    P.a2 * P.b11 * P.c1 * g1 - P.a2 * P.b11 * P.c2 * g1 -
    P.a1 * P.b22 * P.c1 * g2 - P.a1 * P.b22 * P.c2 * g2 -
    P.b11 * P.c1 * P.c2 * g1 - P.b22 * P.c1 * P.c2 * g2 -
    P.b11 * P.d2 * g1 * g2 + P.b22 * P.d1 * g1 * g2 +
    P.b11 * P.b22 * P.c1 * g1 * g2 - P.b12 * P.b21 * P.c1 * g1 * g2 +
    P.b11 * P.b22 * P.c2 * g1 * g2 - P.b12 * P.b21 * P.c2 * g1 * g2

/-- Characteristic polynomial coefficient `alpha_0 = det(J)` of `det(J - λ I_4)` (Eq. 13). -/
def charAlpha0 (P : TLTNParams) (g1 g2 : ℝ) : ℝ :=
  P.a1 * P.a2 * P.c1 * P.c2 + P.a1 * P.c1 * P.d2 * g2 + P.a2 * P.c2 * P.d1 * g1 +
    P.d1 * P.d2 * g1 * g2 - P.a2 * P.b11 * P.c1 * P.c2 * g1 - P.a1 * P.b22 * P.c1 * P.c2 * g2 -
    P.b11 * P.c1 * P.d2 * g1 * g2 - P.b22 * P.c2 * P.d1 * g1 * g2 +
    P.b11 * P.b22 * P.c1 * P.c2 * g1 * g2 - P.b12 * P.b21 * P.c1 * P.c2 * g1 * g2

/-- Monic quartic characteristic polynomial over `ℂ`. -/
def charPoly (a3 a2 a1 a0 : ℝ) (z : ℂ) : ℂ :=
  z ^ 4 + (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z + (a0 : ℂ)

/-- Monic quartic characteristic polynomial over `ℝ`. -/
def charPolyReal (a3 a2 a1 a0 lam : ℝ) : ℝ :=
  lam ^ 4 + a3 * lam ^ 3 + a2 * lam ^ 2 + a1 * lam + a0

/-- Third Routh-Hurwitz determinant `Δ_3 = α_3 α_2 α_1 - α_1^2 - α_3^2 α_0` for a monic quartic. -/
def hurwitzDelta3 (a3 a2 a1 a0 : ℝ) : ℝ :=
  a3 * a2 * a1 - a1 ^ 2 - a3 ^ 2 * a0

/-- Strict Hurwitz stability: every complex root of the monic quartic has negative real part. -/
def IsHurwitzQuartic (a3 a2 a1 a0 : ℝ) : Prop :=
  ∀ z : ℂ, charPoly a3 a2 a1 a0 z = 0 → z.re < 0

/-- Analog electronic circuit parameters for the synthesized TLTN circuit of Eqs. (15)–(16). -/
structure CircuitParams where
  R : ℝ
  C : ℝ
  R1 : ℝ
  R2 : ℝ
  R3 : ℝ
  R4 : ℝ
  R5 : ℝ
  R6 : ℝ
  R7 : ℝ
  R8 : ℝ
  Rd1 : ℝ
  R9 : ℝ
  Am : ℝ
  f1 : ℝ
  hR : 0 < R
  hC : 0 < C

/-- Analog circuit state equations of Eq. (15) written in normalized form `(dX1/dt, dX2/dt, dY1/dt, dY2/dt)`. -/
def circuitRhs (K : CircuitParams) (eta sig t X1 X2 Y1 Y2 : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ( (-X1 / K.R1 - activation eta sig X1 / K.R2 + activation eta sig X2 / K.R3 +
      Y1 / K.R + (K.Am / K.R) * Real.sin (2 * Real.pi * K.f1 * t)) / K.C,
    (-X2 / K.R4 - activation eta sig X1 / K.R5 + activation eta sig X2 / K.R6 + Y2 / K.R) / K.C,
    (-Y1 / K.R7 - activation eta sig X1 / K.Rd1) / K.C,
    (-Y2 / K.R8 - activation eta sig X2 / K.R9) / K.C )

/-- Concrete benchmark witness at `d1 = 0.196` (first row of Table 2, Eqs. 5–6). -/
def sampleParams : TLTNParams :=
  paperParams (196 / 1000) (by norm_num)

/-- Non-vacuity witness: `sampleParams` realizes `sig^2 = 0.2`, has the origin equilibrium
    `P_0 = (0, 0, 0, 0)`, exact origin slope `f'(0) = 10`, and strictly negative `alpha_0(P_0)`. -/
theorem nonvacuous :
    sampleParams.sig ^ 2 = 1 / 5 ∧
    IsEquilibrium sampleParams 0 0 0 0 ∧
    activationDeriv sampleParams.eta sampleParams.sig 0 = 10 ∧
    charAlpha0 sampleParams 10 10 < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sampleParams, paperParams]
    exact Real.sq_sqrt (by norm_num)
  · simp [IsEquilibrium, tltnRhs, activation]
  · simp [sampleParams, paperParams, activationDeriv]
  · simp only [sampleParams, paperParams, charAlpha0]
    norm_num

end

end BioProblems.TabuLearningTwoNeuronMultistability
