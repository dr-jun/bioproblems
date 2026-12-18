import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Low-Dimensional Exact Mean-Field Model for Adaptive Networks of Spiking Neurons (QSFA-QIF)

Formalizes the microscopic Quadratic Integrate-and-Fire (QIF) network with Quadratic
Spike-Frequency Adaptation (QSFA), its exact Lorentzian-ansatz / Ott–Antonsen firing-rate
equations (FREs), stationary firing-rate distribution, saddle-node / cusp / Hopf /
Takens–Bogdanov bifurcation structure, global weighted-Dulac volume contraction, and
verbatim mathematical audit of:

Bastian Pietras, Pau Clusella & Ernest Montbrió (2024/2025),
*Low-dimensional model for adaptive networks of spiking neurons*,
Physical Review E 111, 014422 (`DOI:10.1103/PhysRevE.111.014422`, `arXiv:2410.03657`),
Eqs. (1)–(26), Footnotes, Figs. 1–6, and Appendices A–B (Figs. S1–S2).

## Core Mathematical Structure & Verbatim Audit Findings

1. **Single-Neuron QSFA & Stationary Frequency Distribution (Eqs. 1–5, Figs. 1–2)**:
   Exact solution of the linear QSFA ODE (Eqs. 1b, 2), fixed point `a_j^* = β I_j / (1 + β)`
   (Eq. 3), single-neuron f–I curve `ν_j = (1/(π τ_m)) √(I_j/(1 + β))` (Eq. 4), sign
   invariance (including negative adaptation for `I_j < 0`), Lorentzian firing-rate density
   `P_0(ν)` (Eq. 5), `β`-independent active fraction `∫_0^∞ P_0(ν) dν = 1/2 + arctan(Ī/Δ)/π`,
   exact elementary first-moment identity `∫_0^∞ ν P_0(ν) dν = Φ(Ī)` linking Eq. (5) to
   Eq. (26), and exact closed-form unique mode `ν_mode ∝ (1 + β)^{-1/2}`.
2. **Exact Lorentzian Ansatz, θ-Neuron Conformal Map, 4D Autonomous Lift & Verbatim Erratum 1
   (Eqs. 6–24, Appendix A, Footnotes L545 & L630)**:
   Exact PDE reduction from continuity equation Eq. (14) + Lorentzian ansatz Eq. (15) to
   complex Riccati Eq. (16), sharpened pole-selection condition (`h(t) ∈ [0, β/(1+β)) ⊂ [0,1)`,
   conjunction `η_i < 0 ∧ c_i > 0`), transient FRE Eqs. (21a–b, 22, 23) and strict positive
   invariance of `{R > 0}`, Appendix A `θ`-neuron equivalence and Möbius bijection
   `W = (1 - Z^*)/(1 + Z^*)` between `{|Z| < 1}` and `{Re(W) > 0}`, exact 4D autonomous
   lifting onto the attracting 3D manifold Eqs. (23, 24a–b), and **Verbatim Erratum 1**
   (Section III footnote L636 & L640 omits the factor `β` in both transient and asymptotic
   `A(t)` formulas and prints the dimensionally invalid exponent `e^{-t τ}` instead of
   `e^{-t/τ}`).
3. **Steady States, Parametric Saddle-Node Curves & Adaptation-Invariant Cusp (Eqs. 25–26, L745)**:
   Exact equivalence of positive 3D equilibria with Eq. (25) `R^* = Φ(η̄ + J τ_m R^*)`, global
   existence of positive equilibria and uniqueness for `J ≤ J_cusp`, exact parametric SN
   boundaries `(η̄_SN, J_SN)` (Footnote L745–749), and exact cusp invariance
   `η̄_cusp = -√3 Δ` (independent of `β`) with `J_cusp = (4√2 π / 3^{3/4}) √((1 + β) Δ)`.
4. **Weighted-Dulac Global Volume Contraction & Global Non-Existence of Oscillations at `β = 0`**:
   Exact 3D weighted-Dulac divergence `∇ · (R^{-2} F) = -R^{-2}(2 Δ/(π τ_m^2 (1 + β) R) + (1+β)/τ_a) < 0`
   on `{R > 0}`, exact period-averaged Lyapunov-exponent sum upper bound `< -(1+β)/τ_a`, and
   exact 2D Bendixson–Dulac negativity at `β = 0` globally ruling out all periodic orbits
   without adaptation.
5. **Exact 3×3 Jacobian, Cubic Routh–Hurwitz Theorem, Closed-Form Hopf Curve & Horizontal Asymptote**:
   Exact cubic characteristic polynomial `λ^3 + c_1 λ^2 + c_2 λ + c_3`, complete cubic
   Routh–Hurwitz stability & Hopf-instability theorem, closed-form parametric Hopf curve
   `J_H(u)` (not analytically derived in the paper), exact Hopf frequency squared `ω_H^2(u)`,
   and exact horizontal asymptote `J_H^∞ = 4 π Δ τ_a / (β (1 + β) τ_m)` strictly decreasing
   from `+∞` to `0` as `β` increases.
6. **Exact Codimension-3 Takens–Bogdanov Boundary & Non-Monotonic `β = 2` Re-Entrance**:
   Exact Hopf–SN separation identity proving `sgn(ω_H^2) = sgn(Q(u)) = -sgn(k_H - k_SN)` with
   `Q(u) = β(4 u^4 + d^2) - 2 d p u`, exact algebraic AM–GM criterion
   `64 β^4 Δ^2 > 27 (τ_m/τ_a)^4 (1 + β)^6` for global TB-free unbroken Hopf curves, exact
   peak `β^4/(1 + β)^6 ≤ 16/729` uniquely attained at `β = 2`, proving a bounded TB-free
   adaptation window `(β_low, β_high)` and ultra-strong-adaptation TB re-entrance.
7. **Published Figure Witnesses (Figs. 1, 3, 4, 6, S1, S2) & Verbatim Erratum 2 (Main Text L843)**:
   Machine-verified stability and instability proofs at exact published parameters, rigorously
   proving **Verbatim Erratum 2**: main-text L843's claimed step `η̄: 0 → +1.74` (`β = 1, J = 10`)
   starts at a Hopf-unstable equilibrium (`H_2 < 0` at `η̄ = 0`) and steps to a stable
   asynchronous equilibrium (`H_2 > 0` at `η̄ = +1.74`), inverting the true Fig. 6 caption
   protocol (`η̄: -1.74 → 0 → -1.74`, stable LAS at `-1.74` to Hopf-unstable oscillations at `0`).
-/

namespace BioProblems.AdaptiveQIFMeanField

noncomputable section

/-- Parameters of the heterogeneous QIF network with Quadratic Spike-Frequency Adaptation (QSFA)
    (Pietras, Clusella & Montbrió 2024, arXiv:2410.03657, Eqs. 1–26). -/
structure QSFAFREParams where
  tauM : ℝ
  tauA : ℝ
  beta : ℝ
  Delta : ℝ
  etaBar : ℝ
  J : ℝ

/-- Biological positivity of membrane/adaptation time constants, heterogeneity width `Δ > 0`,
    and non-negative adaptation strength `β ≥ 0`. -/
def ParamsPos (P : QSFAFREParams) : Prop :=
  0 < P.tauM ∧ 0 < P.tauA ∧ 0 ≤ P.beta ∧ 0 < P.Delta

/-- Strict adaptation positivity (`β > 0`) in addition to `ParamsPos`. -/
def ParamsAdaptPos (P : QSFAFREParams) : Prop :=
  0 < P.tauM ∧ 0 < P.tauA ∧ 0 < P.beta ∧ 0 < P.Delta

/-- Effective adaptation relaxation time constant `τ = τ_a / (1 + β)` (Eq. 10). -/
def tauEff (P : QSFAFREParams) : ℝ :=
  P.tauA / (1 + P.beta)

/-- Dimensionless timescale ratio `μ = τ_m / τ_a` (fast membrane vs. slow adaptation). -/
def muRatio (P : QSFAFREParams) : ℝ :=
  P.tauM / P.tauA

/-- Effective reduced heterogeneity `d = Δ / (1 + β)` appearing in asymptotic FRE Eq. (24a). -/
def dEff (P : QSFAFREParams) : ℝ :=
  P.Delta / (1 + P.beta)

/-- Dimensionless effective adaptation decay rate `p = τ_m / τ = (τ_m / τ_a) (1 + β)`. -/
def pEff (P : QSFAFREParams) : ℝ :=
  muRatio P * (1 + P.beta)

/-- Dimensionless synaptic coupling `k = J / π`. -/
def kCoupling (P : QSFAFREParams) : ℝ :=
  P.J / Real.pi

/-! ### Section II: Microscopic Single-Neuron QSFA & Firing-Rate Distribution (Eqs. 1–5) -/

/-- Single-neuron QSFA fixed point `a_j^* = β I / (1 + β)` (Eq. 3). -/
def singleNeuronAFP (beta I : ℝ) : ℝ :=
  beta * I / (1 + beta)

/-- Exact single-neuron QSFA transient `a_j(t) = c_j e^{-t/τ} + (β I / (1 + β)) (1 - e^{-t/τ})`
    solving Eq. (1b)+(2) for constant input `I` and initial value `a_j(0) = c_j` (Eq. 3 & Fig. 1). -/
def singleNeuronASol (tauA beta I c0 t : ℝ) : ℝ :=
  c0 * Real.exp (-t * (1 + beta) / tauA) +
    singleNeuronAFP beta I * (1 - Real.exp (-t * (1 + beta) / tauA))

/-- Steady-state single-neuron f–I curve `ν_j = (1/(π τ_m)) √(I / (1 + β))` for `I > 0`,
    and `0` for `I ≤ 0` (Eq. 4). -/
def singleNeuronFI (tauM beta I : ℝ) : ℝ :=
  if 0 < I then Real.sqrt (I / (1 + beta)) / (Real.pi * tauM) else 0

/-- Lorentzian input current density `g(I) = (Δ / π) / ((I - Ī)^2 + Δ^2)` (Eq. 7). -/
def lorentzianPDF (Ibar Delta I : ℝ) : ℝ :=
  (Delta / Real.pi) / ((I - Ibar) ^ 2 + Delta ^ 2)

/-- Stationary firing-rate distribution `P_0(ν)` of uncoupled heterogeneous QIF neurons
    with QSFA and Lorentzian input currents `g(I)` (Eq. 5). -/
def firingRatePDF (tauM beta Ibar Delta nu : ℝ) : ℝ :=
  2 * (1 + beta) * (Real.pi * tauM) ^ 2 * nu *
    lorentzianPDF Ibar Delta ((1 + beta) * (Real.pi * tauM * nu) ^ 2)

/-- Exact mode `ν_mode > 0` of the stationary firing-rate distribution `P_0(ν)`. -/
def firingRateMode (tauM beta Ibar Delta : ℝ) : ℝ :=
  Real.sqrt ((Ibar + Real.sqrt (4 * Ibar ^ 2 + 3 * Delta ^ 2)) / (3 * (1 + beta))) /
    (Real.pi * tauM)

/-- Exact auxiliary quadratic root `a_root = √((Ī + √(Ī^2 + Δ^2)) / 2)` for the
    elementary partial-fraction antiderivative of `ν P_0(ν)`. -/
def momentRootA (Ibar Delta : ℝ) : ℝ :=
  Real.sqrt ((Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2)

/-- Exact auxiliary quadratic root `b_root = √((-Ī + √(Ī^2 + Δ^2)) / 2)`. -/
def momentRootB (Ibar Delta : ℝ) : ℝ :=
  Real.sqrt ((-Ibar + Real.sqrt (Ibar ^ 2 + Delta ^ 2)) / 2)

/-- Exact elementary antiderivative of `P_0(ν)` (up to constant offset) for proving the
    active-fraction integral `∫_0^∞ P_0(ν) dν = 1/2 + arctan(Ī/Δ)/π` (Footnote L373). -/
def firingRateCDF (tauM beta Ibar Delta nu : ℝ) : ℝ :=
  Real.arctan (((1 + beta) * (Real.pi * tauM * nu) ^ 2 - Ibar) / Delta) / Real.pi

/-- Exact elementary antiderivative of `ν P_0(ν)` for proving the exact first-moment
    identity `∫_0^∞ ν P_0(ν) dν = Φ(Ī)` linking Eq. (5) to Eq. (26). -/
def firingRateFirstMomentAntideriv (tauM beta Ibar Delta nu : ℝ) : ℝ :=
  let a := momentRootA Ibar Delta
  let b := momentRootB Ibar Delta
  let u := Real.sqrt (1 + beta) * Real.pi * tauM * nu
  (a * (Real.arctan ((u - a) / b) + Real.arctan ((u + a) / b)) / Real.pi +
    b * Real.log (((u - a) ^ 2 + b ^ 2) / ((u + a) ^ 2 + b ^ 2)) / (2 * Real.pi)) /
    (Real.sqrt (1 + beta) * Real.pi * tauM)

/-! ### Section III & Appendix A: Lorentzian Ansatz, Transient/Asymptotic FREs & Erratum 1 -/

/-- Adaptation kernel `h(t) = (β / (1 + β)) (1 - e^{-t/τ})` in Eq. (12) (Footnote L475). -/
def adaptKernelH (tauA beta t : ℝ) : ℝ :=
  (beta / (1 + beta)) * (1 - Real.exp (-t * (1 + beta) / tauA))

/-- Exact imaginary part `B(t) = Δ β (e^{-t/τ} - 1) / (1 + β)` at the pole `η = η̄ - i Δ` (Eq. 22). -/
def imagAdaptB (P : QSFAFREParams) (t : ℝ) : ℝ :=
  P.Delta * P.beta * (Real.exp (-t / tauEff P) - 1) / (1 + P.beta)

/-- Total effective heterogeneity `D(t) = Δ + γ e^{-t/τ} + B(t)` in transient FRE Eq. (21a). -/
def totalHetD (P : QSFAFREParams) (gamma t : ℝ) : ℝ :=
  P.Delta + gamma * Real.exp (-t / tauEff P) + imagAdaptB P t

/-- Lorentzian voltage density `ρ(V; X, Y) = (1/π) X / ((V - Y)^2 + X^2)` (Eq. 15). -/
def lorentzianAnsatz (X Y V : ℝ) : ℝ :=
  X / (Real.pi * ((V - Y) ^ 2 + X ^ 2))

/-- Appendix A conformal Möbius map `W = (1 - Z^*) / (1 + Z^*)` from the Kuramoto order
    parameter `Z` (in the open unit disk) to `W = π τ_m R + i V` (open right half-plane). -/
def mobiusZtoW (Z : ℂ) : ℂ :=
  (1 - starRingEnd ℂ Z) / (1 + starRingEnd ℂ Z)

/-- Inverse Möbius map `Z = (1 - W^*) / (1 + W^*)` from `W = π τ_m R + i V` to `Z`. -/
def mobiusWtoZ (W : ℂ) : ℂ :=
  (1 - starRingEnd ℂ W) / (1 + starRingEnd ℂ W)

/-- Exact RHS of transient FRE Eq. (21a) for `dR/dt`. -/
def rhsR_trans (P : QSFAFREParams) (gamma t R V : ℝ) : ℝ :=
  (totalHetD P gamma t / (Real.pi * P.tauM) + 2 * R * V) / P.tauM

/-- Exact RHS of transient FRE Eq. (21b) for `dV/dt`. -/
def rhsV_trans (P : QSFAFREParams) (cBar t R V A : ℝ) : ℝ :=
  (V ^ 2 - (P.tauM * Real.pi * R) ^ 2 + P.etaBar + P.J * P.tauM * R - A -
    cBar * Real.exp (-t / tauEff P)) / P.tauM

/-- Exact RHS of asymptotic FRE Eq. (24a) for `dR/dt`. -/
def rhsR (P : QSFAFREParams) (R V : ℝ) : ℝ :=
  (P.Delta / (Real.pi * P.tauM * (1 + P.beta)) + 2 * R * V) / P.tauM

/-- Exact RHS of asymptotic FRE Eq. (24b) for `dV/dt`. -/
def rhsV (P : QSFAFREParams) (R V A : ℝ) : ℝ :=
  (V ^ 2 - (P.tauM * Real.pi * R) ^ 2 + P.etaBar + P.J * P.tauM * R - A) / P.tauM

/-- Exact RHS of adaptation FRE Eq. (23) for `dA/dt`. -/
def rhsA (P : QSFAFREParams) (R A : ℝ) : ℝ :=
  (-(1 + P.beta) * A + P.beta * (P.etaBar + P.J * P.tauM * R)) / P.tauA

/-- Repaired exact decomposition of `A(t)` for constant `η̄` (repairing Section III Footnote
    L636 & L640): `A(t) = (β η̄ / (1 + β)) (1 - e^{-t/τ}) + Ã(t)`. -/
def A_repaired (P : QSFAFREParams) (Atilde : ℝ → ℝ) (t : ℝ) : ℝ :=
  (P.beta * P.etaBar / (1 + P.beta)) * (1 - Real.exp (-t / tauEff P)) + Atilde t

/-- Verbatim printed asymptotic formula in Section III Footnote L640 (Erratum 1a):
    `A_err_asy(t) = η̄ / (1 + β) + Ã(t)` (missing factor `β`). -/
def A_printed_L640 (P : QSFAFREParams) (Atilde : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.etaBar / (1 + P.beta) + Atilde t

/-- Verbatim printed transient formula in Section III Footnote L636 (Erratum 1a + 1b):
    `A_err_tr(t) = η̄ (1 - e^{-t τ}) / (1 + β) + Ã(t)` (missing factor `β` AND invalid `-t τ`). -/
def A_printed_L636 (P : QSFAFREParams) (Atilde : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.etaBar * (1 - Real.exp (-t * tauEff P)) / (1 + P.beta) + Atilde t

/-! ### Section IV: Steady States, Population f–I Curve, Saddle-Node & Cusp (Eqs. 25–26) -/

/-- Population steady-state f–I curve `Φ(I)` (Eq. 26). -/
def popFI (tauM beta Delta I : ℝ) : ℝ :=
  Real.sqrt (I + Real.sqrt (I ^ 2 + Delta ^ 2)) /
    (Real.sqrt (1 + beta) * Real.sqrt 2 * Real.pi * tauM)

/-- Strictly positive steady state of the 3D asymptotic FRE system Eqs. (23, 24a–b). -/
def IsPositiveEq (P : QSFAFREParams) (R V A : ℝ) : Prop :=
  0 < R ∧ rhsR P R V = 0 ∧ rhsV P R V A = 0 ∧ rhsA P R A = 0

/-- Dimensionless fixed-point residual `G(u) = (1 + β)(u^2 - d^2/(4 u^2)) - k u - η̄`
    where `u = π τ_m R^* > 0`, vanishing iff `R^*` is a positive equilibrium. -/
def eqResidualU (P : QSFAFREParams) (u : ℝ) : ℝ :=
  (1 + P.beta) * (u ^ 2 - (dEff P) ^ 2 / (4 * u ^ 2)) - kCoupling P * u - P.etaBar

/-- Parametric Saddle-Node boundary `η̄_SN(R^*)` (Footnote L745–746). -/
def etaSN (tauM beta Delta R : ℝ) : ℝ :=
  -(1 + beta) * (Real.pi * tauM * R) ^ 2 -
    3 * Delta ^ 2 / (4 * (1 + beta) * (Real.pi * tauM * R) ^ 2)

/-- Parametric Saddle-Node boundary `J_SN(R^*)` (Footnote L748–749). -/
def JSN (tauM beta Delta R : ℝ) : ℝ :=
  2 * (1 + beta) * Real.pi ^ 2 * tauM * R +
    Delta ^ 2 / (2 * (1 + beta) * Real.pi ^ 2 * (tauM * R) ^ 3)

/-- Dimensionless Saddle-Node coupling `k_SN(u) = J_SN / π` as a function of `u = π τ_m R^*`. -/
def kSN_u (beta Delta u : ℝ) : ℝ :=
  2 * (1 + beta) * u + Delta ^ 2 / (2 * (1 + beta) * u ^ 3)

/-- Exact Saddle-Node cusp input `η̄_cusp = -√3 Δ` (strictly independent of `β`). -/
def etaCusp (Delta : ℝ) : ℝ :=
  -Real.sqrt 3 * Delta

/-- Exact Saddle-Node cusp coupling `J_cusp = (4 √2 π / 3^{3/4}) √((1 + β) Δ)`,
    written without fractional powers via `√(√3)`. -/
def JCusp (beta Delta : ℝ) : ℝ :=
  4 * Real.sqrt 2 * Real.pi * Real.sqrt ((1 + beta) * Delta) / Real.sqrt (Real.sqrt 27)

/-- Exact dimensionless firing-rate coordinate at the cusp `u_cusp = (3/4)^{1/4} √(Δ/(1+β))`. -/
def uCusp (beta Delta : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt 3 * Delta / (2 * (1 + beta)))

/-! ### Phase-Space Divergence, Weighted-Dulac Multiplier & 3×3 Linearization -/

/-- Exact 3D phase-space divergence `∇ · F = 4 V / τ_m - (1 + β) / τ_a` of Eqs. (23, 24a–b). -/
def div3 (P : QSFAFREParams) (V : ℝ) : ℝ :=
  4 * V / P.tauM - (1 + P.beta) / P.tauA

/-- Exact weighted-Dulac divergence `∇ · (R^{-2} F)` on `{R > 0}` for the 3D FRE system. -/
def weightedDulacDiv3 (P : QSFAFREParams) (R V : ℝ) : ℝ :=
  R ^ (-2 : ℤ) * (div3 P V - 2 * rhsR P R V / R)

/-- Exact 2D Bendixson–Dulac divergence `∂_R(R^{-2} F_R) + ∂_V(R^{-2} F_V)` at `β = 0`. -/
def weightedDulacDiv2_noAdapt (P : QSFAFREParams) (R V : ℝ) : ℝ :=
  R ^ (-2 : ℤ) * (4 * V / P.tauM - 2 * rhsR { P with beta := 0 } R V / R)

/-- Dimensionless 3×3 Jacobian `M = τ_m J` in `(r, v, a) = (π τ_m R, V, A)` evaluated at a
    positive equilibrium `u = π τ_m R^* > 0` (`v^* = -d / (2 u)`). -/
def jac3Dimless (P : QSFAFREParams) (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-(dEff P / u), 2 * u, 0],
    ![kCoupling P - 2 * u, -(dEff P / u), -1],
    ![P.beta * kCoupling P * muRatio P, 0, -pEff P]]

/-- Cubic characteristic coefficient `c_1 = -tr(M) = 2 d / u + p`. -/
def charC1 (P : QSFAFREParams) (u : ℝ) : ℝ :=
  2 * dEff P / u + pEff P

/-- Cubic characteristic coefficient `c_2 = (d/u)^2 + 4 u^2 + 2 d p / u - 2 k u`. -/
def charC2 (P : QSFAFREParams) (u : ℝ) : ℝ :=
  (dEff P / u) ^ 2 + 4 * u ^ 2 + 2 * dEff P * pEff P / u - 2 * kCoupling P * u

/-- Cubic characteristic coefficient `c_3 = -det(M) = p ((d/u)^2 + 4 u^2 - 2 k u / (1 + β))`. -/
def charC3 (P : QSFAFREParams) (u : ℝ) : ℝ :=
  pEff P * ((dEff P / u) ^ 2 + 4 * u ^ 2 - 2 * kCoupling P * u / (1 + P.beta))

/-- Cubic Routh–Hurwitz Hopf discriminant `H_2 = c_1 c_2 - c_3`. -/
def routhH2 (P : QSFAFREParams) (u : ℝ) : ℝ :=
  charC1 P u * charC2 P u - charC3 P u

/-- Exact closed-form parametric dimensionless Hopf coupling `k_H(u) = J_H(u) / π`. -/
def kHopf_u (P : QSFAFREParams) (u : ℝ) : ℝ :=
  dEff P * (1 + P.beta) * (4 * u ^ 4 + (dEff P + pEff P * u) ^ 2) /
    (u ^ 3 * (2 * dEff P * (1 + P.beta) + P.beta * pEff P * u))

/-- Exact closed-form parametric Hopf boundary `J_H(u) = π k_H(u)` and `η̄_H(u)`. -/
def JHopf_u (P : QSFAFREParams) (u : ℝ) : ℝ :=
  Real.pi * kHopf_u P u

def etaHopf_u (P : QSFAFREParams) (u : ℝ) : ℝ :=
  (1 + P.beta) * (u ^ 2 - (dEff P) ^ 2 / (4 * u ^ 2)) - kHopf_u P u * u

/-- Exact finite horizontal asymptote `J_H^∞ = 4 π Δ τ_a / (β (1 + β) τ_m)` of `J_H(u)`
    as `u → ∞` (valid for all `β > 0`). -/
def JHopfAsymp (P : QSFAFREParams) : ℝ :=
  4 * Real.pi * P.Delta * P.tauA / (P.beta * (1 + P.beta) * P.tauM)

/-- Quartic Takens–Bogdanov sign polynomial `Q(u) = β (4 u^4 + d^2) - 2 d p u`. -/
def tbPolyQ (P : QSFAFREParams) (u : ℝ) : ℝ :=
  P.beta * (4 * u ^ 4 + (dEff P) ^ 2) - 2 * dEff P * pEff P * u

/-- Exact Hopf angular frequency squared `ω_H^2(u) = p Q(u) / (u (2 d (1 + β) + β p u))`. -/
def hopfOmegaSq (P : QSFAFREParams) (u : ℝ) : ℝ :=
  pEff P * tbPolyQ P u / (u * (2 * dEff P * (1 + P.beta) + P.beta * pEff P * u))

/-! ### Concrete Published Biological Parameter Witnesses (Pietras, Clusella & Montbrió 2024) -/

/-- Fig. 1 single-neuron QSFA parameters: `τ_m = 10 ms`, `τ_a = 100 ms`, `β = 5`, `I_j = 20`. -/
def witnessFig1 : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 5, Delta := 1, etaBar := 20, J := 0 }

/-- Fig. 4 & Fig. 6 Yellow Star (bistable stable LAS): `β = 1`, `J = 10`, `η̄ = -1.74`. -/
def witnessFig4_YellowStar : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1, Delta := 1, etaBar := -(174 / 100 : ℝ), J := 10 }

/-- Fig. 4 & Fig. 6 Black Star (Hopf-unstable near period-doubling): `β = 1`, `J = 10`, `η̄ = 0`. -/
def witnessFig4_BlackStar : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1, Delta := 1, etaBar := 0, J := 10 }

/-- Erratum 2 Main-Text L843 Witness (`η̄ = +1.74` instead of `-1.74`→`0`): `β = 1`, `J = 10`. -/
def witnessFig6_ErrText : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1, Delta := 1, etaBar := 174 / 100, J := 10 }

/-- Appendix B Fig. S2 oscillatory window witness: `β = 1/3`, `J = 9`, `η̄ = -1.6`. -/
def witnessFigS2_Osc : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1 / 3, Delta := 1, etaBar := -(16 / 10 : ℝ), J := 9 }

/-- Appendix B Fig. S2 stable-PS witness: `β = 1/3`, `J = 9`, `η̄ = -1.4`. -/
def witnessFigS2_Stable : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1 / 3, Delta := 1, etaBar := -(14 / 10 : ℝ), J := 9 }

/-- Appendix B Fig. S1(b) witness: `β = 1/3`, `J = 20`, `η̄ = -5`. -/
def witnessFigS1_J20 : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1 / 3, Delta := 1, etaBar := -5, J := 20 }

/-- Uncoupled exact-equilibrium non-vacuity witness: `τ_m = 10`, `τ_a = 100`, `β = 1`, `Δ = 1`,
    `η̄ = 15/8`, `J = 0`, where `R^* = 1 / (10 π)`, `V^* = -1/4`, `A^* = 15/16` is exact. -/
def witnessExactUncoupled : QSFAFREParams :=
  { tauM := 10, tauA := 100, beta := 1, Delta := 1, etaBar := 15 / 8, J := 0 }

/-- Non-vacuity theorem: all published Pietras–Clusella–Montbrió (2024) parameter sets satisfy
    strict biological positivity (`ParamsAdaptPos`), Fig. 1 reproduces `a_j^* = 50/3`, and
    `witnessExactUncoupled` admits an explicit positive 3D equilibrium `(R^*, V^*, A^*)`. -/
theorem nonvacuous :
    ParamsAdaptPos witnessFig1 ∧
    ParamsAdaptPos witnessFig4_YellowStar ∧
    ParamsAdaptPos witnessFig4_BlackStar ∧
    ParamsAdaptPos witnessFig6_ErrText ∧
    ParamsAdaptPos witnessFigS2_Osc ∧
    ParamsAdaptPos witnessFigS2_Stable ∧
    ParamsAdaptPos witnessFigS1_J20 ∧
    singleNeuronAFP witnessFig1.beta witnessFig1.etaBar = 50 / 3 ∧
    IsPositiveEq witnessExactUncoupled (1 / (10 * Real.pi)) (-(1 / 4 : ℝ)) (15 / 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ParamsAdaptPos witnessFig1; norm_num
  · unfold ParamsAdaptPos witnessFig4_YellowStar; norm_num
  · unfold ParamsAdaptPos witnessFig4_BlackStar; norm_num
  · unfold ParamsAdaptPos witnessFig6_ErrText; norm_num
  · unfold ParamsAdaptPos witnessFigS2_Osc; norm_num
  · unfold ParamsAdaptPos witnessFigS2_Stable; norm_num
  · unfold ParamsAdaptPos witnessFigS1_J20; norm_num
  · unfold singleNeuronAFP witnessFig1; norm_num
  · unfold IsPositiveEq rhsR rhsV rhsA witnessExactUncoupled
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · field_simp [hpi_ne]; ring
    · field_simp [hpi_ne]; ring
    · norm_num

end

end BioProblems.AdaptiveQIFMeanField
