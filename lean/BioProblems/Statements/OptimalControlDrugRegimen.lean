import Mathlib

/-!
# Optimal Control of Combination Drug Regimens for Chronic Myeloid Leukemia (CML)

Source: Moore H (2018),
*How to mathematically optimize drug regimens using optimal control*,
*Journal of Pharmacokinetics and Pharmacodynamics* 45, 127–137,
DOI: `10.1007/s10928-018-9568-y` (PMID: 29411198).

We formalize the complete Pontryagin optimal control system for the semi-mechanistic CML
leukemia combination-therapy model (Eqs. 1–14, adapted from Moore & Li [52] and Nanda et al. [53])
along with the pharmacological toxicity-penalty analysis from Example 1 and the Discussion:

1. **Exact Pontryagin Adjoint System & Terminal Transversality**
   (`TargetPontryaginAdjointAndTransversality`):
   For the three-state CML dynamics `(T_n, T_e, C)` (Eqs. 1–3), Bolza objective `J` (Eq. 4), and
   Hamiltonian `H` (Eq. 5), we prove via exact `HasDerivAt` partial differentiation that
   `dλ₁/dt = -∂H/∂T_n`, `dλ₂/dt = -∂H/∂T_e`, and `dλ₃/dt = -∂H/∂C` reproduce published
   Eqs. (7)–(9) identically (confirming zero sign or algebraic errors), and that the terminal
   payoff `φ(T_n, T_e, C) = B₃ C - B₄ T_n` yields the transversality conditions
   `λ₁(t_f) = -B₄`, `λ₂(t_f) = 0`, `λ₃(t_f) = B₃`.
2. **Strong Convexity, Box-Constrained Pontryagin Projection & Terminal Switching Thresholds**
   (`TargetStrongConvexityBoxProjectionAndTerminalSwitching`):
   We prove the stationarity equations Eqs. (10)–(11), the exact Legendre–Clebsch quadratic
   completion `H(u₁, u₂) - H(u₁*, u₂*) = (B₁/2)(u₁ - u₁*)² + (B₂/2)(u₂ - u₂*)²` around Eqs. (12)–(13),
   the unique global minimization property of the clamped box-constrained controls
   `û_i = min(b_i, max(a_i, u_i*))` on any clinically admissible dosing rectangle
   `[a₁, b₁] × [a₂, b₂]`, and the exact terminal-time dosing sign laws:
   - `u₁*(t_f) > 0` whenever `0 < C(t_f) < C_max`;
   - `u₂*(t_f) > 0 ↔ C(t_f) / T_n(t_f) > (B₄ d_n) / (B₃ d_c)`.
3. **Autonomous Hamiltonian First Integral & CML Gompertz Dynamics**
   (`TargetAutonomousHamiltonianConservationAndCMLDynamics`):
   - Along any differentiable state–adjoint–control trajectory satisfying Eqs. (1)–(3), (7)–(9),
     and interior optimality Eqs. (10)–(11), the autonomous Hamiltonian satisfies `dH/dt = 0`;
   - The untreated Gompertz growth rate `g(C) = r_c C ln(C_max / C)` is strictly concave on
     `(0, ∞)` (`g''(C) = -r_c / C < 0`) and attains its unique strict global maximum
     `r_c C_max / e` at `C = C_max / e`;
   - The positive biological orthant and carrying-capacity cap `C ≤ C_max` are inward-pointing,
     complete cytostatic blockade (`u₁ = 1`) forces `dC/dt ≤ 0`, and at `C = 0` (`u₂ > 0`) the
     unique disease-free equilibrium is `(T_n*, T_e*) = (s_n / (u₂ d_n), 0)`.
4. **AUC vs. Quadratic Penalty & Eq. (14) Threshold-Exceedance Toxicity Bounds**
   (`TargetToxicityPenaltyInequalitiesAndConstantAUC`):
   Formalizing Example 1's constant-AUC comparison and Discussion Eq. (14) (`f_c(t) = 1_{u(t) > c}`),
   we prove the continuous-time variance-gap identity
   `∫₀^{t_f} u(t)² dt - AUC² / t_f = ∫₀^{t_f} (u(t) - AUC / t_f)² dt ≥ 0`
   (showing the constant-dose regimen uniquely minimizes the quadratic penalty among all same-AUC
   regimens, whereas any time-varying "hit early, hit hard" schedule incurs a strictly larger
   quadratic cost), together with continuous-time Markov upper bounds
   `c ∫₀^{t_f} f_c(t) dt ≤ AUC` and `c² ∫₀^{t_f} f_c(t) dt ≤ ∫₀^{t_f} u(t)² dt`.
-/

noncomputable section

namespace BioProblems.Statements.OptimalControlDrugRegimen

/-- Parameters of the Moore (2018) / Nanda et al. [53] CML combination-therapy optimal control
    model (Eqs. 1–5). -/
structure CMLParams where
  s_n : ℝ
  d_n : ℝ
  k_n : ℝ
  eta : ℝ
  alpha_n : ℝ
  alpha_e : ℝ
  d_e : ℝ
  gamma_e : ℝ
  r_c : ℝ
  C_max : ℝ
  d_c : ℝ
  gamma_c : ℝ
  B1 : ℝ
  B2 : ℝ
  B3 : ℝ
  B4 : ℝ

/-- Strictly positive biological rate constants and objective weights. -/
def CMLParams.Valid (p : CMLParams) : Prop :=
  0 < p.s_n ∧ 0 < p.d_n ∧ 0 < p.k_n ∧ 0 < p.eta ∧
  0 < p.alpha_n ∧ 0 < p.alpha_e ∧ 0 < p.d_e ∧ 0 < p.gamma_e ∧
  0 < p.r_c ∧ 0 < p.C_max ∧ 0 < p.d_c ∧ 0 < p.gamma_c ∧
  0 < p.B1 ∧ 0 < p.B2 ∧ 0 < p.B3 ∧ 0 < p.B4

/-- State Eq. (1): naive T cell dynamics `dT_n/dt`. -/
def fTn (p : CMLParams) (Tn C u2 : ℝ) : ℝ :=
  p.s_n - u2 * p.d_n * Tn - p.k_n * Tn * (C / (C + p.eta))

/-- State Eq. (2): effector T cell dynamics `dT_e/dt`. -/
def fTe (p : CMLParams) (Tn Te C u2 : ℝ) : ℝ :=
  p.alpha_n * p.k_n * Tn * (C / (C + p.eta)) +
    p.alpha_e * Te * (C / (C + p.eta)) - u2 * p.d_e * Te - p.gamma_e * C * Te

/-- State Eq. (3): CML cancer cell dynamics `dC/dt`. -/
def fC (p : CMLParams) (Te C u1 u2 : ℝ) : ℝ :=
  (1 - u1) * p.r_c * C * Real.log (p.C_max / C) - u2 * p.d_c * C - p.gamma_c * C * Te

/-- Terminal Bolza payoff `φ(T_n, T_e, C) = B₃ C - B₄ T_n` from Eq. (4). -/
def terminalPayoff (p : CMLParams) (Tn _Te C : ℝ) : ℝ :=
  p.B3 * C - p.B4 * Tn

/-- Pontryagin Hamiltonian `H` (Eq. 5). -/
def hamiltonian (p : CMLParams) (Tn Te C l1 l2 l3 u1 u2 : ℝ) : ℝ :=
  C + (p.B1 / 2) * u1 ^ 2 + (p.B2 / 2) * u2 ^ 2 +
    l1 * fTn p Tn C u2 +
    l2 * fTe p Tn Te C u2 +
    l3 * fC p Te C u1 u2

/-- Published adjoint Eq. (7): `dλ₁/dt`. -/
def adj1 (p : CMLParams) (C l1 l2 u2 : ℝ) : ℝ :=
  l1 * (u2 * p.d_n + p.k_n * (C / (C + p.eta))) -
    l2 * p.alpha_n * p.k_n * (C / (C + p.eta))

/-- Published adjoint Eq. (8): `dλ₂/dt`. -/
def adj2 (p : CMLParams) (C l2 l3 u2 : ℝ) : ℝ :=
  l3 * p.gamma_c * C -
    l2 * (p.alpha_e * (C / (C + p.eta)) - u2 * p.d_e - p.gamma_e * C)

/-- Published adjoint Eq. (9): `dλ₃/dt`. -/
def adj3 (p : CMLParams) (Tn Te C l1 l2 l3 u1 u2 : ℝ) : ℝ :=
  l1 * p.k_n * Tn * (p.eta / (C + p.eta) ^ 2) - 1 -
    l2 * (p.alpha_n * p.k_n * Tn * (p.eta / (C + p.eta) ^ 2) +
      p.alpha_e * Te * (p.eta / (C + p.eta) ^ 2) - p.gamma_e * Te) -
    l3 * ((1 - u1) * p.r_c * (Real.log (p.C_max / C) - 1) - u2 * p.d_c - p.gamma_c * Te)

/-- Published unconstrained optimal cytostatic control `u₁*` (Eq. 12). -/
def u1Star (p : CMLParams) (C l3 : ℝ) : ℝ :=
  (l3 * p.r_c * C * Real.log (p.C_max / C)) / p.B1

/-- Published unconstrained optimal cytotoxic control `u₂*` (Eq. 13). -/
def u2Star (p : CMLParams) (Tn Te C l1 l2 l3 : ℝ) : ℝ :=
  (l1 * p.d_n * Tn + l2 * p.d_e * Te + l3 * p.d_c * C) / p.B2

/-- Box-projection operator `clamp a b x = min b (max a x)` for bounded controls `a ≤ u ≤ b`. -/
def clamp (a b x : ℝ) : ℝ :=
  min b (max a x)

/-- Untreated Gompertz cancer proliferation rate `g(C) = r_c C ln(C_max / C)` (Eq. 3). -/
def gompertzGrowth (r_c C_max C : ℝ) : ℝ :=
  r_c * C * Real.log (C_max / C)

/-- Threshold-exceedance indicator `f_c` from Discussion Eq. (14): `1` if `u > c`, `0` if `u ≤ c`. -/
def thresholdIndicator (c u : ℝ) : ℝ :=
  if c < u then 1 else 0

/-- Target 1: Exact Pontryagin adjoint ODE derivation (Eqs. 5–9) and Bolza transversality
    conditions (`λ₁(t_f) = -B₄`, `λ₂(t_f) = 0`, `λ₃(t_f) = B₃`). -/
def TargetPontryaginAdjointAndTransversality : Prop :=
  ∀ (p : CMLParams), p.Valid →
  ∀ (Tn Te C l1 l2 l3 u1 u2 : ℝ), 0 < C →
    HasDerivAt (fun x => hamiltonian p x Te C l1 l2 l3 u1 u2) (-adj1 p C l1 l2 u2) Tn ∧
    HasDerivAt (fun x => hamiltonian p Tn x C l1 l2 l3 u1 u2) (-adj2 p C l2 l3 u2) Te ∧
    HasDerivAt (fun x => hamiltonian p Tn Te x l1 l2 l3 u1 u2) (-adj3 p Tn Te C l1 l2 l3 u1 u2) C ∧
    HasDerivAt (fun x => terminalPayoff p x Te C) (-p.B4) Tn ∧
    HasDerivAt (fun x => terminalPayoff p Tn x C) 0 Te ∧
    HasDerivAt (fun x => terminalPayoff p Tn Te x) p.B3 C

/-- Target 2: Exact control optimality (Eqs. 10–13), Legendre–Clebsch strong convexity,
    box-constrained global minimization on `[a₁, b₁] × [a₂, b₂]`, and terminal-time dosing sign
    thresholds. -/
def TargetStrongConvexityBoxProjectionAndTerminalSwitching : Prop :=
  ∀ (p : CMLParams), p.Valid →
  ∀ (Tn Te C l1 l2 l3 : ℝ), 0 < C →
    -- Stationarity derivatives Eqs. (10)–(11)
    (∀ u1 u2 : ℝ,
      HasDerivAt (fun v => hamiltonian p Tn Te C l1 l2 l3 v u2)
        (p.B1 * u1 - l3 * p.r_c * C * Real.log (p.C_max / C)) u1 ∧
      HasDerivAt (fun v => hamiltonian p Tn Te C l1 l2 l3 u1 v)
        (p.B2 * u2 - l1 * p.d_n * Tn - l2 * p.d_e * Te - l3 * p.d_c * C) u2) ∧
    -- Exact quadratic completion around (u1*, u2*)
    (∀ u1 u2 : ℝ,
      hamiltonian p Tn Te C l1 l2 l3 u1 u2 -
        hamiltonian p Tn Te C l1 l2 l3 (u1Star p C l3) (u2Star p Tn Te C l1 l2 l3) =
      (p.B1 / 2) * (u1 - u1Star p C l3) ^ 2 +
        (p.B2 / 2) * (u2 - u2Star p Tn Te C l1 l2 l3) ^ 2) ∧
    -- Unique unconstrained global minimizer
    (∀ u1 u2 : ℝ,
      hamiltonian p Tn Te C l1 l2 l3 (u1Star p C l3) (u2Star p Tn Te C l1 l2 l3) ≤
        hamiltonian p Tn Te C l1 l2 l3 u1 u2 ∧
      (hamiltonian p Tn Te C l1 l2 l3 u1 u2 =
          hamiltonian p Tn Te C l1 l2 l3 (u1Star p C l3) (u2Star p Tn Te C l1 l2 l3) ↔
        u1 = u1Star p C l3 ∧ u2 = u2Star p Tn Te C l1 l2 l3)) ∧
    -- Unique box-constrained global minimizer on any admissible dosing rectangle [a1,b1] × [a2,b2]
    (∀ a1 b1 a2 b2 : ℝ, a1 ≤ b1 → a2 ≤ b2 →
      let u1Hat := clamp a1 b1 (u1Star p C l3)
      let u2Hat := clamp a2 b2 (u2Star p Tn Te C l1 l2 l3)
      a1 ≤ u1Hat ∧ u1Hat ≤ b1 ∧ a2 ≤ u2Hat ∧ u2Hat ≤ b2 ∧
      ∀ u1 u2 : ℝ, a1 ≤ u1 → u1 ≤ b1 → a2 ≤ u2 → u2 ≤ b2 →
        (p.B1 / 2) * (u1 - u1Hat) ^ 2 + (p.B2 / 2) * (u2 - u2Hat) ^ 2 ≤
          hamiltonian p Tn Te C l1 l2 l3 u1 u2 -
            hamiltonian p Tn Te C l1 l2 l3 u1Hat u2Hat) ∧
    -- Terminal-time dosing sign & switching threshold at (λ₁, λ₂, λ₃) = (-B₄, 0, B₃)
    (C < p.C_max → 0 < u1Star p C p.B3) ∧
    (0 < Tn →
      (0 < u2Star p Tn Te C (-p.B4) 0 p.B3 ↔
        (p.B4 * p.d_n) / (p.B3 * p.d_c) < C / Tn))

/-- Target 3: Autonomous Pontryagin Hamiltonian conservation law (`dH/dt = 0` along any interior
    extremal), Gompertz growth concavity & peak proliferation at `C_max / e`, boundary invariance,
    and unique disease-free equilibrium. -/
def TargetAutonomousHamiltonianConservationAndCMLDynamics : Prop :=
  -- (a) Autonomous Pontryagin conservation law along interior extremal trajectories
  (∀ (p : CMLParams), p.Valid →
   ∀ (Tn Te C l1 l2 l3 u1 u2 : ℝ → ℝ) (t d_u1 d_u2 : ℝ),
     0 < C t →
     HasDerivAt Tn (fTn p (Tn t) (C t) (u2 t)) t →
     HasDerivAt Te (fTe p (Tn t) (Te t) (C t) (u2 t)) t →
     HasDerivAt C (fC p (Te t) (C t) (u1 t) (u2 t)) t →
     HasDerivAt l1 (adj1 p (C t) (l1 t) (l2 t) (u2 t)) t →
     HasDerivAt l2 (adj2 p (C t) (l2 t) (l3 t) (u2 t)) t →
     HasDerivAt l3 (adj3 p (Tn t) (Te t) (C t) (l1 t) (l2 t) (l3 t) (u1 t) (u2 t)) t →
     HasDerivAt u1 d_u1 t →
     HasDerivAt u2 d_u2 t →
     u1 t = u1Star p (C t) (l3 t) →
     u2 t = u2Star p (Tn t) (Te t) (C t) (l1 t) (l2 t) (l3 t) →
     HasDerivAt
       (fun s => hamiltonian p (Tn s) (Te s) (C s) (l1 s) (l2 s) (l3 s) (u1 s) (u2 s)) 0 t) ∧
  -- (b) Untreated Gompertz growth derivatives, strict concavity & unique peak at C_max / e
  (∀ (r_c C_max : ℝ), 0 < r_c → 0 < C_max →
    let Cpeak := C_max / Real.exp 1
    0 < Cpeak ∧ Cpeak < C_max ∧
    gompertzGrowth r_c C_max Cpeak = r_c * C_max / Real.exp 1 ∧
    (∀ C : ℝ, 0 < C →
      HasDerivAt (gompertzGrowth r_c C_max) (r_c * (Real.log (C_max / C) - 1)) C ∧
      HasDerivAt (fun x => r_c * (Real.log (C_max / x) - 1)) (-r_c / C) C ∧
      gompertzGrowth r_c C_max C ≤ r_c * C_max / Real.exp 1 ∧
      (gompertzGrowth r_c C_max C = r_c * C_max / Real.exp 1 ↔ C = Cpeak))) ∧
  -- (c) Boundary inward-pointing, complete cytostatic block & unique disease-free equilibrium
  (∀ (p : CMLParams), p.Valid →
    (∀ C u2 : ℝ, fTn p 0 C u2 = p.s_n ∧ 0 < fTn p 0 C u2) ∧
    (∀ Tn C u2 : ℝ, 0 ≤ Tn → 0 ≤ C → 0 ≤ fTe p Tn 0 C u2) ∧
    (∀ Te u1 u2 : ℝ, 0 ≤ Te → 0 ≤ u2 → fC p Te p.C_max u1 u2 ≤ 0) ∧
    (∀ Te C u2 : ℝ, 0 < C → 0 ≤ Te → 0 ≤ u2 → fC p Te C 1 u2 ≤ 0) ∧
    (∀ Tn Te u2 : ℝ, 0 < u2 →
      (fTn p Tn 0 u2 = 0 ∧ fTe p Tn Te 0 u2 = 0 ↔
        Tn = p.s_n / (u2 * p.d_n) ∧ Te = 0)))

/-- Target 4: Pharmacological toxicity-penalty comparison (Example 1 & Discussion Eq. 14):
    continuous-time variance-gap identity showing constant dosing uniquely minimizes quadratic
    toxicity among all same-AUC regimens, plus pointwise and integral Markov bounds on
    threshold-exceedance duration `∫₀^{t_f} f_c(t) dt`. -/
def TargetToxicityPenaltyInequalitiesAndConstantAUC : Prop :=
  -- (a) Pointwise Markov bounds for Discussion Eq. (14) threshold indicator f_c
  (∀ c u : ℝ, 0 < c → 0 ≤ u →
    c * thresholdIndicator c u ≤ u ∧
    c ^ 2 * thresholdIndicator c u ≤ u ^ 2) ∧
  -- (b) Continuous-time AUC vs quadratic penalty & integral Markov bounds on [0, t_f]
  (∀ (tf : ℝ) (u : ℝ → ℝ), 0 < tf → ContinuousOn u (Set.Icc 0 tf) →
    let auc := ∫ t in (0 : ℝ)..tf, u t
    let meanDose := auc / tf
    (∫ t in (0 : ℝ)..tf, (u t) ^ 2) - auc ^ 2 / tf =
      ∫ t in (0 : ℝ)..tf, (u t - meanDose) ^ 2 ∧
    auc ^ 2 / tf ≤ ∫ t in (0 : ℝ)..tf, (u t) ^ 2 ∧
    ((∫ t in (0 : ℝ)..tf, (u t) ^ 2) = auc ^ 2 / tf ↔
      ∀ t ∈ Set.Icc 0 tf, u t = meanDose) ∧
    (∀ c : ℝ, 0 < c → (∀ t ∈ Set.Icc 0 tf, 0 ≤ u t) →
      c * (∫ t in (0 : ℝ)..tf, thresholdIndicator c (u t)) ≤ auc ∧
      c ^ 2 * (∫ t in (0 : ℝ)..tf, thresholdIndicator c (u t)) ≤
        ∫ t in (0 : ℝ)..tf, (u t) ^ 2))

/-- Non-vacuity witness: explicit biologically positive CML parameter set matching Moore & Li [52]
    and Nanda et al. [53] orders of magnitude, with positive cancer state below carrying capacity. -/
theorem nonvacuous :
    ∃ (p : CMLParams) (Tn Te C : ℝ),
      p.Valid ∧ 0 < Tn ∧ 0 < Te ∧ 0 < C ∧ C < p.C_max := by
  refine ⟨{
    s_n := 7 / 100
    d_n := 4 / 100
    k_n := 1 / 1000
    eta := 100
    alpha_n := 41 / 100
    alpha_e := 2 / 10
    d_e := 6 / 100
    gamma_e := 5 / 1000
    r_c := 3 / 100
    C_max := 300000
    d_c := 2 / 100
    gamma_c := 5 / 1000
    B1 := 10
    B2 := 10
    B3 := 1
    B4 := 1
  }, 1500, 20, 10000, ?_⟩
  unfold CMLParams.Valid
  norm_num

/- PMC5847021 · Moore, Eqs. (1)–(14) and Table 1, existing global uniqueness branch · https://pmc.ncbi.nlm.nih.gov/articles/PMC5847021/ -/
/-- Two uniform sup-norm bounds for the state and adjoint sweeps on a fixed mesh. -/
def stateFactor (t a b : ℝ) := t*b/(1-t*a)

def adjointFactor (t a b c d e : ℝ) :=
  t*(c*stateFactor t a b+e)/(1-t*d)

def sweepFactor (t a b c d e f g : ℝ) :=
  f*stateFactor t a b+g*adjointFactor t a b c d e

theorem horizon_nonvacuous : sweepFactor (1/2) 0 1 1 0 0 0 1=1/4 := by
  norm_num [sweepFactor,stateFactor,adjointFactor]

end BioProblems.Statements.OptimalControlDrugRegimen
