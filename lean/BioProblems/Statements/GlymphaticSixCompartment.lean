import Mathlib

/-!
# Six-Compartment Brain-to-Plasma Amyloid-β and Tau Glymphatic Exchange Model

Source: Dagum P, Elbert DL, Giovangrandi L, Singh T, Venkatesh VV, Corbellini A,
Kaplan RM, Levendovszky SR, Ludington E, Yarasheski K, Lowenkron J, VandeWeerd C,
Lim MM, Iliff JJ (2026),
*The glymphatic system clears amyloid beta and tau from brain to plasma in humans*,
Nature Communications (`PMC12847902`, DOI `10.1038/s41467-026-68374-8`).

We formalize the six-compartment linear pharmacokinetic ODE model from Fig. 1, Table 1,
and Methods ("Compartmental pharmacokinetic model relating glymphatic exchange to plasma
AD biomarker levels"):
- Compartment 1 (index `0`): Cellular site of production/release (neurons; constant synthesis `S = 10 a.u. hr⁻¹`)
- Compartment 2 (index `1`): Free interstitial fluid (ISF)
- Compartment 3 (index `2`): Cerebrospinal fluid (CSF)
- Compartment 4 (index `3`): Plasma
- Compartment 5 (index `4`): Cellular site of uptake/degradation within the neuropil
- Compartment 6 (index `5`): Non-monomeric aggregate pools in ISF (Aβ42 and p-tau; decoupled for Aβ40 and np-tau)

We define and verify three substantive theorems about the paper's exact ODE system:
1. **Exact Compartmental Mass-Balance & Global Quadratic Lyapunov Dissipation** (`TargetMassBalanceAndLyapunovDissipation`):
   exact generator column-sum conservation/elimination identities, calculus total-mass balance
   `d/dt (∑ xᵢ) = S - k₄ₑ x₄ - k₅ₑ x₅`, homogeneous/perturbation dissipation, and an explicit
   global weighted quadratic Lyapunov function whose derivative equals minus a sum of 10 squares.
2. **Metzler Positivity, Inward Boundary Flow & Global Trajectory Non-Negativity** (`TargetMetzlerPositivityAndNonNegativity`):
   off-diagonal non-negativity of the `6 × 6` generator `A(p)`, Nagumo inward boundary flow on all
   6 coordinate faces of `ℝ≥0⁶`, and full ODE trajectory positive invariance (`x(0) ≥ 0 → ∀ t ≥ 0, x(t) ≥ 0`).
3. **Closed-Form Steady State & Exact Sleep-vs-Wake Glymphatic Sensitivity** (`TargetSteadyStateAndGlymphaticSensitivity`):
   unique equilibrium for all 4 Table 1 species (Aβ40, Aβ42, np-tau, p-tau), exact steady-state
   plasma/ISF transfer ratio `(k₂₄ + k_eff) / k₄ₑ`, exact `HasDerivAt` sensitivities with respect to
   both individual glymphatic efflux `k_{glymph_out}` and Fig. 1B–C proportional sleep scaling
   `α · (k_{glymph_out}, k_{glymph_in})`, and strict sleep-vs-wake monotonicity inequalities.
-/

namespace BioProblems.Statements.GlymphaticSixCompartment

/-- Kinetic parameters of the six-compartment brain-to-plasma Aβ/tau exchange model
(Dagum et al. 2026, Fig. 1A, Table 1, Methods). -/
structure GlymphaticParams where
  /-- Constant 24-h cellular synthesis rate `S` into compartment 1 (`10 a.u. hr⁻¹`, Methods). -/
  syn : ℝ
  /-- `k_{cell_rel}` (`1 → 2`): cellular solute production and release (`0.1 hr⁻¹`, Table 1). -/
  k_rel : ℝ
  /-- `k_{glymph_out}` (`2 → 3`): glymphatic interstitial solute efflux (`0.151 hr⁻¹`, Table 1). -/
  k_out : ℝ
  /-- `k_{glymph_in}` (`3 → 2`): glymphatic CSF solute influx (`0.151 hr⁻¹`, Table 1). -/
  k_in : ℝ
  /-- `k_{24}` (`2 → 4`): blood-brain barrier solute efflux (`0.01 hr⁻¹` Aβ, `0` tau, Table 1). -/
  k24 : ℝ
  /-- `k_{25}` (`2 → 5`): local cellular uptake and neuropil degradation (`0.09 hr⁻¹`, Table 1). -/
  k25 : ℝ
  /-- `k_{34}` (`3 → 4`): CSF clearance to plasma (`0.151 hr⁻¹`, Table 1). -/
  k34 : ℝ
  /-- `k_{4e}` (`4 → elimination`): peripheral plasma elimination (`1.0 hr⁻¹`, Table 1). -/
  k4e : ℝ
  /-- `k_{5e}` (`5 → elimination`): local cellular degradation (`1.0 hr⁻¹`, Table 1). -/
  k5e : ℝ
  /-- `k_{on-rate}` (`2 → 6`): monomer to non-monomeric conversion in ISF (`7.2 hr⁻¹` Aβ42/p-tau, `0` Aβ40/np-tau, Table 1). -/
  k_on : ℝ
  /-- `k_{off-rate}` (`6 → 2`): non-monomeric to monomer conversion in ISF (`0.32 hr⁻¹` Aβ42/p-tau, `0` Aβ40/np-tau, Table 1). -/
  k_off : ℝ

/-- All kinetic parameters and synthesis rate are non-negative. -/
def NonNegParams (p : GlymphaticParams) : Prop :=
  0 ≤ p.syn ∧ 0 ≤ p.k_rel ∧ 0 ≤ p.k_out ∧ 0 ≤ p.k_in ∧
  0 ≤ p.k24 ∧ 0 ≤ p.k25 ∧ 0 ≤ p.k34 ∧ 0 ≤ p.k4e ∧ 0 ≤ p.k5e ∧
  0 ≤ p.k_on ∧ 0 ≤ p.k_off

/-- Physiological admissibility covering all four biomarker species in Table 1
(Aβ40, Aβ42, np-tau, p-tau), permitting `k24 = 0` (tau) and `k_on = k_off = 0` (Aβ40/np-tau). -/
def Admissible (p : GlymphaticParams) : Prop :=
  0 < p.syn ∧ 0 < p.k_rel ∧ 0 < p.k_out ∧ 0 ≤ p.k_in ∧
  0 ≤ p.k24 ∧ 0 < p.k25 ∧ 0 < p.k34 ∧ 0 < p.k4e ∧ 0 < p.k5e ∧
  0 ≤ p.k_on ∧ 0 ≤ p.k_off

/-- Strictly positive reversible glymphatic exchange and aggregation rates
(satisfied by both Aβ42 and p-tau in Table 1). -/
def AggregatingPositive (p : GlymphaticParams) : Prop :=
  Admissible p ∧ 0 < p.k_in ∧ 0 < p.k_on ∧ 0 < p.k_off

/-- Six-compartment linear transport and elimination generator matrix `A(p) ∈ ℝ^{6×6}`
(Fig. 1A, Table 1). Indices `0..5` correspond to compartments `1..6`. -/
def compartmentMatrix (p : GlymphaticParams) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![-p.k_rel, 0, 0, 0, 0, 0],
    ![p.k_rel, -(p.k_out + p.k24 + p.k25 + p.k_on), p.k_in, 0, 0, p.k_off],
    ![0, p.k_out, -(p.k_in + p.k34), 0, 0, 0],
    ![0, p.k24, p.k34, -p.k4e, 0, 0],
    ![0, p.k25, 0, 0, -p.k5e, 0],
    ![0, p.k_on, 0, 0, 0, -p.k_off]
  ]

/-- Constant neuronal synthesis inflow vector `b(p) = (S, 0, 0, 0, 0, 0)ᵀ` (Methods). -/
def sourceVec (p : GlymphaticParams) : Fin 6 → ℝ :=
  ![p.syn, 0, 0, 0, 0, 0]

/-- Explicit right-hand side vector field of the six-compartment ODE `dx/dt = rhs p x`
(Fig. 1A, Table 1, Methods). -/
def rhs (p : GlymphaticParams) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![p.syn - p.k_rel * x 0,
    p.k_rel * x 0 - (p.k_out + p.k24 + p.k25 + p.k_on) * x 1 + p.k_in * x 2 + p.k_off * x 5,
    p.k_out * x 1 - (p.k_in + p.k34) * x 2,
    p.k24 * x 1 + p.k34 * x 2 - p.k4e * x 3,
    p.k25 * x 1 - p.k5e * x 4,
    p.k_on * x 1 - p.k_off * x 5]

/-- Total solute mass summed across all six compartments `M(x) = ∑ᵢ xᵢ`. -/
def totalMass (x : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, x i

/-- Effective net glymphatic clearance rate constant from ISF through CSF to plasma,
`k_eff = k_{glymph_out} · k_{34} / (k_{glymph_in} + k_{34})`. -/
noncomputable def kEff (k_out k_in k34 : ℝ) : ℝ :=
  k_out * k34 / (k_in + k34)

/-- Closed-form steady-state concentration vector `x*(p) ∈ ℝ⁶` of the six-compartment ODE.
When `k_on = k_off = 0` (Aβ40, np-tau), Lean's `0 / 0 = 0` gives `x₆* = 0` cleanly. -/
noncomputable def steadyState (p : GlymphaticParams) : Fin 6 → ℝ :=
  let ke := kEff p.k_out p.k_in p.k34
  let x2 := p.syn / (p.k24 + p.k25 + ke)
  ![p.syn / p.k_rel,
    x2,
    (p.k_out / (p.k_in + p.k34)) * x2,
    ((p.k24 + ke) / p.k4e) * x2,
    (p.k25 / p.k5e) * x2,
    (p.k_on / p.k_off) * x2]

/-- Parameter perturbation replacing only the glymphatic efflux rate `k_{glymph_out}`. -/
def withGlymphOut (p : GlymphaticParams) (k : ℝ) : GlymphaticParams :=
  { p with k_out := k }

/-- Fig. 1B–C proportional sleep/wake scaling of both glymphatic exchange rates
`k_{glymph_out} ↦ α · k_{glymph_out}` and `k_{glymph_in} ↦ α · k_{glymph_in}`. -/
def scaleGlymph (p : GlymphaticParams) (alpha : ℝ) : GlymphaticParams :=
  { p with k_out := alpha * p.k_out, k_in := alpha * p.k_in }

/-- Explicit global weighted quadratic Lyapunov energy `V(u)` for perturbations `u = x - x*`
of the six-compartment aggregation-prone system (Aβ42 and p-tau). -/
noncomputable def lyapunovEnergy (p : GlymphaticParams) (u : Fin 6 → ℝ) : ℝ :=
  let w1 := p.k_rel / p.k25
  let w3 := p.k_in / p.k_out
  let w4 := 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34)
  let w5 := p.k5e / (2 * p.k25)
  let w6 := p.k_off / p.k_on
  (1 / 2) * (w1 * (u 0) ^ 2 + (u 1) ^ 2 + w3 * (u 2) ^ 2 +
             w4 * (u 3) ^ 2 + w5 * (u 4) ^ 2 + w6 * (u 5) ^ 2)

/-- Exact sum-of-squares Lyapunov dissipation functional `D(u) = -dV/dt` for perturbations
`du/dt = A(p) u`. -/
noncomputable def lyapunovDissipation (p : GlymphaticParams) (u : Fin 6 → ℝ) : ℝ :=
  let w4 := 2 * p.k_in * p.k4e / (p.k_in * p.k24 + p.k_out * p.k34)
  (p.k_rel ^ 2 / (2 * p.k25)) * (u 0) ^ 2 +
  (1 / (2 * p.k25)) * (p.k_rel * u 0 - p.k25 * u 1) ^ 2 +
  (p.k25 / 4) * (u 1) ^ 2 +
  (1 / (4 * p.k25)) * (p.k25 * u 1 - p.k5e * u 4) ^ 2 +
  (p.k5e ^ 2 / (4 * p.k25)) * (u 4) ^ 2 +
  p.k_out * (u 1 - (p.k_in / p.k_out) * u 2) ^ 2 +
  p.k_on * (u 1 - (p.k_off / p.k_on) * u 5) ^ 2 +
  p.k24 * (u 1 - (w4 / 2) * u 3) ^ 2 +
  (p.k_in * p.k34 / p.k_out) * (u 2 - (w4 * p.k_out / (2 * p.k_in)) * u 3) ^ 2 +
  (w4 * p.k4e / 2) * (u 3) ^ 2

/-- Table 1 wake-baseline parameters for aggregation-prone Aβ42 (`S = 10 a.u. hr⁻¹`). -/
noncomputable def abeta42Params : GlymphaticParams :=
  { syn := 10
    k_rel := 1 / 10
    k_out := 151 / 1000
    k_in := 151 / 1000
    k24 := 1 / 100
    k25 := 9 / 100
    k34 := 151 / 1000
    k4e := 1
    k5e := 1
    k_on := 72 / 10
    k_off := 32 / 100 }

/-- Table 1 wake-baseline parameters for non-aggregating Aβ40 (`k_on = k_off = 0`). -/
noncomputable def abeta40Params : GlymphaticParams :=
  { abeta42Params with k_on := 0, k_off := 0 }

/-- Table 1 wake-baseline parameters for aggregation-prone phosphorylated tau (`k24 = 0`). -/
noncomputable def ptauParams : GlymphaticParams :=
  { abeta42Params with k24 := 0 }

/-- Table 1 wake-baseline parameters for non-aggregating non-phosphorylated tau (`k24 = k_on = k_off = 0`). -/
noncomputable def nptauParams : GlymphaticParams :=
  { abeta42Params with k24 := 0, k_on := 0, k_off := 0 }

/-- Target 1: Exact compartmental mass-balance law, generator column-sum dissipation identities,
trajectory total-mass derivative `d/dt (∑ xᵢ) = S - k₄ₑ x₄ - k₅ₑ x₅`, and global weighted
quadratic Lyapunov contraction for all 6 compartments. -/
def TargetMassBalanceAndLyapunovDissipation : Prop :=
  (∀ (p : GlymphaticParams) (x : Fin 6 → ℝ),
    rhs p x = Matrix.mulVec (compartmentMatrix p) x + sourceVec p) ∧
  (∀ (p : GlymphaticParams),
    (∑ i : Fin 6, compartmentMatrix p i 0) = 0 ∧
    (∑ i : Fin 6, compartmentMatrix p i 1) = 0 ∧
    (∑ i : Fin 6, compartmentMatrix p i 2) = 0 ∧
    (∑ i : Fin 6, compartmentMatrix p i 3) = -p.k4e ∧
    (∑ i : Fin 6, compartmentMatrix p i 4) = -p.k5e ∧
    (∑ i : Fin 6, compartmentMatrix p i 5) = 0) ∧
  (∀ (p : GlymphaticParams) (x : ℝ → (Fin 6 → ℝ)) (t : ℝ),
    (∀ i : Fin 6, HasDerivAt (fun s => x s i) (rhs p (x t) i) t) →
    HasDerivAt (fun s => totalMass (x s)) (p.syn - p.k4e * x t 3 - p.k5e * x t 4) t) ∧
  (∀ (p : GlymphaticParams) (u : ℝ → (Fin 6 → ℝ)) (t : ℝ),
    (∀ i : Fin 6, HasDerivAt (fun s => u s i) (Matrix.mulVec (compartmentMatrix p) (u t) i) t) →
    HasDerivAt (fun s => totalMass (u s)) (-p.k4e * u t 3 - p.k5e * u t 4) t) ∧
  (∀ (p : GlymphaticParams), AggregatingPositive p →
    (∀ u : Fin 6 → ℝ, 0 ≤ lyapunovEnergy p u ∧ (lyapunovEnergy p u = 0 ↔ u = 0)) ∧
    (∀ u : Fin 6 → ℝ, 0 ≤ lyapunovDissipation p u ∧ (lyapunovDissipation p u = 0 ↔ u = 0)) ∧
    (∀ (u : ℝ → (Fin 6 → ℝ)) (t : ℝ),
      (∀ i : Fin 6, HasDerivAt (fun s => u s i) (Matrix.mulVec (compartmentMatrix p) (u t) i) t) →
      HasDerivAt (fun s => lyapunovEnergy p (u s)) (-lyapunovDissipation p (u t)) t))

/-- Target 2: Metzler positivity of the 6-compartment generator `A(p)`, exact inward boundary
flow (Nagumo tangency) on every face of `ℝ≥0⁶`, and global non-negativity of all 6 compartments
along every ODE trajectory starting in `ℝ≥0⁶`. -/
def TargetMetzlerPositivityAndNonNegativity : Prop :=
  (∀ (p : GlymphaticParams), NonNegParams p →
    (∀ i j : Fin 6, i ≠ j → 0 ≤ compartmentMatrix p i j) ∧
    (∀ j : Fin 6, ∑ i : Fin 6, compartmentMatrix p i j ≤ 0)) ∧
  (∀ (p : GlymphaticParams) (x : Fin 6 → ℝ), NonNegParams p →
    (∀ i : Fin 6, 0 ≤ x i) →
    (∀ k : Fin 6, x k = 0 → 0 ≤ rhs p x k) ∧
    (x 0 = 0 → rhs p x 0 = p.syn)) ∧
  (∀ (p : GlymphaticParams) (x : ℝ → (Fin 6 → ℝ)), NonNegParams p →
    (∀ i : Fin 6, 0 ≤ x 0 i) →
    (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6, HasDerivAt (fun s => x s i) (rhs p (x t) i) t) →
    ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6, 0 ≤ x t i)

/-- Target 3: Exact closed-form steady state, uniqueness, steady-state mass-balance partition,
exact `HasDerivAt` plasma/ISF sensitivities to `k_{glymph_out}` and Fig. 1B–C proportional sleep
scaling `α · (k_{glymph_out}, k_{glymph_in})`, and strict sleep-vs-wake monotonicity inequalities. -/
def TargetSteadyStateAndGlymphaticSensitivity : Prop :=
  (∀ (p : GlymphaticParams), Admissible p →
    ((p.k_on = 0 ∧ p.k_off = 0) ∨ 0 < p.k_off) →
    rhs p (steadyState p) = 0 ∧
    (∀ i : Fin 6, 0 ≤ steadyState p i) ∧
    0 < steadyState p 0 ∧ 0 < steadyState p 1 ∧ 0 < steadyState p 2 ∧
    0 < steadyState p 3 ∧ 0 < steadyState p 4 ∧
    p.k4e * steadyState p 3 + p.k5e * steadyState p 4 = p.syn ∧
    steadyState p 3 / steadyState p 1 = (p.k24 + kEff p.k_out p.k_in p.k34) / p.k4e ∧
    (∀ x : Fin 6 → ℝ, rhs p x = 0 →
      x 0 = steadyState p 0 ∧ x 1 = steadyState p 1 ∧ x 2 = steadyState p 2 ∧
      x 3 = steadyState p 3 ∧ x 4 = steadyState p 4 ∧
      (0 < p.k_off → x 5 = steadyState p 5))) ∧
  (∀ (p : GlymphaticParams), Admissible p →
    HasDerivAt (fun k => steadyState (withGlymphOut p k) 3 / steadyState (withGlymphOut p k) 1)
      (p.k34 / (p.k4e * (p.k_in + p.k34))) p.k_out ∧
    0 < p.k34 / (p.k4e * (p.k_in + p.k34)) ∧
    HasDerivAt (fun k => steadyState (withGlymphOut p k) 3)
      (p.syn * p.k25 * p.k34 /
        (p.k4e * (p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2)) p.k_out ∧
    0 < p.syn * p.k25 * p.k34 /
        (p.k4e * (p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2) ∧
    HasDerivAt (fun k => steadyState (withGlymphOut p k) 1)
      (-p.syn * p.k34 /
        ((p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2)) p.k_out ∧
    -p.syn * p.k34 /
        ((p.k_in + p.k34) * (p.k24 + p.k25 + kEff p.k_out p.k_in p.k34) ^ 2) < 0) ∧
  (∀ (p : GlymphaticParams) (alpha : ℝ), Admissible p → 0 < alpha →
    HasDerivAt (fun a => kEff (a * p.k_out) (a * p.k_in) p.k34)
      (p.k_out * p.k34 ^ 2 / (alpha * p.k_in + p.k34) ^ 2) alpha ∧
    HasDerivAt (fun a => steadyState (scaleGlymph p a) 3 / steadyState (scaleGlymph p a) 1)
      (p.k_out * p.k34 ^ 2 / (p.k4e * (alpha * p.k_in + p.k34) ^ 2)) alpha ∧
    0 < p.k_out * p.k34 ^ 2 / (p.k4e * (alpha * p.k_in + p.k34) ^ 2) ∧
    HasDerivAt (fun a => steadyState (scaleGlymph p a) 3)
      (p.syn * p.k25 * p.k_out * p.k34 ^ 2 /
        (p.k4e * (alpha * p.k_in + p.k34) ^ 2 *
          (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) ^ 2)) alpha ∧
    0 < p.syn * p.k25 * p.k_out * p.k34 ^ 2 /
        (p.k4e * (alpha * p.k_in + p.k34) ^ 2 *
          (p.k24 + p.k25 + kEff (alpha * p.k_out) (alpha * p.k_in) p.k34) ^ 2)) ∧
  (∀ (p : GlymphaticParams) (alpha_wake alpha_sleep : ℝ),
    Admissible p → 0 < alpha_wake → alpha_wake < alpha_sleep →
    steadyState (scaleGlymph p alpha_wake) 3 < steadyState (scaleGlymph p alpha_sleep) 3 ∧
    steadyState (scaleGlymph p alpha_sleep) 1 < steadyState (scaleGlymph p alpha_wake) 1 ∧
    steadyState (scaleGlymph p alpha_wake) 3 / steadyState (scaleGlymph p alpha_wake) 1 <
      steadyState (scaleGlymph p alpha_sleep) 3 / steadyState (scaleGlymph p alpha_sleep) 1 ∧
    (0 < p.k_on → 0 < p.k_off →
      steadyState (scaleGlymph p alpha_sleep) 5 < steadyState (scaleGlymph p alpha_wake) 5))

/-- Non-vacuity witness instantiated with the exact Table 1 kinetic parameters for Aβ42, Aβ40,
p-tau, and np-tau, together with exact baseline (`α = 1`) and Fig. 1B–C sleep-scaling
(`α = 1/2, 3/2`) steady-state plasma and ISF concentrations. -/
theorem nonvacuous :
    AggregatingPositive abeta42Params ∧
    AggregatingPositive ptauParams ∧
    Admissible abeta40Params ∧
    Admissible nptauParams ∧
    steadyState abeta42Params 1 = 20000 / 351 ∧
    steadyState abeta42Params 3 = 190 / 39 ∧
    steadyState abeta42Params 3 / steadyState abeta42Params 1 = 171 / 2000 ∧
    steadyState abeta42Params 5 = 50000 / 39 ∧
    steadyState ptauParams 3 = 1510 / 331 ∧
    steadyState ptauParams 3 / steadyState ptauParams 1 = 151 / 2000 ∧
    steadyState (scaleGlymph abeta42Params (1 / 2)) 3 = 1810 / 451 ∧
    steadyState (scaleGlymph abeta42Params (3 / 2)) 3 = 5030 / 953 ∧
    steadyState (scaleGlymph abeta42Params (1 / 2)) 3 < steadyState abeta42Params 3 ∧
    steadyState abeta42Params 3 < steadyState (scaleGlymph abeta42Params (3 / 2)) 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AggregatingPositive Admissible abeta42Params; norm_num
  · unfold AggregatingPositive Admissible ptauParams abeta42Params; norm_num
  · unfold Admissible abeta40Params abeta42Params; norm_num
  · unfold Admissible nptauParams abeta42Params; norm_num
  · simp [steadyState, kEff, abeta42Params]; norm_num
  · simp [steadyState, kEff, abeta42Params]; norm_num
  · simp [steadyState, kEff, abeta42Params]; norm_num
  · simp [steadyState, kEff, abeta42Params]; norm_num
  · simp [steadyState, kEff, ptauParams, abeta42Params]; norm_num
  · simp [steadyState, kEff, ptauParams, abeta42Params]; norm_num
  · simp [steadyState, kEff, scaleGlymph, abeta42Params]; norm_num
  · simp [steadyState, kEff, scaleGlymph, abeta42Params]; norm_num
  · simp [steadyState, kEff, scaleGlymph, abeta42Params]; norm_num
  · simp [steadyState, kEff, scaleGlymph, abeta42Params]; norm_num

end BioProblems.Statements.GlymphaticSixCompartment
