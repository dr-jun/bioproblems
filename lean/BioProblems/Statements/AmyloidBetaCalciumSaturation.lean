import Mathlib

/-!
# Amyloid-β Intracellular Calcium Conservation, PMCA Saturation Blow-Up & RyR Sensitivity Analysis

Source: Latulippe J, Lotito D, Murby D (2018), *A mathematical model for the effects of amyloid
beta on intracellular calcium*, PLoS ONE 13(8):e0202503 (`PMC6105003`, `PMID:30133494`,
DOI `10.1371/journal.pone.0202503`).

We formalize the core biophysical structure of the whole-cell cytosolic/ER `Ca²⁺` ODE model
parameterized by IP3 `p ≥ 0` and amyloid-β oligomer concentration `a ≥ 0` (Methods Eqs. 2–10,
16–19, Table 1, and Results):

1. **Cytosol–ER Flux Conservation, Unique Basal `Ca²⁺` Equilibrium & Exact PMCA Saturation
   Singularity** (`TargetCalciumConservationAndSaturationSingularity`):
   Setting `p_s = 0` in Eqs. (18)–(19), defining total effective calcium `C_tot = c + c_e / γ`
   cancels all internal ER fluxes (`J_IPR`, `J_RyR`, `J_SERCA`) identically, leaving
   `dC_tot/dt = J_in(p, a) - J_pm(c) = (a_1 + a_2 p + k_β a^m) - V_pm c^2 / (K_pm^2 + c^2)`.
   A non-negative equilibrium `c* ≥ 0` exists **iff** `J_in(p, a) < V_pm`, in which case it is
   uniquely pinned to `c*(p, a) = K_pm √(J_in / (V_pm - J_in))`, strictly increasing in `a` and
   `p` and completely independent of ER channel kinetics. When `a ≥ a_crit(p) := ((V_pm - a_1 - a_2 p) / k_β)^{1/m}`
   (for Table 1 at `p = 0`, `a_crit(0) = 2.797^{1/4} ∈ (1.293, 1.294)`), `dC_tot/dt > 0` strictly
   for all `c ≥ 0` and no finite equilibrium can exist — rigorously deriving the paper's numerical
   blow-up asymptote `a → 1.293`.
2. **Bidirectional 4-State Markov SERCA Pump & Unique ER Equilibrium** (`TargetSERCAAndEREquilibrium`):
   For the reversible SERCA flux `J_SERCA(c, c_e) = (c - K_1 c_e) / (K_2 + K_3 c + K_4 c_e + K_5 c c_e)`
   (Eq. 10), we prove exact reversal characterization (`J_SERCA > 0 ↔ c > K_1 c_e`), strict
   monotonicity `∂J_SERCA/∂c > 0` and `∂J_SERCA/∂c_e < 0`, saturation bound `J_SERCA < 1 / K_3`,
   and existence/uniqueness of the positive ER calcium equilibrium `c_e* ∈ (c*, c*/K_1)` solving
   `G (c_e - c*) = J_SERCA(c*, c_e)` for any positive open ER conductance `G > 0` and `0 < K_1 < 1`.
3. **Analytical Audit of Eq. (17) RyR `Aβ` Sensitivity Direction** (`TargetRyRSensitivityDirectionAnalysis`):
   For `k_3(c, a) = k_1 + k_2 c^3 / ((k_d + k_α a)^3 + c^3)` (Eq. 17) with `k_2, k_d, k_α > 0`,
   we prove exact bounds `k_1 < k_3(c, a) < k_1 + k_2`, exact strictly negative derivative
   `∂k_3/∂a < 0` for all `c > 0, a ≥ 0`, strict antitonicity in `a`, and strictly increasing
   half-activation concentration `EC₅₀(a) = k_d + k_α a` (where `k_3(EC₅₀(a), a) = k_1 + k_2 / 2`)
   — clarifying the paper's verbal remark after Eq. (17) that positive `k_α` raises EC₅₀ and
   strictly decreases RyR open-channel conductance `k_3`.
-/

namespace BioProblems.Statements.AmyloidBetaCalciumSaturation

/-- Positive biophysical parameters of the Latulippe–Lotito–Murby (2018) whole-cell `Aβ`–`Ca²⁺`
model (Methods Eqs. 8–10, 16–19, Table 1). -/
structure CalciumABParams where
  γ : ℝ
  a1 : ℝ
  a2 : ℝ
  kβ : ℝ
  m : ℕ
  Vpm : ℝ
  Kpm : ℝ
  K1 : ℝ
  K2 : ℝ
  K3 : ℝ
  K4 : ℝ
  K5 : ℝ
  k1 : ℝ
  k2 : ℝ
  kd : ℝ
  kα : ℝ

/-- Positivity admissibility predicate for `CalciumABParams`. -/
def CalciumABParams.IsPos (q : CalciumABParams) : Prop :=
  0 < q.γ ∧ 0 < q.a1 ∧ 0 < q.a2 ∧ 0 < q.kβ ∧ 1 ≤ q.m ∧
  0 < q.Vpm ∧ 0 < q.Kpm ∧
  0 < q.K1 ∧ 0 < q.K2 ∧ 0 < q.K3 ∧ 0 < q.K4 ∧ 0 < q.K5 ∧
  0 < q.k1 ∧ 0 < q.k2 ∧ 0 < q.kd ∧ 0 < q.kα

/-- Membrane influx flux `J_in(p, a) = a_1 + a_2 p + k_β a^m` including amyloid-β pores (Eq. 16). -/
def jIn (q : CalciumABParams) (p a : ℝ) : ℝ :=
  q.a1 + q.a2 * p + q.kβ * a ^ q.m

/-- Plasma membrane `Ca²⁺` ATPase (PMCA) Hill-2 efflux `J_pm(c) = V_pm c^2 / (K_pm^2 + c^2)`
(Eq. 9, `n = 2`). -/
noncomputable def jPM (q : CalciumABParams) (c : ℝ) : ℝ :=
  q.Vpm * c ^ 2 / (q.Kpm ^ 2 + c ^ 2)

/-- Bidirectional 4-state Markov SERCA pump flux (Eq. 10):
`J_SERCA(c, c_e) = (c - K_1 c_e) / (K_2 + K_3 c + K_4 c_e + K_5 c c_e)`. -/
noncomputable def jSERCA (q : CalciumABParams) (c ce : ℝ) : ℝ :=
  (c - q.K1 * ce) / (q.K2 + q.K3 * c + q.K4 * ce + q.K5 * c * ce)

/-- RyR calcium-induced calcium release rate coefficient `k_3(c, a)` (Eq. 17, `n = 3`):
`k_3(c, a) = k_1 + k_2 c^3 / ((k_d + k_α a)^3 + c^3)`. -/
noncomputable def ryrRate (q : CalciumABParams) (c a : ℝ) : ℝ :=
  q.k1 + q.k2 * c ^ 3 / ((q.kd + q.kα * a) ^ 3 + c ^ 3)

/-- Cytosolic `Ca²⁺` ODE RHS `dc/dt` (Eq. 18, `p_s = 0`) parameterized by arbitrary ER release
flux `J_ER = J_IPR + J_RyR`. -/
noncomputable def dCytDt (q : CalciumABParams) (p a jER c ce : ℝ) : ℝ :=
  jER - jSERCA q c ce + jIn q p a - jPM q c

/-- ER `Ca²⁺` ODE RHS `dc_e/dt = -γ (J_ER - J_SERCA)` (Eq. 19). -/
noncomputable def dERDt (q : CalciumABParams) (jER c ce : ℝ) : ℝ :=
  -q.γ * (jER - jSERCA q c ce)

/-- Closed-form unique basal cytosolic `Ca²⁺` steady state `c*(p, a) = K_pm √(J_in / (V_pm - J_in))`. -/
noncomputable def basalCaEq (q : CalciumABParams) (p a : ℝ) : ℝ :=
  q.Kpm * Real.sqrt (jIn q p a / (q.Vpm - jIn q p a))

/-- Exact critical amyloid-β saturation threshold `a_crit(p) = ((V_pm - a_1 - a_2 p) / k_β)^{1/m}`
at which `J_in(p, a_crit) = V_pm` and the PMCA pump saturates. -/
noncomputable def aCrit (q : CalciumABParams) (p : ℝ) : ℝ :=
  ((q.Vpm - q.a1 - q.a2 * p) / q.kβ) ^ ((1 : ℝ) / (q.m : ℝ))

/-- Target 1: Exact cytosol–ER total calcium flux conservation (`dc/dt + (1/γ) dc_e/dt = J_in - J_pm`),
necessary and sufficient existence & uniqueness of the basal equilibrium `c*(p, a)`, strict
monotonicity in `a` and `p`, and exact PMCA saturation blow-up (`dC_tot/dt > 0` for all `c ≥ 0`
whenever `a ≥ a_crit(p)`). -/
def TargetCalciumConservationAndSaturationSingularity : Prop :=
  (∀ (q : CalciumABParams), q.IsPos → ∀ (p a jER c ce : ℝ),
    dCytDt q p a jER c ce + dERDt q jER c ce / q.γ = jIn q p a - jPM q c) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (p a : ℝ), 0 ≤ p → 0 ≤ a →
    ((∃ c : ℝ, 0 ≤ c ∧ jIn q p a - jPM q c = 0) ↔ jIn q p a < q.Vpm) ∧
    (jIn q p a < q.Vpm →
      0 < basalCaEq q p a ∧
      jIn q p a - jPM q (basalCaEq q p a) = 0 ∧
      (∀ c : ℝ, 0 ≤ c → jIn q p a - jPM q c = 0 → c = basalCaEq q p a))) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (p a1 a2 : ℝ),
    0 ≤ p → 0 ≤ a1 → a1 < a2 → jIn q p a2 < q.Vpm →
    basalCaEq q p a1 < basalCaEq q p a2) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (p a : ℝ),
    0 ≤ p → q.a1 + q.a2 * p < q.Vpm → aCrit q p ≤ a →
    ∀ c : ℝ, 0 ≤ c → 0 < jIn q p a - jPM q c)

/-- Target 2: Exact bidirectional SERCA reversal, monotonicity, saturation bound `< 1 / K_3`, and
existence & uniqueness of the positive ER equilibrium `c_e* ∈ (c*, c*/K_1)` solving
`G (c_e - c*) = J_SERCA(c*, c_e)` for any positive open ER conductance `G > 0` and `K_1 < 1`. -/
def TargetSERCAAndEREquilibrium : Prop :=
  (∀ (q : CalciumABParams), q.IsPos → ∀ (c ce : ℝ), 0 ≤ c → 0 ≤ ce →
    (0 < jSERCA q c ce ↔ q.K1 * ce < c) ∧
    (jSERCA q c ce = 0 ↔ c = q.K1 * ce) ∧
    jSERCA q c ce < 1 / q.K3) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (c1 c2 ce : ℝ), 0 ≤ c1 → c1 < c2 → 0 ≤ ce →
    jSERCA q c1 ce < jSERCA q c2 ce) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (c ce1 ce2 : ℝ), 0 ≤ c → 0 ≤ ce1 → ce1 < ce2 →
    jSERCA q c ce2 < jSERCA q c ce1) ∧
  (∀ (q : CalciumABParams), q.IsPos → q.K1 < 1 → ∀ (G c : ℝ), 0 < G → 0 < c →
    ∃! ce : ℝ, c < ce ∧ ce < c / q.K1 ∧ G * (ce - c) = jSERCA q c ce)

/-- Target 3: Exact analytical audit of Eq. (17) RyR open-channel rate `k_3(c, a)`: strict bounds
`k_1 < k_3 < k_1 + k_2`, exact strictly negative derivative `∂k_3/∂a < 0`, strict decrease in `a`,
and exact half-activation identity `k_3(k_d + k_α a, a) = k_1 + k_2 / 2` proving that positive `k_α`
raises `EC₅₀` and lowers RyR open-channel rate. -/
def TargetRyRSensitivityDirectionAnalysis : Prop :=
  (∀ (q : CalciumABParams), q.IsPos → ∀ (c a : ℝ), 0 < c → 0 ≤ a →
    q.k1 < ryrRate q c a ∧ ryrRate q c a < q.k1 + q.k2 ∧
    HasDerivAt (ryrRate q c)
      (-(3 * q.k2 * q.kα * c ^ 3 * (q.kd + q.kα * a) ^ 2) /
        ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2) a ∧
    -(3 * q.k2 * q.kα * c ^ 3 * (q.kd + q.kα * a) ^ 2) /
      ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2 < 0) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (c a1 a2 : ℝ), 0 < c → 0 ≤ a1 → a1 < a2 →
    ryrRate q c a2 < ryrRate q c a1) ∧
  (∀ (q : CalciumABParams), q.IsPos → ∀ (a : ℝ), 0 ≤ a →
    ryrRate q (q.kd + q.kα * a) a = q.k1 + q.k2 / 2)

/-- Non-vacuity witness using the exact Table 1 parameters of Latulippe et al. (2018):
verifies `IsPos`, proves `1.293 < a_crit(0) < 1.294` matching the paper's numerical asymptote
`a → 1.293`, and verifies the exact `EC₅₀` shift from `0.13 μM` (`a = 0`) to `0.88 μM` (`a = 1`). -/
theorem nonvacuous :
    let q : CalciumABParams := {
      γ := 54 / 10
      a1 := 3 / 1000
      a2 := 2 / 100
      kβ := 1
      m := 4
      Vpm := 28 / 10
      Kpm := 425 / 1000
      K1 := 1 / 10000
      K2 := 7 / 1000
      K3 := 6 / 100
      K4 := 14 / 10000
      K5 := 7 / 1000
      k1 := 13 / 1000
      k2 := 18 / 100
      kd := 13 / 100
      kα := 75 / 100
    }
    q.IsPos ∧
    q.K1 < 1 ∧
    ((1293 : ℝ) / 1000) ^ 4 < (q.Vpm - q.a1) / q.kβ ∧
    (q.Vpm - q.a1) / q.kβ < ((1294 : ℝ) / 1000) ^ 4 ∧
    q.kd + q.kα * 0 = 13 / 100 ∧
    q.kd + q.kα * 1 = 88 / 100 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CalciumABParams.IsPos; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end BioProblems.Statements.AmyloidBetaCalciumSaturation
