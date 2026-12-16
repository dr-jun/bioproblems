import Mathlib

/-!
# Mechanism of Fibril and Soluble Oligomer Formation in Amyloid Beta and Hen Egg White Lysozyme

Source: Perez C, Miti T, Hasecke F, Meisl G, Hoyer W, Muschol M (2019),
*Mechanism of Fibril and Soluble Oligomer Formation in Amyloid Beta and Hen Egg White Lysozyme Proteins*,
*Journal of Physical Chemistry B* 123(27):5678–5689, DOI `10.1021/acs.jpcb.9b02338`, `PMC6839771`.

We formalize the exact six-species on-pathway/off-pathway amyloid aggregation ODE system (Eqs. 2–7)
and the seven-species ZAβ3 affibody monomer-sequestration system (Eqs. 8–10), and prove:

1. **Published Stoichiometric Mass-Conservation Erratum & Exact Repair**
   (`TargetPublishedMassBalanceErratumAndRepair`):
   In Eqs. (2)–(7), the irreversible fibril-initiation step `Y₅ + X₁ → F₆` removes one nucleus from
   `[Y₅]` (`-a [X₁] [Y₅]` in Eq. 3) and adds `n + 1 = 6` monomer equivalents to fibril mass
   `[F⁽¹⁾]` (`+6 a [X₁] [Y₅]` in Eq. 7), but omits the corresponding monomer consumption term
   `-a [X₁] [Y₅]` from `d[X₁]/dt` in both Eq. (2) and Eq. (9). Consequently, total monomer mass
   `M = [X₁] + 5[Y₅] + k[Z_k] + m[Z_m] + [F⁽¹⁾]` (and with bound ZAβ3 monomer `[ZAβ3]_T - [ZAβ3]`)
   is NOT conserved in the published ODEs, instead creating phantom mass at exact rate
   `dM/dt = +a [X₁] [Y₅] > 0`. Adding `-a [X₁] [Y₅]` to `d[X₁]/dt` restores exact mass conservation
   `dM/dt = 0` identically for all oligomer sizes `1 ≤ k < m`.
2. **Exact Off-Pathway Detailed-Balance Equilibrium & Monotone Monomer Buffering**
   (`TargetOffPathwayQuasiEquilibriumAndBuffering`):
   Under off-pathway equilibrium `d[Z_k]/dt = d[Z_m]/dt = 0`, intermediate and final globular
   oligomers satisfy `[Z_k]* = (α₁/β)[X₁]^k` and `[Z_m]* = (α α₁/β²)[X₁]^m`, and the total
   monomer mass buffered off-pathway is strictly increasing in `[X₁] > 0`.
3. **ZAβ3 Affibody Sequestration Equilibrium & Critical Fibril Elongation Threshold**
   (`TargetZAbeta3SequestrationAndElongationThreshold`):
   From Eq. (10), free ZAβ3 equilibrium is `[ZAβ3]* = η [ZAβ3]_T / (η + ζ [X₁]) ∈ (0, [ZAβ3]_T]`,
   its bound monomer fraction `ζ [X₁] / (η + ζ [X₁])` is strictly increasing in `[X₁]` and lies in
   `[0, 1)`, fibril elongation net flux `a [X₁] [F⁽⁰⁾] - b [F⁽⁰⁾]` (for `[F⁽⁰⁾] > 0`) is positive
   iff `[X₁] > b / a`, and fibril number `[F⁽⁰⁾]` grows strictly whenever `[X₁] > 0, [Y₅] > 0`.
-/

noncomputable section

namespace BioProblems.Statements.AmyloidBetaFibrilOligomerKinetics

/-- Kinetic parameters for Perez et al. (2019) Eqs. (2)–(10). -/
structure Params where
  a1 : ℝ       -- primary nucleation rate constant (nucleus size n = 5)
  b1 : ℝ       -- nucleus dissociation rate constant
  a : ℝ        -- fibril elongation & initiation rate constant
  b : ℝ        -- fibril monomer dissociation rate constant
  k2 : ℝ       -- secondary nucleation rate constant (≥ 0)
  alpha1 : ℝ   -- off-pathway intermediate nucleation rate constant
  alpha : ℝ    -- off-pathway intermediate-to-final oligomer conversion rate
  beta : ℝ     -- off-pathway oligomer dissociation rate constant
  zeta : ℝ     -- ZAβ3–Aβ monomer association rate constant
  eta : ℝ      -- ZAβ3–Aβ monomer dissociation rate constant
  zabTotal : ℝ -- total added ZAβ3 affibody concentration
  k : ℕ        -- intermediate globular oligomer size (best fit k = 2)
  m : ℕ        -- final globular oligomer size (best fit m = 5)

/-- Biological positivity and oligomer size ordering `1 ≤ k < m`. -/
def Params.Valid (p : Params) : Prop :=
  0 < p.a1 ∧ 0 < p.b1 ∧ 0 < p.a ∧ 0 < p.b ∧ 0 ≤ p.k2 ∧
  0 < p.alpha1 ∧ 0 < p.alpha ∧ 0 < p.beta ∧
  0 < p.zeta ∧ 0 < p.eta ∧ 0 ≤ p.zabTotal ∧
  1 ≤ p.k ∧ p.k < p.m

/-- Six-species state of the uninhibited on- and off-pathway amyloid aggregation system (Eqs. 2–7). -/
structure State where
  x1 : ℝ  -- [X₁]: free monomer concentration
  y5 : ℝ  -- [Y₅]: on-pathway pentameric nucleus concentration (n = 5)
  zk : ℝ  -- [Z_k]: off-pathway intermediate oligomer concentration
  zm : ℝ  -- [Z_m]: off-pathway final globular oligomer concentration
  f0 : ℝ  -- [F⁽⁰⁾]: rigid fibril number concentration
  f1 : ℝ  -- [F⁽¹⁾]: monomer concentration incorporated into rigid fibrils

/-- Seven-species state including free ZAβ3 affibody concentration (Eqs. 8–10). -/
structure InhibitedState where
  base : State
  zab : ℝ -- [ZAβ3]: free affibody concentration

/-- Published Eq. (2): monomer rate `d[X₁]/dt` (omits `-a [X₁] [Y₅]`). -/
def dx1_pub (p : Params) (s : State) : ℝ :=
  -5 * p.a1 * s.x1 ^ 5 + 5 * p.b1 * s.y5
  - p.a * s.x1 * s.f0 + p.b * s.f0
  - (p.k : ℝ) * p.alpha1 * s.x1 ^ p.k + (p.k : ℝ) * p.beta * s.zk
  - ((p.m - p.k : ℕ) : ℝ) * p.alpha * s.x1 ^ (p.m - p.k) * s.zk
  + ((p.m - p.k : ℕ) : ℝ) * p.beta * s.zm
  - 5 * p.k2 * s.x1 ^ 5 * s.f1

/-- Stoichiometrically corrected monomer rate restoring `-a [X₁] [Y₅]` for `Y₅ + X₁ → F₆`. -/
def dx1_corr (p : Params) (s : State) : ℝ :=
  dx1_pub p s - p.a * s.x1 * s.y5

/-- Published Eq. (3): on-pathway nucleus rate `d[Y₅]/dt`. -/
def dy5 (p : Params) (s : State) : ℝ :=
  p.a1 * s.x1 ^ 5 - p.b1 * s.y5 - p.a * s.x1 * s.y5 + p.k2 * s.x1 ^ 5 * s.f1

/-- Published Eq. (4): off-pathway intermediate rate `d[Z_k]/dt`. -/
def dzk (p : Params) (s : State) : ℝ :=
  (p.alpha1 * s.x1 ^ p.k - p.beta * s.zk) - (p.alpha * s.x1 ^ (p.m - p.k) * s.zk - p.beta * s.zm)

/-- Published Eq. (5): off-pathway final oligomer rate `d[Z_m]/dt`. -/
def dzm (p : Params) (s : State) : ℝ :=
  p.alpha * s.x1 ^ (p.m - p.k) * s.zk - p.beta * s.zm

/-- Published Eq. (6): fibril number rate `d[F⁽⁰⁾]/dt` (with `n = 5`). -/
def df0 (p : Params) (s : State) : ℝ :=
  p.a * s.x1 * s.y5

/-- Published Eq. (7): fibril mass rate `d[F⁽¹⁾]/dt` (with `n + 1 = 6`). -/
def df1 (p : Params) (s : State) : ℝ :=
  6 * p.a * s.x1 * s.y5 + p.a * s.x1 * s.f0 - p.b * s.f0

/-- Published Eq. (10): free ZAβ3 affibody rate `d[ZAβ3]/dt`. -/
def dzab (p : Params) (st : InhibitedState) : ℝ :=
  -p.zeta * st.zab * st.base.x1 + p.eta * (p.zabTotal - st.zab)

/-- Published Eq. (9): ZAβ3-inhibited monomer rate (also omits `-a [X₁] [Y₅]`). -/
def dx1_inh_pub (p : Params) (st : InhibitedState) : ℝ :=
  dx1_pub p st.base + dzab p st

/-- Stoichiometrically corrected ZAβ3-inhibited monomer rate. -/
def dx1_inh_corr (p : Params) (st : InhibitedState) : ℝ :=
  dx1_corr p st.base + dzab p st

/-- Total monomer mass rate of change for uninhibited published Eqs. (2)–(7). -/
def dMass_pub (p : Params) (s : State) : ℝ :=
  dx1_pub p s + 5 * dy5 p s + (p.k : ℝ) * dzk p s + (p.m : ℝ) * dzm p s + df1 p s

/-- Total monomer mass rate of change for stoichiometrically corrected uninhibited system. -/
def dMass_corr (p : Params) (s : State) : ℝ :=
  dx1_corr p s + 5 * dy5 p s + (p.k : ℝ) * dzk p s + (p.m : ℝ) * dzm p s + df1 p s

/-- Total monomer mass rate of change for ZAβ3-inhibited published Eqs. (3)–(7), (9)–(10),
    including bound monomer `[ZAβ3·X₁] = [ZAβ3]_T - [ZAβ3]` whose rate is `-dzab`. -/
def dMass_inh_pub (p : Params) (st : InhibitedState) : ℝ :=
  dx1_inh_pub p st + 5 * dy5 p st.base + (p.k : ℝ) * dzk p st.base + (p.m : ℝ) * dzm p st.base
  + df1 p st.base - dzab p st

/-- Total monomer mass rate of change for stoichiometrically corrected ZAβ3-inhibited system. -/
def dMass_inh_corr (p : Params) (st : InhibitedState) : ℝ :=
  dx1_inh_corr p st + 5 * dy5 p st.base + (p.k : ℝ) * dzk p st.base + (p.m : ℝ) * dzm p st.base
  + df1 p st.base - dzab p st

/-- Total monomer mass buffered in off-pathway oligomers at detailed-balance quasi-equilibrium. -/
def offPathwayBufferedMass (p : Params) (x1 : ℝ) : ℝ :=
  (p.k : ℝ) * (p.alpha1 / p.beta) * x1 ^ p.k
  + (p.m : ℝ) * (p.alpha * p.alpha1 / p.beta ^ 2) * x1 ^ p.m

/-- Equilibrium fraction of total ZAβ3 affibody bound to Aβ monomers. -/
def zabBoundFraction (p : Params) (x1 : ℝ) : ℝ :=
  p.zeta * x1 / (p.eta + p.zeta * x1)

/-- Target 1: Published Eqs. (2) & (9) violate monomer mass conservation by exact residual
    `+a [X₁] [Y₅] > 0`, whereas restoring `-a [X₁] [Y₅]` yields exact conservation `dM/dt = 0`. -/
def TargetPublishedMassBalanceErratumAndRepair : Prop :=
  ∀ p : Params, p.Valid →
    (∀ s : State,
      dMass_pub p s = p.a * s.x1 * s.y5 ∧
      dMass_corr p s = 0 ∧
      (0 < s.x1 → 0 < s.y5 → 0 < dMass_pub p s)) ∧
    (∀ st : InhibitedState,
      dMass_inh_pub p st = p.a * st.base.x1 * st.base.y5 ∧
      dMass_inh_corr p st = 0 ∧
      (0 < st.base.x1 → 0 < st.base.y5 → 0 < dMass_inh_pub p st))

/-- Target 2: Exact off-pathway detailed balance `[Z_k]* = (α₁/β)[X₁]^k`,
    `[Z_m]* = (α α₁/β²)[X₁]^m`, and strict monotonicity of off-pathway monomer buffering. -/
def TargetOffPathwayQuasiEquilibriumAndBuffering : Prop :=
  ∀ p : Params, p.Valid →
    (∀ s : State,
      (dzk p s = 0 ∧ dzm p s = 0) ↔
        (s.zk = (p.alpha1 / p.beta) * s.x1 ^ p.k ∧
         s.zm = (p.alpha * p.alpha1 / p.beta ^ 2) * s.x1 ^ p.m)) ∧
    (∀ x1₁ x1₂ : ℝ, 0 < x1₁ → x1₁ < x1₂ →
      offPathwayBufferedMass p x1₁ < offPathwayBufferedMass p x1₂)

/-- Target 3: Exact ZAβ3 affibody monomer-sequestration equilibrium, bounded strictly monotone
    bound fraction, critical fibril elongation concentration `[X₁] > b/a`, and fibril count growth. -/
def TargetZAbeta3SequestrationAndElongationThreshold : Prop :=
  ∀ p : Params, p.Valid →
    (0 < p.zabTotal →
      ∀ st : InhibitedState, 0 ≤ st.base.x1 →
        (dzab p st = 0 ↔ st.zab = p.eta * p.zabTotal / (p.eta + p.zeta * st.base.x1)) ∧
        (dzab p st = 0 → 0 < st.zab ∧ st.zab ≤ p.zabTotal)) ∧
    (∀ x1 : ℝ, 0 ≤ x1 → 0 ≤ zabBoundFraction p x1 ∧ zabBoundFraction p x1 < 1) ∧
    (∀ x1₁ x1₂ : ℝ, 0 ≤ x1₁ → x1₁ < x1₂ → zabBoundFraction p x1₁ < zabBoundFraction p x1₂) ∧
    (∀ s : State, 0 < s.f0 → (0 < p.a * s.x1 * s.f0 - p.b * s.f0 ↔ p.b / p.a < s.x1)) ∧
    (∀ s : State, 0 < s.x1 → 0 < s.y5 → 0 < df0 p s)

/-- Concrete parameter witness matching Perez et al. (2019) best-fit `k = 2, m = 5` and
    Luheshi et al. ZAβ3 off-rate `η = 1.1 × 10⁻⁴ s⁻¹`. -/
def witnessParams : Params :=
  { a1 := 1 / 1000
    b1 := 1 / 100
    a := 1 / 10
    b := 1 / 1000
    k2 := 1 / 10000
    alpha1 := 1 / 50
    alpha := 1 / 20
    beta := 1 / 10
    zeta := 1 / 100
    eta := 11 / 100000
    zabTotal := 10
    k := 2
    m := 5 }

theorem nonvacuous :
    ∃ p : Params, p.Valid ∧ 0 < p.zabTotal ∧ p.k = 2 ∧ p.m = 5 := by
  refine ⟨witnessParams, ?_, by norm_num [witnessParams], rfl, rfl⟩
  unfold Params.Valid witnessParams
  norm_num

end BioProblems.Statements.AmyloidBetaFibrilOligomerKinetics
