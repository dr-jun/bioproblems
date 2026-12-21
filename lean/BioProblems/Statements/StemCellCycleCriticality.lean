import Mathlib

/-!
# Cell Cycle Criticality for Robust Stem Cell Population Control & Two-Compartment Hopf Audit

Source: Simons BD, Karin O (2025/2026), *Cell cycle criticality as a mechanism for robust cell
population control*, Molecular Systems Biology 22(2):4 (`PMC12864836`, `PMID:41199070`,
DOI `10.1038/s44320-025-00164-8`).

We formalize the core mathematical structure of Simons & Karin's cell-cycle criticality stem-cell
homeostasis model (Eqs. 2–18) and prove a critical Routh–Hurwitz stability audit of the
two-compartment differentiated-cell feedback extension (Eqs. 17–18):

1. **Stem-Cell Fate Balance, Discrete-vs-Continuous Growth Inequality & Saddle-Node Divergence**
   (`TargetFateBalanceAndSaddleNodeDivergence`):
   For symmetric stem-cell divisions with self-renewal probability `P_R ∈ [0, 1]` and
   differentiation probability `P_D = 1 - P_R`, the fate bias `θ = P_R - P_D = 2 P_R - 1 ∈ [-1, 1]`
   (Eq. 8) conserves daughter-cell count `(1 + θ) + (1 - θ) = 2` and vanishes iff `P_R = 1/2`.
   The exact continuous-time rate `(1/T) log(1 + θ)` (Eq. 11) satisfies `(1/T) log(1 + θ) ≤ θ / T`
   with equality iff `θ = 0` and exact first-order tangency at homeostasis (validating Eq. 9
   locally while proving Eq. 9 strictly overestimates growth away from `θ = 0`). For the
   deterministic G1–S saddle-node normal form `dx/dt = x² + μ` (Eq. 2, `μ > 0`),
   `x(t) = √μ tan(√μ t)` solves the ODE identically, giving critical G1 passage duration
   `T(μ) = π / √μ` strictly decreasing with derivative `T'(μ) = -(π / 2) μ^(-3/2) < 0` and
   diverging (`T(μ) → +∞` and `-T'(μ) → +∞`) as `μ → 0⁺`.
2. **Single-Compartment Ligand Clearance ODE, Mitogen vs. Chalone Topologies & Stability Sign Law**
   (`TargetSingleCompartmentLigandFeedbackAndTopologySignLaw`):
   The niche-ligand ODE `dl/dt = p - k_deg N l` (Eq. 14) admits the exact `HasDerivAt` solution
   `l(t) = l* + (l₀ - l*) exp(-k_deg N t)` converging exponentially (`Filter.Tendsto`) to the
   quasi-steady state `l*(N) = p / (k_deg N)`. Mitogen feedback `f_RD(N) = α p / (k_deg N)`
   (Eq. 15) has strictly negative slope `f_RD'(N) < 0`, whereas inhibitor/chalone feedback
   `f_DR(N) = β k_deg N / p` (Eq. 16) has strictly positive slope `f_DR'(N) > 0`. For the
   single-compartment stem-cell ODE `dN/dt = (N / Φ(f(N))) θ(Φ(f(N)))` (Eq. 3), linearization at
   homeostasis `θ(T_s) = 0` yields `F'(N_s) = (N_s / T_s) θ'(T_s) Φ'(C_s) f'(N_s)`, so whenever
   `Φ'(C_s) < 0` (mitogen shortens G1), local stability `F'(N_s) < 0` holds iff `θ'(T_s) f'(N_s) > 0`
   (the exact sign criterion `sign(dθ/dT) = sign(df/dN)`, Eq. 13).
3. **Two-Compartment Routh–Hurwitz Hopf-Instability Audit (Eqs. 17–18)**
   (`TargetTwoCompartmentHopfInstabilityAudit`):
   For the two-compartment stem + differentiated cell model
   `dN/dt = (N / T(D)) θ(T(D))`, `dD/dt = (N / T(D))(1 - θ(T(D))) - γ D` (Eqs. 17–18) with
   feedback `T(D) = Φ(g(D))`, homeostasis uniquely fixes `θ(T_s) = 0` and `D_s = N_s / (γ T_s)`.
   Exact `HasDerivAt` linearization gives Jacobian entries `J₁₁ = 0`, `J₁₂ = γ D_s θ' T'`,
   `J₂₁ = 1 / T_s`, and `J₂₂ = -γ (1 + D_s T' (θ' + 1 / T_s))`. While `det(J) = -(γ D_s / T_s) θ' T' > 0`
   matches the paper's sign criterion `θ' T' < 0`, the **trace condition** `tr(J) = J₂₂ < 0`
   imposes the exact additional Routh–Hurwitz bound `D_s T' (θ' + 1 / T_s) > -1`. Consequently,
   correcting Simons & Karin's (2025) claim that two-compartment stability is unchanged:
   - In the **DR topology** (`T' < 0, θ' > 0`), `tr(J)` **always becomes positive** (Hopf
     instability!) whenever criticality amplifies `|T'| > 1 / (D_s (θ' + 1 / T_s))`.
   - In the **RD topology** (`T' > 0, θ' < 0`), stability holds unconditionally for all `T' > 0`
     iff `|θ'| ≤ 1 / T_s`, whereas a steep commitment switch `|θ'| > 1 / T_s` likewise undergoes
     Hopf destabilization once `T' > 1 / (D_s (|θ'| - 1 / T_s))`.
-/

namespace BioProblems.Statements.StemCellCycleCriticality

/-- Symmetric fate balance `θ(P_R) = P_R - (1 - P_R) = 2 P_R - 1` (Eq. 8). -/
def fateBalance (PR : ℝ) : ℝ :=
  PR - (1 - PR)

/-- Exact continuous-time per-capita growth rate `(1 / T) log(1 + θ)` (Eq. 11). -/
noncomputable def exactGrowthRate (T θ : ℝ) : ℝ :=
  Real.log (1 + θ) / T

/-- Linearized per-capita growth rate `θ / T` (Eq. 9). -/
noncomputable def approxGrowthRate (T θ : ℝ) : ℝ :=
  θ / T

/-- Deterministic G1–S saddle-node normal-form trajectory `x(t) = √μ tan(√μ t)` (Eq. 2). -/
noncomputable def saddleNodeTraj (μ t : ℝ) : ℝ :=
  Real.sqrt μ * Real.tan (Real.sqrt μ * t)

/-- Deterministic saddle-node G1 passage time `T(μ) = π / √μ` for `μ > 0`. -/
noncomputable def saddleNodeTime (μ : ℝ) : ℝ :=
  Real.pi / Real.sqrt μ

/-- Sensitivity `-T'(μ) = (π / 2) μ^(-3/2)` of saddle-node passage time. -/
noncomputable def saddleNodeSens (μ : ℝ) : ℝ :=
  (Real.pi / 2) * Real.rpow μ (-(3 : ℝ) / 2)

/-- Quasi-steady-state ligand concentration `l*(N) = p / (k_deg N)` (Eq. 14). -/
noncomputable def ligandQSS (p kDeg N : ℝ) : ℝ :=
  p / (kDeg * N)

/-- Exact analytic solution of the niche-ligand clearance ODE `dl/dt = p - k_deg N l` (Eq. 14). -/
noncomputable def ligandAnalytic (p kDeg N l0 t : ℝ) : ℝ :=
  ligandQSS p kDeg N + (l0 - ligandQSS p kDeg N) * Real.exp (-(kDeg * N) * t)

/-- Mitogen feedback function `f_RD(N) = α p / (k_deg N)` (Eq. 15). -/
noncomputable def mitogenFeedback (α p kDeg N : ℝ) : ℝ :=
  α * p / (kDeg * N)

/-- Inhibitor/chalone feedback function `f_DR(N) = β k_deg N / p` (Eq. 16). -/
noncomputable def chaloneFeedback (β p kDeg N : ℝ) : ℝ :=
  β * kDeg * N / p

/-- Two-compartment stem-cell drift `dN/dt = (N / T) θ(T)` (Eq. 17). -/
noncomputable def stemDrift (Tfn θfn : ℝ → ℝ) (N D : ℝ) : ℝ :=
  N / Tfn D * θfn (Tfn D)

/-- Two-compartment differentiated-cell drift `dD/dt = (N / T)(1 - θ(T)) - γ D` (Eq. 18). -/
noncomputable def diffDrift (Tfn θfn : ℝ → ℝ) (γ N D : ℝ) : ℝ :=
  N / Tfn D * (1 - θfn (Tfn D)) - γ * D

/-- Target 1: Fate balance conservation, exact discrete-vs-continuous growth inequality, and
G1–S saddle-node trajectory, passage time, and critical divergence. -/
def TargetFateBalanceAndSaddleNodeDivergence : Prop :=
  (∀ PR : ℝ, 0 ≤ PR → PR ≤ 1 →
    fateBalance PR = 2 * PR - 1 ∧
    -1 ≤ fateBalance PR ∧ fateBalance PR ≤ 1 ∧
    (fateBalance PR = 0 ↔ PR = 1 / 2) ∧
    (1 + fateBalance PR) + (1 - fateBalance PR) = 2) ∧
  (∀ (T θ : ℝ), 0 < T → -1 < θ →
    exactGrowthRate T θ ≤ approxGrowthRate T θ ∧
    (exactGrowthRate T θ = approxGrowthRate T θ ↔ θ = 0) ∧
    HasDerivAt (exactGrowthRate T) (1 / T) 0) ∧
  (∀ (μ t : ℝ), 0 < μ → Real.cos (Real.sqrt μ * t) ≠ 0 →
    HasDerivAt (saddleNodeTraj μ) ((saddleNodeTraj μ t) ^ 2 + μ) t) ∧
  (∀ (μ : ℝ), 0 < μ →
    0 < saddleNodeTime μ ∧
    HasDerivAt saddleNodeTime (-(saddleNodeSens μ)) μ ∧
    0 < saddleNodeSens μ) ∧
  (Filter.Tendsto saddleNodeTime (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
   Filter.Tendsto saddleNodeSens (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)

/-- Target 2: Niche-ligand ODE exact solution & QSS convergence (Eq. 14), mitogen RD vs. chalone
DR slopes (Eqs. 15–16), and single-compartment homeostatic stability sign law (Eqs. 10–13). -/
def TargetSingleCompartmentLigandFeedbackAndTopologySignLaw : Prop :=
  (∀ (p kDeg N l0 t : ℝ), 0 < p → 0 < kDeg → 0 < N →
    HasDerivAt (ligandAnalytic p kDeg N l0) (p - kDeg * N * ligandAnalytic p kDeg N l0 t) t ∧
    ligandAnalytic p kDeg N l0 0 = l0 ∧
    Filter.Tendsto (ligandAnalytic p kDeg N l0) Filter.atTop (nhds (ligandQSS p kDeg N))) ∧
  (∀ (α β p kDeg N : ℝ), 0 < α → 0 < β → 0 < p → 0 < kDeg → 0 < N →
    HasDerivAt (mitogenFeedback α p kDeg) (-(α * p / (kDeg * N ^ 2))) N ∧
    -(α * p / (kDeg * N ^ 2)) < 0 ∧
    HasDerivAt (chaloneFeedback β p kDeg) (β * kDeg / p) N ∧
    0 < β * kDeg / p) ∧
  (∀ (f Φ θ : ℝ → ℝ) (Ns f' Φ' θ' : ℝ),
    0 < Ns → 0 < Φ (f Ns) → θ (Φ (f Ns)) = 0 →
    HasDerivAt f f' Ns →
    HasDerivAt Φ Φ' (f Ns) →
    HasDerivAt θ θ' (Φ (f Ns)) →
    HasDerivAt (fun N => N / Φ (f N) * θ (Φ (f N))) (Ns / Φ (f Ns) * (θ' * Φ' * f')) Ns ∧
    (Φ' < 0 → (Ns / Φ (f Ns) * (θ' * Φ' * f') < 0 ↔ 0 < θ' * f')))

/-- Target 3: Exact two-compartment equilibrium coupling, exact `2 × 2` Jacobian, Routh–Hurwitz
trace-instability threshold audit for Eqs. (17)–(18), and RD vs. DR criticality dichotomy. -/
def TargetTwoCompartmentHopfInstabilityAudit : Prop :=
  (∀ (Tfn θfn : ℝ → ℝ) (γ Ns Ds : ℝ),
    0 < γ → 0 < Ns → 0 < Tfn Ds →
    ((stemDrift Tfn θfn Ns Ds = 0 ∧ diffDrift Tfn θfn γ Ns Ds = 0) ↔
      (θfn (Tfn Ds) = 0 ∧ Ds = Ns / (γ * Tfn Ds)))) ∧
  (∀ (Tfn θfn : ℝ → ℝ) (γ Ns Ds T' θ' : ℝ),
    0 < γ → 0 < Ns → 0 < Ds → 0 < Tfn Ds →
    θfn (Tfn Ds) = 0 → Ds = Ns / (γ * Tfn Ds) →
    HasDerivAt Tfn T' Ds → HasDerivAt θfn θ' (Tfn Ds) →
    let Ts := Tfn Ds
    let J12 := γ * Ds * θ' * T'
    let J21 := 1 / Ts
    let J22 := -γ * (1 + Ds * T' * (θ' + 1 / Ts))
    HasDerivAt (fun N => stemDrift Tfn θfn N Ds) 0 Ns ∧
    HasDerivAt (fun D => stemDrift Tfn θfn Ns D) J12 Ds ∧
    HasDerivAt (fun N => diffDrift Tfn θfn γ N Ds) J21 Ns ∧
    HasDerivAt (fun D => diffDrift Tfn θfn γ Ns D) J22 Ds ∧
    (0 < -(J12 * J21) ↔ θ' * T' < 0) ∧
    (J22 < 0 ↔ -1 < Ds * T' * (θ' + 1 / Ts))) ∧
  (∀ (γ Ds Ts T' θ' : ℝ), 0 < γ → 0 < Ds → 0 < Ts →
    (T' < 0 → 0 < θ' →
      (1 / (Ds * (θ' + 1 / Ts)) < -T' ↔ 0 < -γ * (1 + Ds * T' * (θ' + 1 / Ts)))) ∧
    (0 < T' → θ' < 0 → -θ' ≤ 1 / Ts →
      -γ * (1 + Ds * T' * (θ' + 1 / Ts)) ≤ -γ ∧ -γ < 0) ∧
    (0 < T' → θ' < 0 → 1 / Ts < -θ' →
      (1 / (Ds * (-θ' - 1 / Ts)) < T' ↔ 0 < -γ * (1 + Ds * T' * (θ' + 1 / Ts)))))

/-- Non-vacuity witness demonstrating an explicit DR differentiated-cell feedback parameter point
(`γ = 1/10`, `D_s = 10`, `T_s = 2`, `θ' = 1/2`, `T' = -1/5`) satisfying the paper's sign criterion
`θ' T' < 0` (`det(J) > 0`) yet violating Routh–Hurwitz trace stability (`tr(J) = +1/10 > 0`, Hopf
destabilization near criticality). -/
theorem nonvacuous :
    let γ : ℝ := 1 / 10
    let Ds : ℝ := 10
    let Ts : ℝ := 2
    let θ' : ℝ := 1 / 2
    let T' : ℝ := -(1 / 5)
    0 < γ ∧ 0 < Ds ∧ 0 < Ts ∧ θ' * T' < 0 ∧
    0 < -γ * (1 + Ds * T' * (θ' + 1 / Ts)) := by
  dsimp only
  norm_num

/- Equations (2)–(7), (17)–(21), mutant rejection and two-compartment feedback, original H3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12864836.1/PMC12864836.1.xml -/

noncomputable def cycleForce (N f : ℝ) := N*f

end BioProblems.Statements.StemCellCycleCriticality
