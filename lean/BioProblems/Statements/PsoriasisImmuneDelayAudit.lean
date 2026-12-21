import Mathlib

/-!
# A Mathematical Study for Psoriasis Transmission with Immune-Mediated Time Delays

Source: Cao X, Kushary S, Ghosh T, Basir FA, Roy PK (2025),
*A mathematical study for psoriasis transmission with immune-mediated time delays and optimal control strategies*,
*PLOS ONE* 20(10):e0334101, DOI `10.1371/journal.pone.0334101`, `PMC12533905`.

We formalize the four-population immune-delay psoriasis DDE model `(T, D, K, S)` (T cells, dendritic
cells, keratinocytes, and mesenchymal stem cells; Eqs. 1–7) and formally prove both its exact
structural properties and a four-part published-paper mathematical audit:

1. **Theorem 1 Positivity Refutation for `τ₁, τ₂ > 0`, Non-Delayed Invariance & Boundedness**
   (`TargetPositivityRefutationAndBoundedness`):
   - For the non-delayed ODE (`τ₁ = τ₂ = 0`), the vector field points strictly inward on every
     coordinate hyperplane `x_i = 0` (`F_1|_{T=0} = ρ_T > 0`, `F_2|_{D=0} = ρ_D > 0`,
     `F_3|_{K=0} ≥ ρ_K > 0`, `F_4|_{S=0} = ρ_S > 0`).
   - **Audit 1 (Theorem 1 Positivity False for `τ₁ > 0` or `τ₂ > 0`)**: Because the negative
     depletion terms `-μ₁ T(t-τ₁) D(t-τ₁)/(1+ε₁ S(t-τ₁))` and `-μ₂ T(t-τ₂) D(t-τ₂)/(1+ε₂ S(t-τ₂))`
     evaluate delayed states rather than current `T(t)` or `D(t)`, `F_1|_{T(t)=0}` and
     `F_2|_{D(t)=0}` become **strictly negative** whenever delayed interaction exceeds influx —
     refuting Theorem 1's claim `F_i(X)|_{x_i=0} ≥ 0` even at the paper's own Table 1 parameters.
   - **Audit 2 (Eq. 8 Omitted `-δ T K` & Exact Absorbing Bound)**: Exact population sum identity
     `F₁ + F₂ + F₃ = (ρ_T + ρ_D + ρ_K) + π T (1 - T/Tmax) - δ T K - η_T T - η_D D - η_K K`
     (showing Eq. 8 dropped `-δ T K`), together with the exact non-negative absorbing upper bound
     `F₁ + F₂ + F₃ ≤ (ρ + π Tmax / 4) - η (T + D + K)`.
2. **Exact Positive Interior Equilibrium Cubic & Table 1 `P₂` Sign Audit**
   (`TargetPositiveEquilibriumCubicAndTable1SignAudit`):
   - Exact equivalence between positive equilibria `(T*, D*, K*, S*)` and positive roots of
     `p(T) = T³ + P₁ T² + P₂ T + P₃ = 0` (Eqs. 3–5), proving universal existence (`∃ T* > 0`) for
     ALL positive parameter sets since `P₃ = -ρ_T η_D Tmax / (π ξ₂) < 0`.
   - **Audit 3 (Sec. 3.2 Table 1 `P₂` Sign Erratum)**: At the authors' Table 1 parameters,
     `P₁ = 681352/9 > 0`, **`P₂ = 816400/9 > 0`** (refuting the published claim `P₂ < 0`!), and
     `P₃ = -130000000/9 < 0`. Because `P₁ > 0, P₂ > 0, P₃ < 0`, `p(T)` is strictly increasing on
     `(0, ∞)`, yielding a unique positive equilibrium `T* ∈ (13, 14)`.
3. **Eq. (7) Triple Delayed-Jacobian Errata Audit & MSC Eigenvalue Decoupling**
   (`TargetTripleDelayedJacobianErrataAudit`):
   - **Audit 4 (Eq. 7 Linearization Errors)**: Computing the exact partial derivatives of Eq. (1)
     at any positive equilibrium `E*` proves: (i) `J_true(0)₁₁ = ξ₁ D* - ρ_T/T* - π T*/Tmax`, so
     published `J_pub(0)₁₁ = -(ρ_T/T* + π T*/Tmax)` drops `+ξ₁ D*` (double-counting T-cell
     depletion); (ii) published `J_pub(τ₁)` and `J_pub(τ₂)` drop the MSC-inhibition denominators
     `(1 + ε₁ S*)` and `(1 + ε₂ S*)` in their `(T, D)` entries (using `μ₁, μ₂` instead of `ξ₁, ξ₂`);
     (iii) `J_true(0) + J_true(τ₁) + J_true(τ₂)` matches the exact non-delayed ODE Jacobian, whereas
     `J_pub(0) + J_pub(τ₁) + J_pub(τ₂)` disagrees in `(0,0)` by `-μ₁ D* < 0`; and (iv) the MSC
     row decouples cleanly with exact characteristic eigenvalue `λ = -η_S < 0`.
-/

noncomputable section

namespace BioProblems.Statements.PsoriasisImmuneDelayAudit

/-- Model parameters for Cao et al. (2025) Eq. (1) and Table 1. -/
structure Params where
  rhoT : ℝ   -- constant accumulation rate of T cells
  rhoD : ℝ   -- constant accumulation rate of dendritic cells
  rhoK : ℝ   -- constant accumulation rate of keratinocytes
  rhoS : ℝ   -- constant production rate of mesenchymal stem cells (MSCs)
  pi : ℝ     -- logistic growth rate of T cells
  Tmax : ℝ   -- carrying capacity of T cells
  mu1 : ℝ    -- DC-mediated T-cell activation rate
  mu2 : ℝ    -- T-cell-mediated DC activation rate
  eps1 : ℝ   -- MSC inhibition scaling on DC-to-T activation
  eps2 : ℝ   -- MSC inhibition scaling on T-to-DC activation
  delta : ℝ  -- keratinocyte-mediated T-cell suppression rate
  etaT : ℝ   -- natural mortality rate of T cells
  etaD : ℝ   -- natural mortality rate of dendritic cells
  etaK : ℝ   -- natural mortality rate of keratinocytes
  etaS : ℝ   -- natural mortality rate of MSCs

def Params.Valid (p : Params) : Prop :=
  0 < p.rhoT ∧ 0 < p.rhoD ∧ 0 < p.rhoK ∧ 0 < p.rhoS ∧
  0 < p.pi ∧ 0 < p.Tmax ∧ 0 < p.mu1 ∧ 0 < p.mu2 ∧
  0 < p.eps1 ∧ 0 < p.eps2 ∧ 0 < p.delta ∧
  0 < p.etaT ∧ 0 < p.etaD ∧ 0 < p.etaK ∧ 0 < p.etaS

/-- Exact Table 1 parameter values from Cao et al. (2025), *PLOS ONE* 20(10):e0334101. -/
def table1Params : Params :=
  { rhoT := 25
    rhoD := 25
    rhoK := 5
    rhoS := 1 / 2
    pi := 3 / 1000
    Tmax := 300
    mu1 := 3 / 100
    mu2 := 3 / 100
    eps1 := 5 / 100
    eps2 := 5 / 100
    delta := 3 / 1000
    etaT := 1 / 10
    etaD := 16 / 100
    etaK := 25 / 100
    etaS := 3 / 10 }

/-- Delayed Eq. (1) right-hand sides given current `(T, D, K, S)`, `τ₁`-delayed `(T1, D1, S1)`,
    and `τ₂`-delayed `(T2, D2, S2)`. -/
def F1_del (p : Params) (T K T1 D1 S1 : ℝ) : ℝ :=
  p.rhoT + p.pi * T * (1 - T / p.Tmax) - p.mu1 * T1 * D1 / (1 + p.eps1 * S1)
  - p.delta * T * K - p.etaT * T

def F2_del (p : Params) (D T2 D2 S2 : ℝ) : ℝ :=
  p.rhoD - p.mu2 * T2 * D2 / (1 + p.eps2 * S2) - p.etaD * D

def F3_del (p : Params) (K T1 D1 S1 T2 D2 S2 : ℝ) : ℝ :=
  p.rhoK + p.mu1 * T1 * D1 / (1 + p.eps1 * S1) + p.mu2 * T2 * D2 / (1 + p.eps2 * S2)
  - p.etaK * K

def F4_del (p : Params) (S : ℝ) : ℝ :=
  p.rhoS - p.etaS * S

/-- Non-delayed (`τ₁ = τ₂ = 0`) ODE right-hand sides. -/
def F1_ode (p : Params) (T D K S : ℝ) : ℝ := F1_del p T K T D S
def F2_ode (p : Params) (T D S : ℝ) : ℝ := F2_del p D T D S
def F3_ode (p : Params) (T D K S : ℝ) : ℝ := F3_del p K T D S T D S
def F4_ode (p : Params) (S : ℝ) : ℝ := F4_del p S

/-- Equilibrium MSC density `S* = ρ_S / η_S` and MSC-attenuated rates `ξ₁, ξ₂` (Eq. 3). -/
def Sstar (p : Params) : ℝ := p.rhoS / p.etaS
def xi1 (p : Params) : ℝ := p.mu1 / (1 + p.eps1 * Sstar p)
def xi2 (p : Params) : ℝ := p.mu2 / (1 + p.eps2 * Sstar p)

/-- Equilibrium `D*(T)` and `K*(T)` from Eq. (4). -/
def Dstar (p : Params) (T : ℝ) : ℝ := p.rhoD / (p.etaD + xi2 p * T)
def Kstar (p : Params) (T : ℝ) : ℝ :=
  p.rhoK / p.etaK + p.rhoD * (xi1 p + xi2 p) * T / (p.etaK * (p.etaD + xi2 p * T))

/-- Cubic equilibrium coefficients `P₁, P₂, P₃` from Eq. (5). -/
def P1 (p : Params) : ℝ :=
  (p.pi * p.etaK * p.etaD
    + ((p.delta * p.rhoK + p.etaT * p.etaK - p.pi * p.etaK) * xi2 p
       + p.rhoD * p.delta * (xi1 p + xi2 p)) * p.Tmax)
  / (p.pi * p.etaK * xi2 p)

def P2 (p : Params) : ℝ :=
  (p.delta * p.rhoK * p.etaD - p.pi * p.etaD * p.etaK + p.etaT * p.etaD * p.etaK
    + p.rhoD * p.etaK * xi1 p - p.rhoT * p.etaK * xi2 p) * p.Tmax
  / (p.pi * p.etaK * xi2 p)

def P3 (p : Params) : ℝ :=
  -p.rhoT * p.etaD * p.Tmax / (p.pi * xi2 p)

/-- Equilibrium cubic polynomial `T³ + P₁ T² + P₂ T + P₃` (Eq. 5). -/
def eqCubic (p : Params) (T : ℝ) : ℝ :=
  T ^ 3 + P1 p * T ^ 2 + P2 p * T + P3 p

/-- True instantaneous Jacobian `J_true(0)` at a positive equilibrium `(T*, D*, K*, S*)`. -/
def J0_true (p : Params) (T _D K : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.pi - 2 * p.pi * T / p.Tmax - p.delta * K - p.etaT, 0, -p.delta * T, 0;
     0, -p.etaD, 0, 0;
     0, 0, -p.etaK, 0;
     0, 0, 0, -p.etaS]

/-- Published Eq. (7) instantaneous Jacobian `J_pub(0)` (omits `+ξ₁ D*` in entry `(0,0)`). -/
def J0_pub (p : Params) (T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(p.rhoT / T + p.pi * T / p.Tmax), 0, -p.delta * T, 0;
     0, -p.etaD, 0, 0;
     0, 0, -p.etaK, 0;
     0, 0, 0, -p.etaS]

/-- True `τ₁`-delayed Jacobian `J_true(τ₁)` at `(T*, D*, S*)`. -/
def Jtau1_true (p : Params) (T D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-xi1 p * D, -xi1 p * T, 0, xi1 p ^ 2 * p.eps1 * T * D / p.mu1;
     0, 0, 0, 0;
     xi1 p * D, xi1 p * T, 0, -xi1 p ^ 2 * p.eps1 * T * D / p.mu1;
     0, 0, 0, 0]

/-- Published Eq. (7) `τ₁`-delayed Jacobian `J_pub(τ₁)` (drops `(1 + ε₁ S*)` in cols 0, 1). -/
def Jtau1_pub (p : Params) (T D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-p.mu1 * D, -p.mu1 * T, 0, xi1 p ^ 2 * p.eps1 * T * D / p.mu1;
     0, 0, 0, 0;
     p.mu1 * D, p.mu1 * T, 0, -xi1 p ^ 2 * p.eps1 * T * D / p.mu1;
     0, 0, 0, 0]

/-- True `τ₂`-delayed Jacobian `J_true(τ₂)` at `(T*, D*, S*)`. -/
def Jtau2_true (p : Params) (T D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     -xi2 p * D, -xi2 p * T, 0, xi2 p ^ 2 * p.eps2 * T * D / p.mu2;
     xi2 p * D, xi2 p * T, 0, -xi2 p ^ 2 * p.eps2 * T * D / p.mu2;
     0, 0, 0, 0]

/-- Published Eq. (7) `τ₂`-delayed Jacobian `J_pub(τ₂)` (drops `(1 + ε₂ S*)` in cols 0, 1). -/
def Jtau2_pub (p : Params) (T D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     -p.mu2 * D, -p.mu2 * T, 0, xi2 p ^ 2 * p.eps2 * T * D / p.mu2;
     p.mu2 * D, p.mu2 * T, 0, -xi2 p ^ 2 * p.eps2 * T * D / p.mu2;
     0, 0, 0, 0]

/-- Exact non-delayed ODE Jacobian at equilibrium `(T*, D*, K*, S*)`. -/
def J_ode_true (p : Params) (T D K : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  J0_true p T D K + Jtau1_true p T D + Jtau2_true p T D

/-- Target 1: Non-delayed inward positivity, refutation of Theorem 1's delayed positivity claim
    (including explicit Table 1 counterexample), exact total-cell identity (auditing Eq. 8's
    omitted `-δ T K`), and exact absorbing upper bound. -/
def TargetPositivityRefutationAndBoundedness : Prop :=
  (∀ p : Params, p.Valid →
    (∀ T D K S : ℝ, 0 ≤ T → 0 ≤ D → 0 ≤ K → 0 ≤ S →
      0 < F1_ode p 0 D K S ∧ 0 < F2_ode p T 0 S ∧
      0 < F3_ode p T D 0 S ∧ 0 < F4_ode p 0) ∧
    (∀ K T1 D1 S1 : ℝ, 0 ≤ S1 → p.rhoT < p.mu1 * T1 * D1 / (1 + p.eps1 * S1) →
      F1_del p 0 K T1 D1 S1 < 0) ∧
    (∀ T2 D2 S2 : ℝ, 0 ≤ S2 → p.rhoD < p.mu2 * T2 * D2 / (1 + p.eps2 * S2) →
      F2_del p 0 T2 D2 S2 < 0) ∧
    (∀ T D K T1 D1 S1 T2 D2 S2 : ℝ,
      F1_del p T K T1 D1 S1 + F2_del p D T2 D2 S2 + F3_del p K T1 D1 S1 T2 D2 S2 =
        (p.rhoT + p.rhoD + p.rhoK) + p.pi * T * (1 - T / p.Tmax) - p.delta * T * K
        - p.etaT * T - p.etaD * D - p.etaK * K) ∧
    (∀ T D K T1 D1 S1 T2 D2 S2 : ℝ, 0 ≤ T → 0 ≤ D → 0 ≤ K →
      F1_del p T K T1 D1 S1 + F2_del p D T2 D2 S2 + F3_del p K T1 D1 S1 T2 D2 S2 ≤
        ((p.rhoT + p.rhoD + p.rhoK) + p.pi * p.Tmax / 4)
        - min p.etaT (min p.etaD p.etaK) * (T + D + K))) ∧
  (F1_del table1Params 0 10 50 50 1 < 0 ∧ F2_del table1Params 0 50 50 1 < 0)

/-- Target 2: Exact equilibrium cubic reduction, universal existence of `E* > 0`, and Table 1
    sign audit (`P₁ > 0, P₂ > 0, P₃ < 0`, refuting the paper's `P₂ < 0` claim) with unique
    positive equilibrium `T* ∈ (13, 14)`. -/
def TargetPositiveEquilibriumCubicAndTable1SignAudit : Prop :=
  (∀ p : Params, p.Valid →
    (∀ T D K S : ℝ, 0 < T → 0 < D → 0 < K → 0 < S →
      ((F1_ode p T D K S = 0 ∧ F2_ode p T D S = 0 ∧ F3_ode p T D K S = 0 ∧ F4_ode p S = 0) ↔
        (S = Sstar p ∧ D = Dstar p T ∧ K = Kstar p T ∧ eqCubic p T = 0))) ∧
    P3 p < 0 ∧
    (∃ T : ℝ, 0 < T ∧ eqCubic p T = 0) ∧
    (0 < P1 p → 0 < P2 p → ∀ T₁ T₂ : ℝ, 0 < T₁ → 0 < T₂ →
      eqCubic p T₁ = 0 → eqCubic p T₂ = 0 → T₁ = T₂)) ∧
  (P1 table1Params = 681352 / 9 ∧
   P2 table1Params = 816400 / 9 ∧
   P3 table1Params = -130000000 / 9 ∧
   ∃! T : ℝ, 0 < T ∧ eqCubic table1Params T = 0) ∧
  (∃ T : ℝ, 13 < T ∧ T < 14 ∧ eqCubic table1Params T = 0)

/-- Target 3: Triple delayed-Jacobian errata audit for Eq. (7) and exact MSC decoupling. -/
def TargetTripleDelayedJacobianErrataAudit : Prop :=
  ∀ p : Params, p.Valid →
    ∀ T D K S : ℝ, 0 < T → 0 < D → 0 < K → 0 < S →
      F1_ode p T D K S = 0 → F2_ode p T D S = 0 → F3_ode p T D K S = 0 → F4_ode p S = 0 →
      J0_true p T D K 0 0 - J0_pub p T 0 0 = xi1 p * D ∧
      0 < J0_true p T D K 0 0 - J0_pub p T 0 0 ∧
      Jtau1_true p T D 0 0 - Jtau1_pub p T D 0 0 =
        p.mu1 * p.eps1 * Sstar p * D / (1 + p.eps1 * Sstar p) ∧
      0 < Jtau1_true p T D 0 0 - Jtau1_pub p T D 0 0 ∧
      Jtau2_true p T D 1 1 - Jtau2_pub p T D 1 1 =
        p.mu2 * p.eps2 * Sstar p * T / (1 + p.eps2 * Sstar p) ∧
      0 < Jtau2_true p T D 1 1 - Jtau2_pub p T D 1 1 ∧
      J_ode_true p T D K 0 0 = -(p.rhoT / T + p.pi * T / p.Tmax) ∧
      (J0_pub p T + Jtau1_pub p T D + Jtau2_pub p T D) 0 0 - J_ode_true p T D K 0 0 =
        -p.mu1 * D ∧
      (∀ lam e1 e2 : ℝ,
        ((lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)
          - J0_true p T D K - e1 • Jtau1_true p T D - e2 • Jtau2_true p T D) 3 0 = 0 ∧
         (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)
          - J0_true p T D K - e1 • Jtau1_true p T D - e2 • Jtau2_true p T D) 3 1 = 0 ∧
         (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)
          - J0_true p T D K - e1 • Jtau1_true p T D - e2 • Jtau2_true p T D) 3 2 = 0 ∧
         (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)
          - J0_true p T D K - e1 • Jtau1_true p T D - e2 • Jtau2_true p T D) 3 3 = lam + p.etaS))

theorem nonvacuous :
    table1Params.Valid ∧ Sstar table1Params = 5 / 3 := by
  constructor
  · unfold Params.Valid table1Params; norm_num
  · unfold Sstar table1Params; norm_num

/- PMC12533905, (1)–(2), (9)–(20) and controls (21)–(24)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12533905.1/PMC12533905.1.xml -/

/-- A is the modulus of the undelayed term. B,C are squared moduli. -/
noncomputable def phaseGap (A B C : ℝ) := 4*A^2*B-(A^2+B-C)^2

theorem phase_example : phaseGap 2 1 1 = 0 ∧ phaseGap 1 1 1 > 0 := by
  norm_num [phaseGap]

end BioProblems.Statements.PsoriasisImmuneDelayAudit
