import Mathlib

/-!
# Exact Intracellular–ER Calcium Flux Conservation, Aβ Basal Overload, and IP3R Gating Invariance in Alzheimer's Astrocytes

Source: Liu L, Gao H, Zaikin A, Chen S (2021), *Unraveling Aβ-Mediated Multi-Pathway Calcium
Dynamics in Astrocytes: Implications for Alzheimer's Disease Treatment From Simulations*,
Frontiers in Physiology 12:767892 (`DOI: 10.3389/fphys.2021.767892`, `PMID:34777023`,
`PMC8581622`, CC-BY 4.0).

We formalize the multi-pathway astrocyte cytosolic/ER calcium and IP3 signaling ODE (Eqs. 1–2,
6–13, 18–21) parameterized by amyloid-β oligomer concentration `a ≥ 0`:
1. **Exact Intracellular–ER Calcium Flux Conservation**: Defining total effective astrocyte calcium
   `C_tot = [Ca²⁺]_i + c₁ [Ca²⁺]_ER`, all four nonlinear internal ER fluxes (`J_CICR`, `J_RyR`,
   `J_leak`, `J_SERCA`) cancel identically, leaving `dC_tot/dt = J_VGCC + v₅ + k_in a^k - k₁ [Ca²⁺]_i`.
2. **Exact Aβ Basal Cytosolic Calcium Overload Theorem**: At ANY steady state of the coupled
   cytosol–ER system (`d[Ca²⁺]_i/dt = 0`, `d[Ca²⁺]_ER/dt = 0`), cytosolic calcium is pinned uniquely
   to `[Ca²⁺]_i^* = (J_VGCC + v₅ + k_in a^k) / k₁`, which is **strictly increasing** in amyloid-β
   concentration `a` completely independently of internal ER channel kinetics.
3. **IP3R Inactivation Gate `[0, 1]` Invariance & Calcium Feedback Monotonicity (Eq. 9)**: The
   inactivation gate `h` satisfies strict inward flow on `[0, 1]` and its equilibrium `h_∞` is
   strictly decreasing in cytosolic `[Ca²⁺]_i`.
4. **Competing Multi-Pathway Aβ Effects (Eqs. 19, 21)**: Higher Aβ strictly boosts `J_PLCδ` IP3
   production while strictly attenuating `J_RyR` ER release at fixed `([Ca²⁺]_i, [Ca²⁺]_ER)`
   whenever `[Ca²⁺]_ER > [Ca²⁺]_i > 0`.
-/

namespace BioProblems.Statements.AlzheimerAstrocyteCalcium

/-- Positive biophysical parameters of the Liu–Gao–Zaikin–Chen (2021) Aβ astrocyte calcium model. -/
structure AstrocyteParams where
  c1 : ℝ
  v5 : ℝ
  kin : ℝ
  kexp : ℝ
  k1 : ℝ
  a2 : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  k0 : ℝ
  k2 : ℝ
  kd : ℝ
  kRyR : ℝ
  v4 : ℝ
  kPLCd : ℝ
  alpha : ℝ
  k4 : ℝ
  h_c1 : 0 < c1
  h_v5 : 0 < v5
  h_kin : 0 < kin
  h_kexp : 0 < kexp
  h_k1 : 0 < k1
  h_a2 : 0 < a2
  h_d1 : 0 < d1
  h_d2 : 0 < d2
  h_d3 : 0 < d3
  h_k0 : 0 ≤ k0
  h_k2 : 0 < k2
  h_kd : 0 < kd
  h_kRyR : 0 < kRyR
  h_v4 : 0 < v4
  h_kPLCd : 0 < kPLCd
  h_alpha_lo : 0 ≤ alpha
  h_alpha_hi : alpha < 1
  h_k4 : 0 < k4

/-- Aβ-dependent transmembrane influx `J_in(a) = v₅ + k_in a^k` (Eq. 18). -/
noncomputable def jIn (p : AstrocyteParams) (a : ℝ) : ℝ :=
  p.v5 + p.kin * a ^ p.kexp

/-- Plasma-membrane extrusion flux `J_out = k₁ [Ca²⁺]_i` (Eq. 13). -/
def jOut (p : AstrocyteParams) (CaI : ℝ) : ℝ :=
  p.k1 * CaI

/-- Cytosolic calcium ODE RHS (Eq. 1) for arbitrary internal ER fluxes. -/
noncomputable def dCaI (p : AstrocyteParams) (jVGCC jCICR jRyR jLeak jSERCA a CaI : ℝ) : ℝ :=
  jVGCC - jOut p CaI + jIn p a + jCICR + jRyR + jLeak - jSERCA

/-- ER calcium ODE RHS (Eq. 2). -/
noncomputable def dCaER (p : AstrocyteParams) (jCICR jRyR jLeak jSERCA : ℝ) : ℝ :=
  (jSERCA - jCICR - jRyR - jLeak) / p.c1

/-- IP3R inactivation gate opening rate `Q₂([IP3]) = d₂ ([IP3] + d₁) / ([IP3] + d₃)` (Eq. 9). -/
noncomputable def q2Rate (p : AstrocyteParams) (IP3 : ℝ) : ℝ :=
  p.d2 * (IP3 + p.d1) / (IP3 + p.d3)

/-- IP3R inactivation gate ODE RHS (Eq. 9): `dh/dt = a₂ Q₂([IP3]) (1 - h) - a₂ [Ca²⁺]_i h`. -/
noncomputable def dhGate (p : AstrocyteParams) (CaI IP3 h : ℝ) : ℝ :=
  p.a2 * q2Rate p IP3 * (1 - h) - p.a2 * CaI * h

/-- Equilibrium IP3R inactivation gate `h_∞ = Q₂([IP3]) / (Q₂([IP3]) + [Ca²⁺]_i)`. -/
noncomputable def hGateEq (p : AstrocyteParams) (CaI IP3 : ℝ) : ℝ :=
  q2Rate p IP3 / (q2Rate p IP3 + CaI)

/-- Aβ-modulated RyR ER release flux `J_RyR` (Eq. 19). -/
noncomputable def jRyRFlux (p : AstrocyteParams) (a CaI CaER : ℝ) : ℝ :=
  (p.k0 + p.k2 * CaI ^ 3 / ((p.kd + p.kRyR * a) ^ 3 + CaI ^ 3)) * (CaER - CaI)

/-- Aβ-modulated PLCδ IP3 synthesis flux `J_PLCδ` (Eq. 21). -/
noncomputable def jPLCdFlux (p : AstrocyteParams) (a CaI : ℝ) : ℝ :=
  (p.v4 + p.kPLCd * a) * (CaI + (1 - p.alpha) * p.k4) / (CaI + p.k4)

/-- Target 1: Exact cytosol–ER total calcium conservation and unique Aβ-increasing basal steady state. -/
def TargetCalciumConservationAndOverload : Prop :=
  (∀ (p : AstrocyteParams) (jVGCC jCICR jRyR jLeak jSERCA a CaI : ℝ),
    dCaI p jVGCC jCICR jRyR jLeak jSERCA a CaI + p.c1 * dCaER p jCICR jRyR jLeak jSERCA =
      jVGCC + jIn p a - jOut p CaI) ∧
  (∀ (p : AstrocyteParams) (jVGCC jCICR jRyR jLeak jSERCA a CaI : ℝ),
    dCaI p jVGCC jCICR jRyR jLeak jSERCA a CaI = 0 →
    dCaER p jCICR jRyR jLeak jSERCA = 0 →
    CaI = (jVGCC + jIn p a) / p.k1) ∧
  (∀ (p : AstrocyteParams) (jVGCC a1 a2 : ℝ),
    0 ≤ a1 → a1 < a2 →
    (jVGCC + jIn p a1) / p.k1 < (jVGCC + jIn p a2) / p.k1)

/-- Target 2: IP3R gate `[0, 1]` strict inward flow and strict calcium-induced inactivation. -/
def TargetIP3RGateInvariance : Prop :=
  (∀ (p : AstrocyteParams) (CaI IP3 : ℝ),
    0 < CaI → 0 ≤ IP3 →
    0 < dhGate p CaI IP3 0 ∧ dhGate p CaI IP3 1 < 0 ∧
    0 < hGateEq p CaI IP3 ∧ hGateEq p CaI IP3 < 1 ∧
    dhGate p CaI IP3 (hGateEq p CaI IP3) = 0) ∧
  (∀ (p : AstrocyteParams) (Ca1 Ca2 IP3 : ℝ),
    0 ≤ IP3 → 0 < Ca1 → Ca1 < Ca2 →
    hGateEq p Ca2 IP3 < hGateEq p Ca1 IP3)

/-- Target 3: Exact competing Aβ pathway monotonicities (`J_PLCδ` strictly rises, `J_RyR` strictly drops). -/
def TargetMultiPathwayAbetaMonotonicity : Prop :=
  (∀ (p : AstrocyteParams) (a1 a2 CaI : ℝ),
    0 ≤ CaI → a1 < a2 → jPLCdFlux p a1 CaI < jPLCdFlux p a2 CaI) ∧
  (∀ (p : AstrocyteParams) (a1 a2 CaI CaER : ℝ),
    0 ≤ a1 → a1 < a2 → 0 < CaI → CaI < CaER →
    jRyRFlux p a2 CaI CaER < jRyRFlux p a1 CaI CaER)

/-- Non-vacuity witness with positive astrocyte biophysical constants. -/
theorem nonvacuous : ∃ p : AstrocyteParams, 0 < jIn p 1 ∧ 0 < jPLCdFlux p 1 1 := by
  refine ⟨{
    c1 := 37 / 200, v5 := 1 / 40, kin := 1 / 10, kexp := 2, k1 := 1 / 2,
    a2 := 1 / 5, d1 := 13 / 100, d2 := 1, d3 := 94 / 100,
    k0 := 1 / 100, k2 := 1 / 5, kd := 13 / 100, kRyR := 1 / 10,
    v4 := 3 / 5, kPLCd := 1 / 5, alpha := 4 / 5, k4 := 11 / 10
    h_c1 := by norm_num
    h_v5 := by norm_num
    h_kin := by norm_num
    h_kexp := by norm_num
    h_k1 := by norm_num
    h_a2 := by norm_num
    h_d1 := by norm_num
    h_d2 := by norm_num
    h_d3 := by norm_num
    h_k0 := by norm_num
    h_k2 := by norm_num
    h_kd := by norm_num
    h_kRyR := by norm_num
    h_v4 := by norm_num
    h_kPLCd := by norm_num
    h_alpha_lo := by norm_num
    h_alpha_hi := by norm_num
    h_k4 := by norm_num
  }, ?_, ?_⟩
  · unfold jIn
    norm_num
  · unfold jPLCdFlux
    norm_num

end BioProblems.Statements.AlzheimerAstrocyteCalcium
