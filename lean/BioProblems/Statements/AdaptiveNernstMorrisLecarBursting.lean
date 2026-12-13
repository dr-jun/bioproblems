import Mathlib

/-!
# Adaptive Nernst Potential Morris–Lecar Bursting, Charge Depletion Scaling & FHN Time Rescaling

Source: Meier SR, Lancaster JL, Starobin JM (2015), *Bursting Regimes in a Reaction-Diffusion
System with Action Potential-Dependent Equilibrium*, PLoS ONE 10(3):e0122401 (`PMC4379183`,
`PMID:25823018`, DOI `10.1371/journal.pone.0122401`).

We formalize three core mathematical pillars of the conductance-based adaptive-Nernst reaction–
diffusion bursting model (Analysis & Results, Eqs. 1–41, Table 1):

1. **Cylindrical Axon Charge-Depletion `1/d` Law & Morris–Lecar Equilibrium Convex-Hull Bounds**
   (`TargetChargeDepletionAndMorrisLecarConvexHull`):
   From cylindrical surface charge `Q_s = V C (π d L)` (Eq. 1) and intracellular ionic charge
   `Q_i = F [M] (π d^2 L / 4)` (Eq. 2), the depletion ratio `δ = Q_s / Q_i = (4 V C / (F [M])) / d`
   (Eq. 3) cancels both `π` and axon length `L` identically and decreases strictly as `1 / d`.
   In the Morris–Lecar circuit (Eqs. 5–6, 9–13), the sigmoidal gates satisfy `M_∞, W_∞ ∈ (0, 1)`,
   `τ_W ≥ 1 / φ > 0`, `G_eff > 0`, and the conductance-weighted reversal potential `V_eq(V, W)`
   lies strictly inside the convex hull `[min(V_Ca, V_K, V_L), max(V_Ca, V_K, V_L)]`.
2. **Adaptive Nernst Removable-Singularity Resolution, Depolarization Shift & Eqs. (38)–(39)
   Initial-State Audit** (`TargetAdaptiveNernstRemovableSingularityAndShift`):
   Introducing `V_δ = α (V_0 - V)` (Eq. 23) and `ζ = V_δ / (V - V_eq)` (Eq. 24) yields
   `(1 - ζ) (-G_eff (V - V_eq)) = -(1 + α) G_eff (V - (V_eq + α V_0) / (1 + α))` identically
   whenever `V ≠ V_eq`, eliminating the removable singularity at `V = V_eq`. For `α > 0` and
   `V_eq < V_0`, the renormalized equilibrium potential `Ṽ_eq = (V_eq + α V_0)/(1 + α)` is
   strictly increasing in `α` and strictly depolarized (`V_eq < Ṽ_eq < V_0`). Furthermore, for
   Table 1 (`V_3 = 2 mV, V_4 = 30 mV`), we prove `W_∞(-22.9764) < 0.1770`, verifying that the
   cable initial condition `(V_0, W_0) = (-22.9764 mV, 0.1770)` (Eqs. 38–39) has `dW/dt < 0`
   (an on-orbit limit-cycle phase point rather than a fixed point).
3. **Cable Synaptic-Diffusion Equivalence, Continuum `L' = L √(D/D')` Invariance & Mornev FHN
   Global Time Rescaling** (`TargetCableDiffusionScalingAndFHNTimeRescaling`):
   We prove the exact 3-point discrete Laplacian mean-field rewriting (Eqs. 16–19), exact
   continuum dimensionless diffusion invariance `D' / L^2 = D / (L')^2` for `L' = L √(D / D')`
   (Eqs. 40–41), global strict bounds `1 < g(u) < 1 + 4 λ` for the Mornev FitzHugh–Nagumo
   rescaling factor (Eq. 31), and exact chain-rule reduction of Eqs. (29)–(30) under
   `dτ = g(u) dt` to Eqs. (33)–(34).
-/

namespace BioProblems.Statements.AdaptiveNernstMorrisLecarBursting

/-- Surface charge on a cylindrical axon `Q_s = V C (π d L)` (Eq. 1). -/
noncomputable def surfaceCharge (V C d L : ℝ) : ℝ :=
  V * C * (Real.pi * d * L)

/-- Intracellular ionic charge in a cylindrical axon `Q_i = F [M] (π d^2 L / 4)` (Eq. 2). -/
noncomputable def internalCharge (F M d L : ℝ) : ℝ :=
  F * M * (Real.pi * d ^ 2 * L / 4)

/-- Morris–Lecar biophysical parameters (Table 1). -/
structure MorrisLecarParams where
  C : ℝ
  phi : ℝ
  gCa : ℝ
  gK : ℝ
  gL : ℝ
  VCa : ℝ
  VK : ℝ
  VL : ℝ
  V1 : ℝ
  V2 : ℝ
  V3 : ℝ
  V4 : ℝ

/-- Positivity admissibility predicate for Morris–Lecar conductance/rate/scale parameters. -/
def MorrisLecarParams.IsPos (p : MorrisLecarParams) : Prop :=
  0 < p.C ∧ 0 < p.phi ∧ 0 < p.gCa ∧ 0 < p.gK ∧ 0 < p.gL ∧ 0 < p.V2 ∧ 0 < p.V4

/-- Steady-state calcium activation gate `M_∞(V) = (1 + tanh((V - V_1)/V_2)) / 2` (Eq. 11). -/
noncomputable def mInf (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  (1 + Real.tanh ((V - p.V1) / p.V2)) / 2

/-- Steady-state potassium activation gate `W_∞(V) = (1 + tanh((V - V_3)/V_4)) / 2` (Eq. 12). -/
noncomputable def wInf (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  (1 + Real.tanh ((V - p.V3) / p.V4)) / 2

/-- Potassium recovery time constant `τ_W(V) = (φ sech((V - V_3)/(2 V_4)))^{-1} = cosh((V - V_3)/(2 V_4)) / φ`
(Eq. 13). -/
noncomputable def tauW (p : MorrisLecarParams) (V : ℝ) : ℝ :=
  Real.cosh ((V - p.V3) / (2 * p.V4)) / p.phi

/-- Total effective membrane conductance `G_eff(V, W) = g_Ca M_∞(V) + g_K W + g_L` (Eq. 9). -/
noncomputable def gEff (p : MorrisLecarParams) (V W : ℝ) : ℝ :=
  p.gCa * mInf p V + p.gK * W + p.gL

/-- Conductance-weighted membrane equilibrium potential `V_eq(V, W)` (Eq. 10). -/
noncomputable def vEq (p : MorrisLecarParams) (V W : ℝ) : ℝ :=
  (p.gCa * mInf p V * p.VCa + p.gK * W * p.VK + p.gL * p.VL) / gEff p V W

/-- Adaptive Nernst potential shift `V_δ = α (V_0 - V)` (Eq. 23). -/
def vDelta (α V0 V : ℝ) : ℝ :=
  α * (V0 - V)

/-- Dimensionless shift ratio `ζ = V_δ / (V - V_eq)` (Eq. 24). -/
noncomputable def zetaShift (α V0 V Veq : ℝ) : ℝ :=
  vDelta α V0 V / (V - Veq)

/-- Smoothly renormalized adaptive Nernst equilibrium potential `Ṽ_eq = (V_eq + α V_0) / (1 + α)`. -/
noncomputable def vEqAdaptive (α V0 Veq : ℝ) : ℝ :=
  (Veq + α * V0) / (1 + α)

/-- Mornev FitzHugh–Nagumo voltage-dependent time-rescaling factor `g(u)` (Eq. 31). -/
noncomputable def fhnRescaleG (lam u : ℝ) : ℝ :=
  1 + lam * (2 - Real.tanh ((u + 4 / 100) / (1 / 100)) + Real.tanh ((u - 75 / 100) / (1 / 10)))

/-- Target 1: Exact `1/d` charge-depletion scaling (Eqs. 1–3) independent of axon length `L`,
plus Morris–Lecar gating bounds (`M_∞, W_∞ ∈ (0, 1)`, `τ_W ≥ 1/φ > 0`, `G_eff > 0`) and convex-hull
containment of `V_eq(V, W)` (Eqs. 5–6, 9–13). -/
def TargetChargeDepletionAndMorrisLecarConvexHull : Prop :=
  (∀ (V C F M d L : ℝ), 0 < V → 0 < C → 0 < F → 0 < M → 0 < d → 0 < L →
    surfaceCharge V C d L / internalCharge F M d L = (4 * V * C / (F * M)) * (1 / d)) ∧
  (∀ (V C F M d1 d2 L : ℝ), 0 < V → 0 < C → 0 < F → 0 < M → 0 < d1 → d1 < d2 → 0 < L →
    surfaceCharge V C d2 L / internalCharge F M d2 L <
      surfaceCharge V C d1 L / internalCharge F M d1 L) ∧
  (∀ (p : MorrisLecarParams), p.IsPos → ∀ (V W : ℝ), 0 ≤ W →
    0 < mInf p V ∧ mInf p V < 1 ∧
    0 < wInf p V ∧ wInf p V < 1 ∧
    1 / p.phi ≤ tauW p V ∧ 0 < tauW p V ∧
    0 < gEff p V W ∧
    min p.VCa (min p.VK p.VL) ≤ vEq p V W ∧
    vEq p V W ≤ max p.VCa (max p.VK p.VL))

/-- Target 2: Exact removable-singularity resolution of `(1 - ζ)[-G_eff (V - V_eq)]` (Eqs. 20–26),
strict depolarization shift of `Ṽ_eq` in `α`, equilibrium characterization, and rigorous audit
showing `W_∞(-22.9764) < 0.1770` for Table 1 (confirming Eqs. 38–39 is an on-orbit state with
`dW/dt < 0`). -/
def TargetAdaptiveNernstRemovableSingularityAndShift : Prop :=
  (∀ (α V0 V Veq Geff : ℝ), -1 < α → V ≠ Veq →
    (1 - zetaShift α V0 V Veq) * (-Geff * (V - Veq)) =
      -(1 + α) * Geff * (V - vEqAdaptive α V0 Veq)) ∧
  (∀ (α V0 V Veq Geff : ℝ), 0 ≤ α → 0 < Geff →
    (-(1 + α) * Geff * (V - vEqAdaptive α V0 Veq) = 0 ↔ V - Veq = α * (V0 - V))) ∧
  (∀ (V0 Veq α1 α2 : ℝ), Veq < V0 → 0 ≤ α1 → α1 < α2 →
    Veq ≤ vEqAdaptive α1 V0 Veq ∧
    vEqAdaptive α1 V0 Veq < vEqAdaptive α2 V0 Veq ∧
    vEqAdaptive α2 V0 Veq < V0) ∧
  (let pT1 : MorrisLecarParams := {
      C := 20, phi := 4 / 100, gCa := 44 / 10, gK := 8, gL := 2,
      VCa := 130, VK := -84, VL := -60, V1 := -(12 / 10), V2 := 18, V3 := 2, V4 := 30
    }
   wInf pT1 (-(229764 / 10000)) < 1770 / 10000)

/-- Target 3: Exact 3-point finite-difference synaptic coupling identity (Eqs. 16–19), continuum
diffusion-length scaling invariance `D' / L^2 = D / (L')^2` (Eqs. 40–41), global strict bounds
`1 < g(u) < 1 + 4 λ` on Eq. (31), and exact chain-rule reduction of Mornev FHN Eqs. (29)–(30) to
Eqs. (33)–(34). -/
def TargetCableDiffusionScalingAndFHNTimeRescaling : Prop :=
  (∀ (D dx Vi Vp Vm : ℝ), dx ≠ 0 →
    (D / dx ^ 2) * (Vp - 2 * Vi + Vm) = -(2 * D / dx ^ 2) * (Vi - (Vp + Vm) / 2)) ∧
  (∀ (D D' L : ℝ), 0 < D → 0 < D' → 0 < L →
    let L' := L * Real.sqrt (D / D')
    0 < L' ∧ D' / L ^ 2 = D / L' ^ 2) ∧
  (∀ (lam u : ℝ), 0 < lam →
    1 < fhnRescaleG lam u ∧ fhnRescaleG lam u < 1 + 4 * lam ∧
    1 / (1 + 4 * lam) < 1 / fhnRescaleG lam u ∧ 1 / fhnRescaleG lam u < 1) ∧
  (∀ (lam eps0 zeta t fVal dU dV : ℝ) (tau u v U V : ℝ → ℝ),
    0 < lam →
    HasDerivAt tau (fhnRescaleG lam (u t)) t →
    HasDerivAt u (fVal - v t) t →
    HasDerivAt v (eps0 * fhnRescaleG lam (u t) * (zeta * u t - v t)) t →
    (∀ s, u s = U (tau s)) →
    (∀ s, v s = V (tau s)) →
    HasDerivAt U dU (tau t) →
    HasDerivAt V dV (tau t) →
    dU = (1 / fhnRescaleG lam (u t)) * (fVal - v t) ∧
    dV = eps0 * (zeta * u t - v t))

/-- Non-vacuity witness using the exact Table 1 Morris–Lecar parameters and cable simulation
values (`D = 0.01 cm²/s`, `Δx = 0.1 cm`, `Δt = 0.01 ms`, `α = 1`, `V_0 = 6.2 mV`). -/
theorem nonvacuous :
    let p : MorrisLecarParams := {
      C := 20
      phi := 4 / 100
      gCa := 44 / 10
      gK := 8
      gL := 2
      VCa := 130
      VK := -84
      VL := -60
      V1 := -(12 / 10)
      V2 := 18
      V3 := 2
      V4 := 30
    }
    p.IsPos ∧ p.VK < p.VL ∧ p.VL < p.VCa ∧ (0 : ℝ) < 1 / 100 ∧
    (1 / 100 : ℝ) * (1 / 100) / (1 / 10) ^ 2 = 1 / 100 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold MorrisLecarParams.IsPos; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end BioProblems.Statements.AdaptiveNernstMorrisLecarBursting
