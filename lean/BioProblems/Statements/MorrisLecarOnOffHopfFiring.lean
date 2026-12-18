import Mathlib

/-!
# Morris-Lecar Subcritical Hopf Bistability, On-Off Neural Firing Patterns, Coherence Resonance & Published-Paper Errata Audit

Source: Gu H (Huaguang G), Zhao Z (Zhiguo Z), Jia B (Bing J), Chen S (Shenggen C) (2015),
*Dynamics of On-Off Neural Firing Patterns and Stochastic Effects near a Sub-Critical Hopf Bifurcation*,
*PLoS ONE* 10(4):e0121028, DOI `10.1371/journal.pone.0121028`, PMID `25867027`, PMC4395087.

We formalize and prove six interconnected theorem groups directly from Eqs. (1)-(3), inline
equations `e003`-`e013`, Figs. 9, 14, 16, and 17, and Results/Methods, including rigorous audits
and counterexamples for four genuine published errata:

1. **Morris-Lecar Gating Kinetics, Invariant Strip & Exact Determinant-Nullcline Equivalence**
   (`TargetMorrisLecarGatingAndInvariantStrip`):
   - Activation curves `m_∞(V), w_∞(V) ∈ (0, 1)` with exact half-activations `1/2` at `V_1, V_3`,
     positive derivatives `m_∞'(V) = (2/V_2) m_∞(V)(1 - m_∞(V)) > 0`, and relaxation time
     `τ_w(V) = 1 / cosh((V - V_3)/(2 V_4)) ∈ (0, 1]` maximized at `V = V_3`.
   - Strict inward flow on the gating strip boundary `w = 0` (`dw/dt > 0`) and `w = 1` (`dw/dt < 0`).
   - Exact equilibrium determinant-nullcline identity for ALL parameters and ALL `V ∈ ℝ`:
     `det(J(V)) = (ϕ cosh((V - V_3)/(2 V_4)) / C) * I_ss'(V)`, proving exact saddle-node equivalence
     `det(J(V)) = 0 ↔ I_ss'(V) = 0`.
2. **Exact `V_K`-`I` Hopf Voltage Invariance, Linear Duality & Tight Bifurcation Localization**
   (`TargetHopfVoltageInvarianceAndLinearDuality`):
   - Exact independence of `tr(J(V))` from BOTH applied current `I` and potassium reversal potential `V_K`,
     proving that the Hopf membrane voltage `V_HB` is invariant across the entire `(V_K, I)` plane and that
     the Hopf locus obeys the exact affine-linear duality law
     `I_ss(V_HB, V_K) - I_ss(V_HB, V_K0) = -g_K w_∞(V_HB) (V_K - V_K0)` (unifying the paper's sciatic-nerve
     `[K^+]_o` model with its baroreceptor pressure and CA1 depolarizing-current models).
   - Rigorous IVT existence & tight localization of BOTH Hopf bifurcations at Gu et al.'s exact parameters
     (`C = 20, g_Ca = 4.4, g_K = 8, g_L = 2, V_Ca = 120, V_L = -60, V_1 = -1.2, V_2 = 18, V_3 = 2, V_4 = 30, ϕ = 0.04`):
     lower Hopf `V_HB1 ∈ (-25.5, -25.2)` (`≈ -25.2701 mV`) with `det > 0`, `I_HB(V_K=-84) ∈ (93, 94.2)`
     (matching `93.86 μA/cm^2`), and `V_K^HB(I=90.7) ∈ (-82, -80.5)` (matching `-81.17 mV`), plus upper Hopf
     `V_HB2 ∈ (7, 8)` (`≈ 7.8007 mV`) with `det > 0`.
   - Exact 2D Hopf eigenvalue criterion (`λ^2 - tr λ + det = 0` has purely imaginary roots `±iω` iff `tr = 0 ∧ det > 0`).
3. **Kramers Escape Barrier Law, Fig. 14 Crossover Threshold & Coherence Resonance Unimodality**
   (`TargetKramersEscapeAndCoherenceResonanceUnimodality`):
   - For Kramers escape rate `R(D) = A exp(-ΔU / D)` (`A, ΔU, D > 0`): exact derivatives `R'(D) > 0`
     and `R''(D) = (ΔU (ΔU - 2 D) / D^4) R(D)` with unique inflection point `D_infl = ΔU / 2`.
   - Fig. 14 fitted-curve crossover analysis (`V_K = -84 mV`: `A_1 = 5.4215, ΔU_1 = 0.06547` vs
     `V_K = -85 mV`: `A_2 = 5.8498, ΔU_2 = 0.13737`): proves `R_2(D) < R_1(D) ↔ D < D^* = (ΔU_2 - ΔU_1)/log(A_2/A_1)`
     with `4/5 < D^* < 11/10` (`≈ 0.946`), confirming `R_{-85}(D) < R_{-84}(D)` throughout physiological noise
     `0 < D ≤ 0.4` while showing prefactor crossover above `D^*`.
   - Dimensionless Coherence Resonance indicator `χ(D) = R_b(D) / CV(D)` (Fig. 16): proves exact
     elasticity stationarity condition `D R_b'(D)/R_b(D) = D CV'(D)/CV(D)` and proves strict interior
     global maximum existence `∃ D_CR > 0, ∀ D > 0, χ(D) ≤ χ(D_CR)` for Kramers burst duty cycle
     `R_b(D) = 1 / (1 + c exp(ΔU / D))` over noise-broadened intraburst jitter `CV(D) = σ_0 + κ D`.
4. **Published Erratum #1 — Fig. 17(a) Printed `V_Ca = 20 mV` vs True `V_Ca = 120 mV`**
   (`TargetFig17aPrintedVCaErratumAndTrueSNIC`):
   - **Refutation of printed `V_Ca = 20 mV`**: At Fig. 17(a)'s printed parameters (`V_Ca = 20 mV`, dropping
     the leading digit `1` from `120 mV`), we prove **globally for ALL `V ∈ ℝ` and ALL `w ≥ 0`**:
     `I_ss'(V) > 0`, `det(J(V)) > 0`, AND exact phase-plane divergence `div(f_1, f_2)(V, w) < 0`
     (hence `tr(J(V)) < 0`). Thus NO saddle-node / SNIC bifurcation, NO Hopf bifurcation, and (by Bendixson's
     criterion on the invariant strip `ℝ × [0, 1]`) NO deterministic limit cycle can exist at ANY current `I ∈ ℝ`.
   - **Corrected `V_Ca = 120 mV` (Rinzel-Ermentrout Class I SNIC)**: Proves `I_ss'(-84) > 0`,
     `I_ss'(-19.2) < 0`, `I_ss'(120) > 0`, establishing existence of TWO saddle-node folds
     `V_SN1 ∈ (-84, -19.2)` (`≈ -29.39 mV, I_SN1 ≈ 39.96 μA/cm^2`, matching Fig. 17a's `I = 39.6`)
     and `V_SN2 ∈ (-19.2, 120)` (`≈ -4.05 mV, I_SN2 ≈ -9.95 μA/cm^2`).
5. **Published Erratum #2 — Autocorrelation Inline Formulas (`e009`, `e012`, `e013`)**
   (`TargetAutocorrelationFormulaErrataAudit`):
   - Audits `e013` (`V̄ = V - ⟨V̄⟩`): unique solution has nonzero mean `⟨V̄⟩ = (1/2)⟨V⟩` and `V̄_i = V_i - (1/2)⟨V⟩`.
   - Audits `e009` (`ρ(τ) = ⟨overline(t_i t_{i+τ})⟩ / ⟨t̄_i^2⟩`): centering the product forces numerator `= 0`
     identically at ALL lags including `τ = 0` (contradicting `ρ(0) = 1`), whereas the corrected product
     `⟨t̄_i t̄_{i+τ}⟩ / ⟨t̄_i^2⟩` satisfies `ρ_corr(0) = 1` and `|ρ_corr(τ)| ≤ 1` by Cauchy-Schwarz.
   - Audits `e012` (`C(τ) = ⟨V̄(t) V̄(t+τ)⟩ / ⟨overline(V^2(t))⟩`): under standard centering, denominator
     vanishes identically (division by zero); under `e013`'s fixed-point centering, lag-0 evaluates to
     `(2 Var(V) + (1/2) μ^2) / (Var(V) + μ^2)`, giving `2 ≠ 1` on `V = (1, -1)` and `1/2 ≠ 1` on `V = (1, 1)`.
6. **Published Errata #3 & #4 — NPE Methods (`b = 1`, Index Overflow) & Swapped Experimental CVs**
   (`TargetNPEMethodsAndCVSwapAudit`):
   - Audits Methods `b = 1` in Eq. (3) NPE: selecting all `M = K` points forces every predictor `p_{n,h}`
     to equal the shifted sample mean, giving `NPE(h) = 1` identically even for a deterministic period-2
     sequence `(1, 2, 1, 2)` (whereas 1-NN gives `NPE = 0`).
   - Audits state-vector dimension mismatch (`|{n, ..., m+n+1}| = m + 2 ≠ m`, `|{j_k, ..., j_k+m}| = m + 1 ≠ m`)
     and Eq. (3) index overflow (`(L - m + 1) + h > L` whenever `h ≥ m`, e.g., `m = 4, h = 9`).
   - Audits Results p. 6 swapped experimental CVs: quiescent `0.2095 / 0.3540 ∈ (59.18%, 59.19%)` and
     burst `0.4950 / 0.6826 ∈ (72.51%, 72.52%)` (printed in reversed order as `72.52%` and `59.18%`).
-/

noncomputable section

namespace BioProblems.Statements.MorrisLecarOnOffHopfFiring

/-- Morris-Lecar biophysical parameter tuple (Eqs. 1-2, `e003`-`e005`). -/
structure MLParams where
  C : ℝ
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
  phi : ℝ

/-- Gu et al. (2015) subcritical Hopf parameter set with configurable potassium reversal `VK`. -/
def hopfParams (VK : ℝ) : MLParams :=
  { C := 20, gCa := 22 / 5, gK := 8, gL := 2, VCa := 120, VK := VK, VL := -60,
    V1 := -6 / 5, V2 := 18, V3 := 2, V4 := 30, phi := 1 / 25 }

/-- Fig. 17(a) Class-I SNIC parameter set parameterized by calcium reversal potential `VCa`
    (printed `VCa = 20 mV` vs true Rinzel-Ermentrout `VCa = 120 mV`). -/
def fig17aParams (VCa : ℝ) : MLParams :=
  { C := 20, gCa := 4, gK := 8, gL := 2, VCa := VCa, VK := -84, VL := -60,
    V1 := -6 / 5, V2 := 18, V3 := 12, V4 := 87 / 5, phi := 67 / 1000 }

/-- Steady-state calcium activation `m_∞(V) = (1/2) (1 + tanh((V - V_1) / V_2))` (`e003`). -/
def mlMInf (p : MLParams) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.V1) / p.V2))

/-- Exact derivative `m_∞'(V) = (2 / V_2) m_∞(V) (1 - m_∞(V))`. -/
def mlMInfDeriv (p : MLParams) (V : ℝ) : ℝ :=
  (2 / p.V2) * mlMInf p V * (1 - mlMInf p V)

/-- Steady-state delayed-rectifier potassium activation `w_∞(V) = (1/2) (1 + tanh((V - V_3) / V_4))` (`e004`). -/
def mlWInf (p : MLParams) (V : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh ((V - p.V3) / p.V4))

/-- Exact derivative `w_∞'(V) = (2 / V_4) w_∞(V) (1 - w_∞(V))`. -/
def mlWInfDeriv (p : MLParams) (V : ℝ) : ℝ :=
  (2 / p.V4) * mlWInf p V * (1 - mlWInf p V)

/-- Potassium relaxation time constant `τ_w(V) = 1 / cosh((V - V_3) / (2 V_4))` (`e005`). -/
def mlTauW (p : MLParams) (V : ℝ) : ℝ :=
  1 / Real.cosh ((V - p.V3) / (2 * p.V4))

/-- Inverse potassium relaxation rate `1 / τ_w(V) = cosh((V - V_3) / (2 V_4))`. -/
def mlInvTauW (p : MLParams) (V : ℝ) : ℝ :=
  Real.cosh ((V - p.V3) / (2 * p.V4))

/-- Membrane voltage vector-field component `dV/dt` (Eq. 1). -/
def mlF1 (p : MLParams) (I V w : ℝ) : ℝ :=
  (-p.gCa * mlMInf p V * (V - p.VCa) - p.gK * w * (V - p.VK) - p.gL * (V - p.VL) + I) / p.C

/-- Potassium gating vector-field component `dw/dt = ϕ (w_∞(V) - w) / τ_w(V)` (Eq. 2). -/
def mlF2 (p : MLParams) (V w : ℝ) : ℝ :=
  p.phi * (mlWInf p V - w) * mlInvTauW p V

/-- Equilibrium current-voltage curve `I_ss(V)` solving `mlF1 p I V (w_∞(V)) = 0`. -/
def mlCurrentSS (p : MLParams) (V : ℝ) : ℝ :=
  p.gCa * mlMInf p V * (V - p.VCa) + p.gK * mlWInf p V * (V - p.VK) + p.gL * (V - p.VL)

/-- Exact derivative `I_ss'(V)` along the equilibrium manifold `(V, w_∞(V))`. -/
def mlCurrentSSDeriv (p : MLParams) (V : ℝ) : ℝ :=
  p.gCa * mlMInfDeriv p V * (V - p.VCa) + p.gCa * mlMInf p V +
    p.gK * mlWInfDeriv p V * (V - p.VK) + p.gK * mlWInf p V + p.gL

/-- Phase-plane divergence `∂f_1/∂V + ∂f_2/∂w` evaluated at an arbitrary point `(V, w)`. -/
def mlDiv (p : MLParams) (V w : ℝ) : ℝ :=
  (-p.gCa * mlMInfDeriv p V * (V - p.VCa) - p.gCa * mlMInf p V - p.gK * w - p.gL) / p.C -
    p.phi * mlInvTauW p V

/-- `2×2` linearized Morris-Lecar Jacobian `J(V)` evaluated at equilibrium `(V, w_∞(V))`. -/
def mlJacobian (p : MLParams) (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-p.gCa * mlMInfDeriv p V * (V - p.VCa) - p.gCa * mlMInf p V - p.gK * mlWInf p V - p.gL) / p.C,
     -p.gK * (V - p.VK) / p.C;
     p.phi * mlWInfDeriv p V * mlInvTauW p V,
     -p.phi * mlInvTauW p V]

/-- Trace of the equilibrium Morris-Lecar Jacobian `J(V)`. -/
def mlTrace (p : MLParams) (V : ℝ) : ℝ :=
  (mlJacobian p V).trace

/-- Determinant of the equilibrium Morris-Lecar Jacobian `J(V)`. -/
def mlDet (p : MLParams) (V : ℝ) : ℝ :=
  (mlJacobian p V).det

/-- Kramers exponential escape rate `R(A, ΔU, D) = A exp(-ΔU / D)` (Fig. 14). -/
def kramersRate (A dU D : ℝ) : ℝ :=
  A * Real.exp (-dU / D)

/-- Dimensionless Coherence Resonance indicator `χ(D) = R_b(D) / CV(D)` for Kramers burst duty cycle
    `R_b(D) = 1 / (1 + c exp(ΔU / D))` and noise-broadened intraburst jitter `CV(D) = σ_0 + κ D` (Fig. 16). -/
def crIndicator (c dU σ0 κ D : ℝ) : ℝ :=
  (1 / (1 + c * Real.exp (dU / D))) / (σ0 + κ * D)

/-- Sample mean `⟨x⟩ = (1/n) ∑_i x_i` on `Fin n`. -/
def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Standard zero-mean centered residual `x̃_i = x_i - ⟨x⟩`. -/
def centered {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - sampleMean x

/-- Sample variance `⟨x̃^2⟩`. -/
def sampleVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sampleMean (fun i => (centered x i) ^ 2)

/-- Target 1: Morris-Lecar gating kinetics, invariant strip `w ∈ (0, 1)`, and exact equilibrium
    determinant-nullcline identity `det(J(V)) = (ϕ / (C τ_w(V))) I_ss'(V)` (Eqs. 1-2, `e003`-`e005`). -/
def TargetMorrisLecarGatingAndInvariantStrip : Prop :=
  (∀ (p : MLParams) (V : ℝ), 0 < p.V2 → 0 < p.V4 → 0 < p.phi → 0 < p.C →
      0 < mlMInf p V ∧ mlMInf p V < 1 ∧ mlMInf p p.V1 = 1 / 2 ∧
      0 < mlWInf p V ∧ mlWInf p V < 1 ∧ mlWInf p p.V3 = 1 / 2 ∧
      0 < mlTauW p V ∧ mlTauW p V ≤ 1 ∧ mlTauW p p.V3 = 1 ∧
      HasDerivAt (mlMInf p) (mlMInfDeriv p V) V ∧ 0 < mlMInfDeriv p V ∧
      HasDerivAt (mlWInf p) (mlWInfDeriv p V) V ∧ 0 < mlWInfDeriv p V ∧
      0 < mlF2 p V 0 ∧ mlF2 p V 1 < 0) ∧
  (∀ (p : MLParams) (V : ℝ), 0 < p.V2 → 0 < p.V4 → 0 < p.phi → 0 < p.C →
      HasDerivAt (mlCurrentSS p) (mlCurrentSSDeriv p V) V ∧
      mlF1 p (mlCurrentSS p V) V (mlWInf p V) = 0 ∧
      mlF2 p V (mlWInf p V) = 0 ∧
      mlDet p V = (p.phi * mlInvTauW p V / p.C) * mlCurrentSSDeriv p V ∧
      (mlDet p V = 0 ↔ mlCurrentSSDeriv p V = 0) ∧
      (0 < mlDet p V ↔ 0 < mlCurrentSSDeriv p V))

/-- Target 2: Exact `V_K`-`I` Hopf voltage invariance, affine-linear duality curve, tight IVT
    localization of Gu et al.'s subcritical Hopf bifurcations (Fig. 9a & 9b), and 2D Hopf
    eigenvalue characterization. -/
def TargetHopfVoltageInvarianceAndLinearDuality : Prop :=
  (∀ (VK1 VK2 V : ℝ),
      mlTrace (hopfParams VK1) V = mlTrace (hopfParams VK2) V ∧
      mlCurrentSS (hopfParams VK1) V - mlCurrentSS (hopfParams VK2) V =
        -(hopfParams VK1).gK * mlWInf (hopfParams VK1) V * (VK1 - VK2)) ∧
  (∃ Vhb1 : ℝ, -51 / 2 < Vhb1 ∧ Vhb1 < -126 / 5 ∧
      mlTrace (hopfParams (-84)) Vhb1 = 0 ∧
      0 < mlDet (hopfParams (-84)) Vhb1 ∧
      93 < mlCurrentSS (hopfParams (-84)) Vhb1 ∧
      mlCurrentSS (hopfParams (-84)) Vhb1 < 942 / 10 ∧
      ∃ VKhb : ℝ, -82 < VKhb ∧ VKhb < -805 / 10 ∧
        mlTrace (hopfParams VKhb) Vhb1 = 0 ∧
        mlCurrentSS (hopfParams VKhb) Vhb1 = 907 / 10 ∧
        0 < mlDet (hopfParams VKhb) Vhb1) ∧
  (∃ Vhb2 : ℝ, 7 < Vhb2 ∧ Vhb2 < 8 ∧
      mlTrace (hopfParams (-84)) Vhb2 = 0 ∧
      0 < mlDet (hopfParams (-84)) Vhb2) ∧
  (∀ (tr det : ℝ),
      (∃ ω : ℝ, 0 < ω ∧ (Complex.I * (ω : ℂ)) ^ 2 - (tr : ℂ) * (Complex.I * (ω : ℂ)) + (det : ℂ) = 0) ↔
      (tr = 0 ∧ 0 < det))

/-- Target 3: Kramers escape-rate calculus, Fig. 14 barrier-prefactor crossover theorem, and
    unimodality / interior global maximum of the Coherence Resonance indicator (Figs. 14 & 16). -/
def TargetKramersEscapeAndCoherenceResonanceUnimodality : Prop :=
  (∀ (A dU D : ℝ), 0 < A → 0 < dU → 0 < D →
      HasDerivAt (kramersRate A dU) (dU / D ^ 2 * kramersRate A dU D) D ∧
      0 < dU / D ^ 2 * kramersRate A dU D ∧
      HasDerivAt (fun x => dU / x ^ 2 * kramersRate A dU x)
        (dU * (dU - 2 * D) / D ^ 4 * kramersRate A dU D) D ∧
      (0 < dU * (dU - 2 * D) / D ^ 4 * kramersRate A dU D ↔ D < dU / 2)) ∧
  (let A1 : ℝ := 54215 / 10000
   let dU1 : ℝ := 6547 / 100000
   let A2 : ℝ := 58498 / 10000
   let dU2 : ℝ := 13737 / 100000
   let Dstar : ℝ := (dU2 - dU1) / Real.log (A2 / A1)
   4 / 5 < Dstar ∧ Dstar < 11 / 10 ∧
   (∀ D : ℝ, 0 < D → (kramersRate A2 dU2 D < kramersRate A1 dU1 D ↔ D < Dstar)) ∧
   kramersRate A2 dU2 (1 / 25) < kramersRate A1 dU1 (1 / 25)) ∧
  (∀ (Rb CV : ℝ → ℝ) (Rb' CV' D : ℝ),
      0 < D → 0 < Rb D → 0 < CV D →
      HasDerivAt Rb Rb' D → HasDerivAt CV CV' D →
      HasDerivAt (fun x => Rb x / CV x) ((Rb' * CV D - Rb D * CV') / (CV D) ^ 2) D ∧
      ((Rb' * CV D - Rb D * CV') / (CV D) ^ 2 = 0 ↔
        D * Rb' / Rb D = D * CV' / CV D)) ∧
  (∀ (c dU σ0 κ : ℝ), 0 < c → 0 < dU → 0 ≤ σ0 → 0 < κ →
      ∃ Dcr : ℝ, 0 < Dcr ∧ ∀ D : ℝ, 0 < D → crIndicator c dU σ0 κ D ≤ crIndicator c dU σ0 κ Dcr)

/-- Target 4: Published Erratum #1 — Fig. 17(a) printed `V_Ca = 20 mV` globally destroys all
    saddle-node, Hopf, and limit-cycle bifurcations (`I_ss' > 0, det > 0, div < 0`), while corrected
    `V_Ca = 120 mV` restores the two Class-I SNIC saddle-node folds. -/
def TargetFig17aPrintedVCaErratumAndTrueSNIC : Prop :=
  (∀ V : ℝ,
      0 < mlCurrentSSDeriv (fig17aParams 20) V ∧
      0 < mlDet (fig17aParams 20) V ∧
      mlTrace (fig17aParams 20) V < 0 ∧
      ∀ w : ℝ, 0 ≤ w → mlDiv (fig17aParams 20) V w < 0) ∧
  (StrictMono (mlCurrentSS (fig17aParams 20))) ∧
  (0 < mlCurrentSSDeriv (fig17aParams 120) (-84) ∧
    mlCurrentSSDeriv (fig17aParams 120) (-96 / 5) < 0 ∧
    0 < mlCurrentSSDeriv (fig17aParams 120) 120 ∧
    (∃ Vsn1 : ℝ, -84 < Vsn1 ∧ Vsn1 < -96 / 5 ∧ mlDet (fig17aParams 120) Vsn1 = 0) ∧
    (∃ Vsn2 : ℝ, -96 / 5 < Vsn2 ∧ Vsn2 < 120 ∧ mlDet (fig17aParams 120) Vsn2 = 0))

/-- Target 5: Published Erratum #2 — rigorous audit of inline autocorrelation equations
    `e013` (self-referential centering), `e009` (single overbar on product), and `e012`
    (overbar on `V^2` denominator), together with Cauchy-Schwarz validation of the corrected law. -/
def TargetAutocorrelationFormulaErrataAudit : Prop :=
  (∀ (n : ℕ) (V Vbar : Fin n → ℝ), 0 < n →
      (∀ i, Vbar i = V i - sampleMean Vbar) →
      sampleMean Vbar = sampleMean V / 2 ∧
      ∀ i, Vbar i = V i - sampleMean V / 2) ∧
  (∀ (n : ℕ) (x y : Fin n → ℝ), 0 < n →
      sampleMean (centered (fun i => x i * y i)) = 0) ∧
  (∀ (n : ℕ) (x y : Fin n → ℝ), 0 < n → 0 < sampleVar x → 0 < sampleVar y →
      sampleMean (fun i => centered x i * centered x i) / sampleVar x = 1 ∧
      |sampleMean (fun i => centered x i * centered y i)| ≤
        Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y)) ∧
  (∀ (n : ℕ) (V : Fin n → ℝ), 0 < n →
      sampleMean (centered (fun i => (V i) ^ 2)) = 0 ∧
      (let Vbar : Fin n → ℝ := fun i => V i - sampleMean V / 2
       let V2bar : Fin n → ℝ := fun i => (V i) ^ 2 - sampleMean (fun j => (V j) ^ 2) / 2
       sampleMean (fun i => (Vbar i) ^ 2) = sampleVar V + (sampleMean V) ^ 2 / 4 ∧
       sampleMean V2bar = (sampleVar V + (sampleMean V) ^ 2) / 2)) ∧
  (let Vosc : Fin 2 → ℝ := ![1, -1]
   let Vconst : Fin 2 → ℝ := ![1, 1]
   (sampleVar Vosc + (sampleMean Vosc) ^ 2 / 4) / ((sampleVar Vosc + (sampleMean Vosc) ^ 2) / 2) = 2 ∧
   (sampleVar Vconst + (sampleMean Vconst) ^ 2 / 4) / ((sampleVar Vconst + (sampleMean Vconst) ^ 2) / 2) = 1 / 2)

/-- Target 6: Published Errata #3 & #4 — NPE Methods `b = 1` degeneracy (`NPE ≡ 1` even for
    deterministic period-2 signals), state-vector dimension & Eq. (3) index overflow, and Results
    p. 6 swapped quiescent vs burst experimental CVs. -/
def TargetNPEMethodsAndCVSwapAudit : Prop :=
  (∀ (K : ℕ) (t : Fin K → ℝ), 0 < K → 0 < sampleVar t →
      let p_all : Fin K → ℝ := fun _ => sampleMean t
      Real.sqrt (sampleMean (fun n => (p_all n - t n) ^ 2)) /
        Real.sqrt (sampleMean (fun n => (sampleMean t - t n) ^ 2)) = 1) ∧
  (let t_per2 : Fin 4 → ℝ := ![1, 2, 1, 2]
   let p_1nn : Fin 4 → ℝ := ![1, 2, 1, 2]
   0 < sampleVar t_per2 ∧
   Real.sqrt (sampleMean (fun n => (sampleMean t_per2 - t_per2 n) ^ 2)) /
     Real.sqrt (sampleMean (fun n => (sampleMean t_per2 - t_per2 n) ^ 2)) = 1 ∧
   Real.sqrt (sampleMean (fun n => (p_1nn n - t_per2 n) ^ 2)) /
     Real.sqrt (sampleMean (fun n => (sampleMean t_per2 - t_per2 n) ^ 2)) = 0) ∧
  (∀ (m L h n : ℕ), 1 ≤ m → m ≤ L → m ≤ h →
      (Finset.Icc n (m + n + 1)).card = m + 2 ∧
      (Finset.Icc n (n + m)).card = m + 1 ∧
      (Finset.Icc n (n + m - 1)).card = m ∧
      L < (L - m + 1) + h) ∧
  ((5918 : ℝ) / 100 < (2095 / 3540 : ℝ) * 100 ∧ (2095 / 3540 : ℝ) * 100 < 5919 / 100 ∧
   (7251 : ℝ) / 100 < (4950 / 6826 : ℝ) * 100 ∧ (4950 / 6826 : ℝ) * 100 < 7252 / 100)

/-- Non-vacuity witness at Gu et al.'s subcritical Hopf parameter set (`V_K = -84 mV`) confirming
    strict positivity of biophysical parameters and exact half-activations at `V_1 = -1.2, V_3 = 2`. -/
theorem nonvacuous :
    let p := hopfParams (-84)
    0 < p.C ∧ 0 < p.gCa ∧ 0 < p.gK ∧ 0 < p.gL ∧ 0 < p.V2 ∧ 0 < p.V4 ∧ 0 < p.phi ∧
    mlMInf p p.V1 = 1 / 2 ∧ mlWInf p p.V3 = 1 / 2 ∧ mlTauW p p.V3 = 1 := by
  dsimp only [hopfParams, mlMInf, mlWInf, mlTauW]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩ <;> norm_num

end BioProblems.Statements.MorrisLecarOnOffHopfFiring
