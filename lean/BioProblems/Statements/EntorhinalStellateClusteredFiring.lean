import Mathlib

/-!
# Entorhinal Cortex Layer II Stellate Cells: Conductance-Based Clustered Firing Model, Fast-Slow A-Type Separation, Equilibrium Reduction, and Appendix A Kinetic Audits

Source: Luke Tait, Kyle Wedgwood, Krasimira Tsaneva-Atanasova, Jon T. Brown, Marc Goodfellow (2018),
*Control of clustered action potential firing in a mathematical model of entorhinal cortex stellate cells*,
*Journal of Theoretical Biology*, DOI `10.1016/j.jtbi.2018.04.013`, PMID `29654854`.

We formalize the Hodgkin–Huxley conductance-based model of layer II medial entorhinal cortex
stellate cells (mEC-SCs) from Tait et al. (2018) (Eqs. 1–3, Table 1, and Appendix A Eqs. A.1–A.19),
proving four theorem groups including rigorous audits of multiple published kinetic errata in
Appendix A and Section 2.1:

1. **Universal Hodgkin–Huxley Quotient Rate Sign & Limit Law + Audit of 4 Published Negative Rates
   & Instability of Slow Gate `h_Kas` (Eqs. A.9, A.10, A.13, A.17)**
   (`TargetHodgkinHuxleyRateSignLawAndAudit`):
   For any HH quotient rate `R(c, k, V₀, V) = c (V - V₀) / (1 - exp(k (V - V₀)))`:
   - `c · k < 0 ⟹ ∀ V ≠ V₀, R > 0` (physically valid positive transition rate);
   - `c · k > 0 ⟹ ∀ V ≠ V₀, R < 0` (strictly negative unphysical transition rate everywhere);
   - Exact removable-singularity limit `lim_{V → V₀} R(c, k, V₀, V) = -c / k` (`k ≠ 0`).
   Four published rates in Appendix A violate `c · k < 0` and are **strictly negative for all `V ≠ V₀`**:
   - **Eq. (A.9)** `α_{m_NaT}^{pub}` (`c = 0.38, k = 1/9`),
   - **Eq. (A.10)** `β_{h_NaT}^{pub}` (`c = 0.05, k = 1/9`),
   - **Eq. (A.13)** `α_{n_Kdr}^{pub}` (`c = 0.02, k = 1/10`),
   - **Eq. (A.17)** `β_{h_Kas}^{pub}` (`c = -6.7×10⁻⁵, k = -0.122`).
   In each case, flipping the single omitted/erroneous sign restores global positivity (`> 0`).
   Most severely, for the slow A-type inactivation gate `h_Kas` (Eq. A.17, one of the two slow
   bursting variables in Sec. 3.2), the printed rates satisfy
   `α_{h_Kas}(V) + β_{h_Kas}^{pub}(V) = -6.7×10⁻⁵ (V + 58)` identically for all `V ≠ -58`:
   - For all `V > -58 mV`, the voltage-clamped gate ODE has **positive exponential growth rate**
     `+6.7×10⁻⁵ (V + 58) > 0`;
   - At `h = 1`, `dh/dt = -β_{h_Kas}^{pub}(V) > 0` for all `V ≠ -58`, breaking `[0, 1]`-invariance;
   - The formal equilibrium `h_{Kas,∞}^{pub}(V) = (1 - exp(0.122(V + 58)))⁻¹` lies outside `[0, 1]`
     for **every** `V ≠ -58` (`< 0` for `V > -58`, `> 1` for `V < -58`).
2. **Paired A-Type Boltzmann Collapse, Exact `10000/67 ≈ 149.25×` Slow Timescale Separation &
   1D Slow-Manifold Linear Validity Domain (Eqs. A.14–A.17 & Sec. 3.2)**
   (`TargetATypeBoltzmannAndSlowManifoldSeparation`):
   - For symmetric paired HH rates `α, β` (with corrected Eq. A.17), the steady-state curve
     collapses identically to a prefactor-independent Boltzmann sigmoid:
     `m_{Kaf,∞}(V) = m_{Kas,∞}(V) = (1 + exp(-0.067(V + 18.3)))⁻¹` and
     `h_{Kaf,∞}(V) = h_{Kas,∞}^{corr}(V) = (1 + exp(0.122(V + 58)))⁻¹`;
   - Exact fast-slow relaxation time-constant ratios:
     `τ_{m_Kas}(V) = 10 τ_{m_Kaf}(V)` and `τ_{h_Kas}^{corr}(V) = (10000 / 67) τ_{h_Kaf}(V)`
     (`> 149×`), with peak slow inactivation time constant
     `lim_{V → -58} τ_{h_Kas}^{corr}(V) = 61000 / 67 ms > 910 ms`;
   - For Sec. 3.2's 1D slow-manifold linear reduction `h_Kas = -0.7657 m_slow + 0.6477`,
     physical nonnegativity on `[0, 1]` holds iff `m_slow ≤ 6477 / 7657 < 85/100`.
3. **Published Audits of `I_h` Eq. (A.18) Depolarization-Activation Paradox, `NaP` Eqs. (A.11)–(A.12)
   Subscript Swap & AHP Sec. 2.1 vs Eq. (A.19) Time-Constant Discrepancy**
   (`TargetIhNaPAndAHPAudit`):
   - **Eq. (A.18) (`I_h`)**: because `β_{n_h}^{pub}` has `+V/10.94` (steeper than `+V/20.33` in `α_{n_h}`),
     `n_{h,∞}^{pub}(V) → 1` as `V → +∞` with `n_{h,∞}^{pub}(-70) < 1/10 < 1/2 < n_{h,∞}^{pub}(40)`,
     contradicting hyperpolarization activation; correcting the sign to `-(V + 51.5)/10.94` makes
     `n_{h,∞}^{corr}` strictly decreasing on `ℝ` with limits `1` (`V → -∞`) and `0` (`V → +∞`).
   - **Eqs. (A.11)–(A.12) (`NaP`)**: the printed `m_NaP` pairing yields `m_{NaP,∞}^{pub}(-60) > 9999/10000`
     (fully open at rest) and `m_{NaP,∞}^{pub}(42.1) < 2/100` (closed upon depolarization), whereas
     pairing the two slow Eq. (A.11) rates gives strictly positive rates with `α` strictly increasing
     and `β` strictly decreasing.
   - **Sec. 2.1 vs Eq. (A.19) (`AHP`)**: Sec. 2.1 prints `τ = 60 ms` while Eq. (A.19) prints
     `τ = 25 ms`, giving exact ratio `α_{Sec2.1}(s) / α_{A19}(s) = exp(7 s / 300) > 1` for all `s > 0`
     (`> 10` at `s = 100 ms`). Nevertheless, for ANY `τ > 0` with `1 / τ < β = 8/5` (holding for both
     `τ = 60` and `τ = 25`), every non-autonomous post-spike solution of `n' = (3/2) e^{-s/τ}(1 - n) - (8/5) n`
     with `n(0) ∈ [0, 1]` remains in `[0, 1]` and satisfies the exact exponential decay envelope
     `0 ≤ n(s) ≤ n(0) e^{-β s} + (α₀ / (β - 1/τ))(e^{-s/τ} - e^{-β s}) → 0` as `s → +∞`.
4. **Membrane Potential Trapping Interval, `g_AHP`-Independence of Equilibria & Theta Focus Resonance**
   (`TargetMembraneInvarianceEquilibriumAndFocusResonance`):
   - Every valid voltage-clamped gate (`α > 0, β > 0`) admits the exact analytic solution
     `x(t) = x_∞ + (x₀ - x_∞) e^{-(α+β)t}` preserving `(0, 1)` for `t > 0` and converging to `x_∞ ∈ (0, 1)`;
   - For the full 8-current Table 1 mEC-SC deterministic ODE (Eqs. 2–3), for ANY `g_h ≥ 0, g_AHP ≥ 0`
     and ANY gate states `ψ_X ∈ [0, 1]`, the physiological voltage interval `[-88.5, 55] mV` is
     strictly inward-pointing (`F_V < 0` for `V > 55`, `F_V > 0` for `V < -88.5`);
   - In the no-spike equilibrium limit `n_AHP* = 0`, `ψ_AHP* = (n_AHP*)³ = 0`, so the equilibrium
     membrane balance is **identically independent of `g_AHP`** (explaining Fig. 2's vertical
     saddle-node locus `g_h^{SN} = 2.7484`);
   - Exact 2D stable-focus criterion (`T < 0 ∧ T² < 4 Δ`) and theta-band (`4–12 Hz`) resonant
     frequency equivalence `(16 π)² < 4 Δ - T² < (48 π)²`, verified for Sec. 3.3's `f_res = 6.32 Hz`.
-/

noncomputable section

namespace BioProblems.Statements.EntorhinalStellateClusteredFiring

/-- Universal Hodgkin–Huxley quotient rate `c (V - V₀) / (1 - exp(k (V - V₀)))`. -/
def hhRate (c k V0 V : ℝ) : ℝ :=
  c * (V - V0) / (1 - Real.exp (k * (V - V0)))

/-- Gate steady-state open probability `x_∞ = α / (α + β)` and relaxation time constant `τ = 1 / (α + β)`. -/
def gateInf (a b : ℝ) : ℝ :=
  a / (a + b)

def gateTau (a b : ℝ) : ℝ :=
  1 / (a + b)

/-- Published vs sign-corrected rates from Appendix A Eqs. (A.9), (A.10), (A.13), (A.17). -/
def alpha_mNaT_pub (V : ℝ) : ℝ := hhRate (38 / 100) (1 / 9) (-33) V
def alpha_mNaT_corr (V : ℝ) : ℝ := hhRate (38 / 100) (-(1 / 9)) (-33) V

def beta_hNaT_pub (V : ℝ) : ℝ := hhRate (5 / 100) (1 / 9) (-21) V
def beta_hNaT_corr (V : ℝ) : ℝ := hhRate (5 / 100) (-(1 / 9)) (-21) V

def alpha_nKdr_pub (V : ℝ) : ℝ := hhRate (2 / 100) (1 / 10) (-38) V
def alpha_nKdr_corr (V : ℝ) : ℝ := hhRate (2 / 100) (-(1 / 10)) (-38) V

/-- A-type potassium rates Eqs. (A.14)–(A.17) (including printed vs corrected `β_{h_Kas}`). -/
def alpha_mKaf (V : ℝ) : ℝ := hhRate (1 / 100) (-(67 / 1000)) (-(183 / 10)) V
def beta_mKaf (V : ℝ) : ℝ := hhRate (-(1 / 100)) (67 / 1000) (-(183 / 10)) V

def alpha_hKaf (V : ℝ) : ℝ := hhRate (-(1 / 100)) (122 / 1000) (-58) V
def beta_hKaf (V : ℝ) : ℝ := hhRate (1 / 100) (-(122 / 1000)) (-58) V

def alpha_mKas (V : ℝ) : ℝ := hhRate (1 / 1000) (-(67 / 1000)) (-(183 / 10)) V
def beta_mKas (V : ℝ) : ℝ := hhRate (-(1 / 1000)) (67 / 1000) (-(183 / 10)) V

def alpha_hKas (V : ℝ) : ℝ := hhRate (-(67 / 1000000)) (122 / 1000) (-58) V
def beta_hKas_pub (V : ℝ) : ℝ := hhRate (-(67 / 1000000)) (-(122 / 1000)) (-58) V
def beta_hKas_corr (V : ℝ) : ℝ := hhRate (67 / 1000000) (-(122 / 1000)) (-58) V

/-- Persistent sodium rates Eqs. (A.11)–(A.12). -/
def alpha_mNaP (V : ℝ) : ℝ :=
  hhRate (16 / 100000 * (38 / 100)) (-(38023 / 100000)) (-(64409 / 1000)) V

def beta_A11_slow (V : ℝ) : ℝ :=
  hhRate (12 / 100000 * (-(216 / 1000))) (21598 / 100000) (-(17014 / 1000)) V

def beta_mNaP_pub (V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((421 / 10 - V) / 3))

/-- Hyperpolarization-activated `I_h` rates Eq. (A.18) (published vs sign-corrected `β_{n_h}`). -/
def alpha_nh (V : ℝ) : ℝ :=
  (183 / 10000) / (1 + Real.exp ((V + 1142 / 10) / (2033 / 100)))

def beta_nh_pub (V : ℝ) : ℝ :=
  (33 / 1000) / (1 + Real.exp ((V + 515 / 10) / (1094 / 100)))

def beta_nh_corr (V : ℝ) : ℝ :=
  (33 / 1000) / (1 + Real.exp (-(V + 515 / 10) / (1094 / 100)))

/-- Post-spike AHP opening/closing rates (Sec. 2.1 `τ = 60 ms` vs Eq. A.19 `τ = 25 ms`). -/
def alpha_nAHP (tau s : ℝ) : ℝ :=
  (3 / 2) * Real.exp (-s / tau)

def beta_nAHP : ℝ :=
  8 / 5

/-- Sec. 3.2 1D slow-manifold linear reduction `h_Kas = -0.7657 m_slow + 0.6477`. -/
def slowManifoldHKas (mSlow : ℝ) : ℝ :=
  -(7657 / 10000) * mSlow + 6477 / 10000

/-- Deterministic 8-current membrane potential right-hand side `C dV/dt` (Eqs. 2–3, Table 1, `σ = 0`). -/
def stellateMembraneRHS
    (g_h g_AHP V psiNaT psiNaP psiKdr psiKaf psiKas psih psiAHP : ℝ) : ℝ :=
  (3 / 10)
    - 24 * psiNaT * (V - 55)
    - (75 / 1000) * psiNaP * (V - 55)
    - 11 * psiKdr * (V - (-85))
    - (1 / 10) * psiKaf * (V - (-85))
    - (1 / 2) * psiKas * (V - (-85))
    - g_h * psih * (V - (-30))
    - g_AHP * psiAHP * (V - (-85))
    - (15 / 100) * (V - (-(885 / 10)))

/-- Focus resonant frequency `f_res = √(4 Δ - T²) / (4 π)` (Sec. 3.3). -/
def focusResonantFreq (T Delta : ℝ) : ℝ :=
  Real.sqrt (4 * Delta - T ^ 2) / (4 * Real.pi)

/-- Target 1: Universal HH quotient rate sign & L'Hôpital limit law + audit of all 4 published
    strictly negative rates in Appendix A and instability of printed Eq. (A.17) `h_Kas`. -/
def TargetHodgkinHuxleyRateSignLawAndAudit : Prop :=
  -- (a) Universal sign & removable-singularity limit law for `hhRate`
  (∀ c k V0 : ℝ,
    (c * k < 0 → ∀ V : ℝ, V ≠ V0 → 0 < hhRate c k V0 V) ∧
    (0 < c * k → ∀ V : ℝ, V ≠ V0 → hhRate c k V0 V < 0) ∧
    (k ≠ 0 → Filter.Tendsto (hhRate c k V0) (nhdsWithin V0 {V0}ᶜ) (nhds (-c / k)))) ∧
  -- (b) Four published strictly negative rates vs sign-corrected positive rates
  (∀ V : ℝ, V ≠ -33 → alpha_mNaT_pub V < 0 ∧ 0 < alpha_mNaT_corr V) ∧
  (∀ V : ℝ, V ≠ -21 → beta_hNaT_pub V < 0 ∧ 0 < beta_hNaT_corr V) ∧
  (∀ V : ℝ, V ≠ -38 → alpha_nKdr_pub V < 0 ∧ 0 < alpha_nKdr_corr V) ∧
  (∀ V : ℝ, V ≠ -58 → beta_hKas_pub V < 0 ∧ 0 < beta_hKas_corr V) ∧
  -- (c) Catastrophic instability & `[0, 1]`-escape of published Eq. (A.17) slow gate `h_Kas`
  (∀ V : ℝ, V ≠ -58 →
    alpha_hKas V + beta_hKas_pub V = -(67 / 1000000) * (V + 58) ∧
    0 < alpha_hKas V * (1 - 1) - beta_hKas_pub V * 1 ∧
    gateInf (alpha_hKas V) (beta_hKas_pub V) = 1 / (1 - Real.exp ((122 / 1000) * (V + 58))) ∧
    (V > -58 → alpha_hKas V + beta_hKas_pub V < 0 ∧
      gateInf (alpha_hKas V) (beta_hKas_pub V) < 0) ∧
    (V < -58 → 1 < gateInf (alpha_hKas V) (beta_hKas_pub V)))

/-- Target 2: Paired A-type Boltzmann collapse, exact `10000/67 ≈ 149.25×` slow separation,
    exact peak slow time constant `61000/67 ms > 910 ms`, and Sec. 3.2 linear validity domain. -/
def TargetATypeBoltzmannAndSlowManifoldSeparation : Prop :=
  -- (a) General paired HH Boltzmann collapse & closed-form time constant
  (∀ c k V0 : ℝ, 0 < c → 0 < k →
    (∀ V : ℝ, V ≠ V0 →
      let a := hhRate c (-k) V0 V
      let b := hhRate (-c) k V0 V
      0 < a ∧ 0 < b ∧
      b / a = Real.exp (-k * (V - V0)) ∧
      gateInf a b = 1 / (1 + Real.exp (-k * (V - V0))) ∧
      0 < gateInf a b ∧ gateInf a b < 1 ∧
      gateTau a b = (Real.exp (k * (V - V0)) - 1) / (c * (V - V0) * (Real.exp (k * (V - V0)) + 1))) ∧
    Filter.Tendsto (fun V => gateTau (hhRate c (-k) V0 V) (hhRate (-c) k V0 V))
      (nhdsWithin V0 {V0}ᶜ) (nhds (k / (2 * c)))) ∧
  -- (b) Identical steady-state curves & exact `10×` / `(10000/67)×` timescale ratios for Kaf vs Kas
  (∀ V : ℝ, V ≠ -(183 / 10) →
    gateInf (alpha_mKaf V) (beta_mKaf V) = gateInf (alpha_mKas V) (beta_mKas V) ∧
    gateInf (alpha_mKaf V) (beta_mKaf V) = 1 / (1 + Real.exp (-(67 / 1000) * (V + 183 / 10))) ∧
    gateTau (alpha_mKas V) (beta_mKas V) = 10 * gateTau (alpha_mKaf V) (beta_mKaf V)) ∧
  (∀ V : ℝ, V ≠ -58 →
    gateInf (alpha_hKaf V) (beta_hKaf V) = gateInf (alpha_hKas V) (beta_hKas_corr V) ∧
    gateInf (alpha_hKaf V) (beta_hKaf V) = 1 / (1 + Real.exp ((122 / 1000) * (V + 58))) ∧
    gateTau (alpha_hKas V) (beta_hKas_corr V) =
      (10000 / 67) * gateTau (alpha_hKaf V) (beta_hKaf V)) ∧
  Filter.Tendsto (fun V => gateTau (alpha_hKas V) (beta_hKas_corr V))
    (nhdsWithin (-58) {(-58 : ℝ)}ᶜ) (nhds (61000 / 67)) ∧
  (910 : ℝ) < 61000 / 67 ∧
  -- (c) Sec. 3.2 1D slow-manifold linear reduction domain
  (∀ m : ℝ, 0 ≤ m → m ≤ 1 →
    (0 ≤ slowManifoldHKas m ∧ slowManifoldHKas m ≤ 1 ↔ m ≤ 6477 / 7657)) ∧
  (6477 / 7657 : ℝ) < 85 / 100

/-- Target 3: Published audits of `I_h` Eq. (A.18), `NaP` Eqs. (A.11)–(A.12), and AHP Sec. 2.1 vs
    Eq. (A.19) with non-autonomous exponential decay bound. -/
def TargetIhNaPAndAHPAudit : Prop :=
  -- (a) Eq. (A.18) `I_h` depolarization-activation paradox vs sign-corrected hyperpolarization gate
  Filter.Tendsto (fun V => gateInf (alpha_nh V) (beta_nh_pub V)) Filter.atTop (nhds 1) ∧
  gateInf (alpha_nh (-70)) (beta_nh_pub (-70)) < 1 / 10 ∧
  (1 / 2 : ℝ) < gateInf (alpha_nh 40) (beta_nh_pub 40) ∧
  StrictAnti (fun V => gateInf (alpha_nh V) (beta_nh_corr V)) ∧
  Filter.Tendsto (fun V => gateInf (alpha_nh V) (beta_nh_corr V)) Filter.atBot (nhds 1) ∧
  Filter.Tendsto (fun V => gateInf (alpha_nh V) (beta_nh_corr V)) Filter.atTop (nhds 0) ∧
  -- (b) Eqs. (A.11)–(A.12) `NaP` inverted `m_NaP` pairing vs positive Eq. (A.11) slow pair
  (9999 / 10000 : ℝ) < gateInf (alpha_mNaP (-60)) (beta_mNaP_pub (-60)) ∧
  gateInf (alpha_mNaP (421 / 10)) (beta_mNaP_pub (421 / 10)) < 2 / 100 ∧
  (∀ V : ℝ, V ≠ -(64409 / 1000) → 0 < alpha_mNaP V) ∧
  (∀ V : ℝ, V ≠ -(17014 / 1000) → 0 < beta_A11_slow V) ∧
  -- (c) Sec. 2.1 (`τ = 60 ms`) vs Eq. (A.19) (`τ = 25 ms`) AHP discrepancy & non-autonomous decay
  (∀ s : ℝ, 0 < s →
    alpha_nAHP 25 s < alpha_nAHP 60 s ∧
    alpha_nAHP 60 s / alpha_nAHP 25 s = Real.exp (7 * s / 300)) ∧
  (10 : ℝ) < alpha_nAHP 60 100 / alpha_nAHP 25 100 ∧
  (∀ (tau : ℝ) (n : ℝ → ℝ),
    0 < tau → 1 / tau < beta_nAHP →
    0 ≤ n 0 → n 0 ≤ 1 →
    (∀ s : ℝ, 0 ≤ s →
      HasDerivAt n (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s) s) →
    (∀ s : ℝ, 0 ≤ s →
      0 ≤ n s ∧ n s ≤ 1 ∧
      n s ≤ n 0 * Real.exp (-beta_nAHP * s) +
        ((3 / 2) / (beta_nAHP - 1 / tau)) * (Real.exp (-s / tau) - Real.exp (-beta_nAHP * s))) ∧
    Filter.Tendsto n Filter.atTop (nhds 0))

/-- Target 4: Voltage-clamped gate dynamics, physiological membrane trapping interval `[-88.5, 55]`,
    `g_AHP`-independence of equilibria, and theta-band focus resonance characterization. -/
def TargetMembraneInvarianceEquilibriumAndFocusResonance : Prop :=
  -- (a) Exact voltage-clamped gate ODE solution, strict `(0, 1)`-invariance, and convergence
  (∀ a b x0 : ℝ, 0 < a → 0 < b → 0 ≤ x0 → x0 ≤ 1 →
    let xinf := gateInf a b
    let x : ℝ → ℝ := fun t => xinf + (x0 - xinf) * Real.exp (-(a + b) * t)
    x 0 = x0 ∧
    (∀ t : ℝ, HasDerivAt x (a * (1 - x t) - b * x t) t) ∧
    (∀ t : ℝ, 0 < t → 0 < x t ∧ x t < 1) ∧
    Filter.Tendsto x Filter.atTop (nhds xinf)) ∧
  -- (b) Full 8-current Table 1 mEC-SC physiological trapping interval `[-88.5, 55] mV`
  (∀ g_h g_AHP V psiNaT psiNaP psiKdr psiKaf psiKas psih psiAHP : ℝ,
    0 ≤ g_h → 0 ≤ g_AHP →
    0 ≤ psiNaT → psiNaT ≤ 1 → 0 ≤ psiNaP → psiNaP ≤ 1 →
    0 ≤ psiKdr → psiKdr ≤ 1 → 0 ≤ psiKaf → psiKaf ≤ 1 →
    0 ≤ psiKas → psiKas ≤ 1 → 0 ≤ psih → psih ≤ 1 →
    0 ≤ psiAHP → psiAHP ≤ 1 →
    (55 < V → stellateMembraneRHS g_h g_AHP V psiNaT psiNaP psiKdr psiKaf psiKas psih psiAHP < 0) ∧
    (V < -(885 / 10) →
      0 < stellateMembraneRHS g_h g_AHP V psiNaT psiNaP psiKdr psiKaf psiKas psih psiAHP)) ∧
  -- (c) Exact `g_AHP`-independence of deterministic no-spike equilibria (`n_AHP* = 0 ⟹ ψ_AHP* = 0`)
  (∀ g_h g_AHP1 g_AHP2 V psiNaT psiNaP psiKdr psiKaf psiKas psih : ℝ,
    stellateMembraneRHS g_h g_AHP1 V psiNaT psiNaP psiKdr psiKaf psiKas psih ((0 : ℝ) ^ 3) =
    stellateMembraneRHS g_h g_AHP2 V psiNaT psiNaP psiKdr psiKaf psiKas psih ((0 : ℝ) ^ 3)) ∧
  -- (d) Subthreshold stable-focus theta-band (`4–12 Hz`) resonance equivalence & Sec. 3.3 witness
  (∀ T Delta : ℝ, T < 0 → T ^ 2 < 4 * Delta →
    (4 < focusResonantFreq T Delta ∧ focusResonantFreq T Delta < 12 ↔
      (16 * Real.pi) ^ 2 < 4 * Delta - T ^ 2 ∧ 4 * Delta - T ^ 2 < (48 * Real.pi) ^ 2)) ∧
  (∃ T Delta : ℝ, T < 0 ∧ T ^ 2 < 4 * Delta ∧
    focusResonantFreq T Delta = 632 / 100 ∧
    4 < focusResonantFreq T Delta ∧ focusResonantFreq T Delta < 12)

/-- Non-vacuity witness: Tait et al. (2018) Section 3.2 bursting baseline (`g_h = 2.8, g_AHP = 0.425`),
    both AHP time constants (`τ = 60 ms` Sec. 2.1, `τ = 25 ms` Eq. A.19), and resting voltage `V = -60 mV`. -/
theorem nonvacuous :
    ∃ g_h g_AHP V tau_sec21 tau_eqA19 : ℝ,
      g_h = 28 / 10 ∧ g_AHP = 425 / 1000 ∧ V = -60 ∧
      tau_sec21 = 60 ∧ tau_eqA19 = 25 ∧
      0 < g_h ∧ 0 < g_AHP ∧ -(885 / 10) < V ∧ V < 55 ∧
      1 / tau_sec21 < beta_nAHP ∧ 1 / tau_eqA19 < beta_nAHP := by
  refine ⟨28 / 10, 425 / 1000, -60, 60, 25, ?_⟩
  unfold beta_nAHP
  norm_num

end BioProblems.Statements.EntorhinalStellateClusteredFiring
