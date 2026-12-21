import Mathlib

/-!
# Epidermal Stemness & Differentiation: Delta–Notch Transcritical Threshold and 4D Signaling Invariance

Source: Shukla S, Singh R (2025),
*On the mechanisms of epidermal stemness and differentiation*,
npj Systems Biology and Applications (`DOI: 10.1038/s41540-025-00581-3`, `PMID: 41028717`,
`PMC12485183`).

We formalize both core dynamical tiers of the Shukla–Singh epidermal stemness model (Eqs. 1–11):
1. **Critical Delta–Notch Ligand Transcritical Bifurcation** (Eqs. 1–7):
   For terminally differentiated epidermal cells (`C_TDC`) governed by
   `dC_TDC/dt = (k₁ d / (k₂ + C_TDC) - k_{d1}) C_TDC`,
   there is a sharp critical Delta expression threshold `d_Cr = k₂ k_{d1} / k₁`:
   - If `d ≤ d_Cr`, `dC_TDC/dt < 0` strictly for all `C_TDC > 0` (complete loss of differentiated
     epidermis; only the trivial state `C_TDC = 0` exists).
   - If `d > d_Cr`, a unique positive homeostatic epidermal equilibrium
     `C_TDC* = k₁ d / k_{d1} - k₂ > 0` emerges, attracting all positive initial states
     (`dC_TDC/dt > 0` on `(0, C_TDC*)` and `< 0` on `(C_TDC*, ∞)`) and increasing linearly with `d`.
2. **4D Notch–Wnt(SC)–Wnt(TA)–YAP Signaling Positively Invariant Trapping Box** (Eqs. 8–11):
   For every Hill cooperativity exponent `n ≥ 1` and all nonnegative signaling activities,
   the vector field points inward on all 8 faces of the physiological hypercube
   `[0, M_Notch] × [0, M_WntSC] × [0, M_WntTA] × [0, M_YAP]` where `M_i = (k_i + k_{Pi}) / k_{di}`.
3. **Exact Reciprocal Hill Regulation Monotonicity** (Eqs. 8–11):
   Increasing `A_Notch` strictly elevates stem-cell `WntSC` and nuclear `YAP` production while
   strictly repressing transit-amplifying `WntTA` production; simultaneously, Notch activation is
   strictly increasing in `A_WntSC` and strictly decreasing in both `A_YAP` and `A_WntTA`.
-/

namespace BioProblems.Statements.EpidermalStemnessNotch

/-- Kinetic parameters for the epidermal TDC differentiation ODE and 4D Notch–Wnt–YAP signaling
network (Shukla & Singh 2025, Eqs. 1–11). -/
structure EpidermalParams where
  k1 : ℝ
  k2 : ℝ
  kd1 : ℝ
  kNotch : ℝ
  kdNotch : ℝ
  kPNotch : ℝ
  kWntSC : ℝ
  kdWntSC : ℝ
  kPWntSC : ℝ
  kWntTA : ℝ
  kdWntTA : ℝ
  kPWntTA : ℝ
  kYAP : ℝ
  kdYAP : ℝ
  kPYAP : ℝ
  n : ℕ
  h_k1 : 0 < k1
  h_k2 : 0 < k2
  h_kd1 : 0 < kd1
  h_kNotch : 0 < kNotch
  h_kdNotch : 0 < kdNotch
  h_kPNotch : 0 ≤ kPNotch
  h_kWntSC : 0 < kWntSC
  h_kdWntSC : 0 < kdWntSC
  h_kPWntSC : 0 ≤ kPWntSC
  h_kWntTA : 0 < kWntTA
  h_kdWntTA : 0 < kdWntTA
  h_kPWntTA : 0 ≤ kPWntTA
  h_kYAP : 0 < kYAP
  h_kdYAP : 0 < kdYAP
  h_kPYAP : 0 ≤ kPYAP
  h_n : 1 ≤ n

/-- Critical Delta ligand threshold `d_Cr = k₂ k_{d1} / k₁` (Eq. 2). -/
noncomputable def dCrit (p : EpidermalParams) : ℝ :=
  p.k2 * p.kd1 / p.k1

/-- Nontrivial homeostatic terminally differentiated cell steady state
`C_TDC*(d) = k₁ d / k_{d1} - k₂` (Eq. 1). -/
noncomputable def cTdcEq (p : EpidermalParams) (d : ℝ) : ℝ :=
  p.k1 * d / p.kd1 - p.k2

/-- Terminally differentiated epidermal cell ODE RHS (Eq. 7). -/
noncomputable def dCTdc (p : EpidermalParams) (d c : ℝ) : ℝ :=
  (p.k1 * d / (p.k2 + c) - p.kd1) * c

/-- Competitive Hill activation term for Notch (Eq. 8). -/
noncomputable def hillNotch (n : ℕ) (wSC wTA yap : ℝ) : ℝ :=
  wSC ^ n / (1 + wSC ^ n + yap ^ n + wTA ^ n)

/-- Activating Hill function `x^n / (1 + x^n)` (Eqs. 9, 11). -/
noncomputable def hillAct (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / (1 + x ^ n)

/-- Repressing Hill function `1 / (1 + x^n)` (Eq. 10). -/
noncomputable def hillRep (n : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + x ^ n)

/-- 4D Notch–Wnt(SC)–Wnt(TA)–YAP signaling ODEs (Eqs. 8–11). -/
noncomputable def dNotch (p : EpidermalParams) (notch wSC wTA yap : ℝ) : ℝ :=
  p.kNotch * hillNotch p.n wSC wTA yap - p.kdNotch * notch + p.kPNotch

noncomputable def dWntSC (p : EpidermalParams) (notch wSC : ℝ) : ℝ :=
  p.kWntSC * hillAct p.n notch - p.kdWntSC * wSC + p.kPWntSC

noncomputable def dWntTA (p : EpidermalParams) (notch wTA : ℝ) : ℝ :=
  p.kWntTA * hillRep p.n notch - p.kdWntTA * wTA + p.kPWntTA

noncomputable def dYAP (p : EpidermalParams) (notch yap : ℝ) : ℝ :=
  p.kYAP * hillAct p.n notch - p.kdYAP * yap + p.kPYAP

/-- Trapping hypercube upper bounds `M_i = (k_i + k_{Pi}) / k_{di}`. -/
noncomputable def maxNotch (p : EpidermalParams) : ℝ := (p.kNotch + p.kPNotch) / p.kdNotch
noncomputable def maxWntSC (p : EpidermalParams) : ℝ := (p.kWntSC + p.kPWntSC) / p.kdWntSC
noncomputable def maxWntTA (p : EpidermalParams) : ℝ := (p.kWntTA + p.kPWntTA) / p.kdWntTA
noncomputable def maxYAP (p : EpidermalParams) : ℝ := (p.kYAP + p.kPYAP) / p.kdYAP

/-- Target 1: Exact Delta transcritical threshold `d_Cr`, global extinction vs. positive epidermal
homeostasis attraction, and linear Delta sensitivity (Eqs. 1–7). -/
def TargetDeltaTranscriticalThreshold : Prop :=
  (∀ (p : EpidermalParams) (d c : ℝ), d ≤ dCrit p → 0 < c → dCTdc p d c < 0) ∧
  (∀ (p : EpidermalParams) (d : ℝ), dCrit p < d →
    0 < cTdcEq p d ∧
    dCTdc p d (cTdcEq p d) = 0 ∧
    (∀ c, 0 < c → c < cTdcEq p d → 0 < dCTdc p d c) ∧
    (∀ c, cTdcEq p d < c → dCTdc p d c < 0)) ∧
  (∀ (p : EpidermalParams) (d1 d2 : ℝ), d1 < d2 → cTdcEq p d1 < cTdcEq p d2)

/-- Target 2: Positive invariance of the 4D Notch–Wnt(SC)–Wnt(TA)–YAP trapping hypercube
on all 8 boundary faces (Eqs. 8–11). -/
def TargetSignalingBoxInvariance : Prop :=
  ∀ (p : EpidermalParams) (notch wSC wTA yap : ℝ),
    0 ≤ notch → 0 ≤ wSC → 0 ≤ wTA → 0 ≤ yap →
    0 ≤ dNotch p 0 wSC wTA yap ∧ dNotch p (maxNotch p) wSC wTA yap ≤ 0 ∧
    0 ≤ dWntSC p notch 0 ∧ dWntSC p notch (maxWntSC p) ≤ 0 ∧
    0 ≤ dWntTA p notch 0 ∧ dWntTA p notch (maxWntTA p) ≤ 0 ∧
    0 ≤ dYAP p notch 0 ∧ dYAP p notch (maxYAP p) ≤ 0

/-- Target 3: Exact reciprocal Hill regulation monotonicity of Notch, Wnt(SC), Wnt(TA), and YAP. -/
def TargetNotchWntYAPMonotonicity : Prop :=
  (∀ (n : ℕ) (x1 x2 : ℝ), 1 ≤ n → 0 ≤ x1 → x1 < x2 →
    hillAct n x1 < hillAct n x2 ∧ hillRep n x2 < hillRep n x1) ∧
  (∀ (n : ℕ) (wSC1 wSC2 wTA yap : ℝ), 1 ≤ n → 0 ≤ wSC1 → wSC1 < wSC2 → 0 ≤ wTA → 0 ≤ yap →
    hillNotch n wSC1 wTA yap < hillNotch n wSC2 wTA yap) ∧
  (∀ (n : ℕ) (wSC wTA yap1 yap2 : ℝ), 1 ≤ n → 0 < wSC → 0 ≤ wTA → 0 ≤ yap1 → yap1 < yap2 →
    hillNotch n wSC wTA yap2 < hillNotch n wSC wTA yap1) ∧
  (∀ (n : ℕ) (wSC wTA1 wTA2 yap : ℝ), 1 ≤ n → 0 < wSC → 0 ≤ yap → 0 ≤ wTA1 → wTA1 < wTA2 →
    hillNotch n wSC wTA2 yap < hillNotch n wSC wTA1 yap)

/-- Non-vacuity witness matching the nominal parameter ratios `k₁/k_{d1} = 0.01`, `k₂ = 0.05`
(`d_Cr = 5`) of Shukla & Singh (2025). -/
theorem nonvacuous : ∃ p : EpidermalParams, dCrit p = 5 := by
  refine ⟨{
    k1 := 1 / 100, k2 := 1 / 20, kd1 := 1,
    kNotch := 1, kdNotch := 1, kPNotch := 0,
    kWntSC := 1, kdWntSC := 1, kPWntSC := 0,
    kWntTA := 1, kdWntTA := 1, kPWntTA := 0,
    kYAP := 1, kdYAP := 1, kPYAP := 0, n := 2
    h_k1 := by norm_num
    h_k2 := by norm_num
    h_kd1 := by norm_num
    h_kNotch := by norm_num
    h_kdNotch := by norm_num
    h_kPNotch := by norm_num
    h_kWntSC := by norm_num
    h_kdWntSC := by norm_num
    h_kPWntSC := by norm_num
    h_kWntTA := by norm_num
    h_kdWntTA := by norm_num
    h_kPWntTA := by norm_num
    h_kYAP := by norm_num
    h_kdYAP := by norm_num
    h_kPYAP := by norm_num
    h_n := by omega
  }, ?_⟩
  unfold dCrit
  norm_num

/- PMC12485183, (8)–(11)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12485183.1/PMC12485183.1.xml -/

/-- Cleared target for the scalar Notch equilibrium after the 3 peripheral balances. -/
noncomputable def reducedNotch (n : ℕ) (x d b a s t y : ℝ) :=
  (d*x-b)*((1+x^n)^n+s^n+t^n+y^n)-a*s^n

noncomputable def hopfMinor (A B C D : ℝ) := C*(A*B-C)-A^2*D

theorem notch_example : reducedNotch 1 1 1 0 5 1 1 1 = 0 := by
  norm_num [reducedNotch]

end BioProblems.Statements.EpidermalStemnessNotch
