import Mathlib

/-!
# Therapy-Induced Cancer Drug Resistance, DIRF Microenvironment Feedback & Targeted Combination Synergy

Source: Sun X, Bao J, Shao Y (2016), *Mathematical Modeling of Therapy-induced Cancer Drug
Resistance: Connecting Cancer Mechanisms to Population Survival Rates*, Scientific Reports
6:22498 (`PMC4772546`, `PMID:26928089`, DOI `10.1038/srep22498`).

We formalize the core mathematical structure of the melanoma BRAF/MEK/PI3K targeted-therapy
resistance model (Methods Eqs. 1–16):

1. **Competitive Exclusion by Resistant Cells & Angiogenic Carrying-Capacity Equilibrium**
   (`TargetResistanceTakeoverAndAngiogenesis`):
   In the deterministic core of Eqs. (1)–(2), for any positive mutation rate `u > 0`, no
   equilibrium with `C_S > 0, C_R ≥ 0` can exist: the resistant-takeover state `(0, T_max)` is
   the unique nontrivial nonnegative steady state and is unconditionally locally asymptotically
   stable with lower-triangular Jacobian eigenvalues `-(u + d̃_S) < 0` and `-r̃_R < 0`. In Eq. (4),
   the angiogenic cell population `C_K` admits the unique positive steady state
   `C_K*(y) = r̃_K K_max y / (r̃_K y + d_K K_max) ∈ (0, K_max)` (where `y = (C_S + C_R)^{1/3}`),
   strictly increasing in tumor burden `y`, feeding the saturating carrying capacity
   `T_max(C_K) = C_K / (1 + C_K / K_Tm) ∈ (0, K_Tm)`.
2. **Exact DIRF Secretion/Degradation ODE Solution & Microenvironment Feedback Bounds**
   (`TargetDIRFQuasiSteadyStateAndFeedback`):
   At constant `(D, C_S)`, Eq. (6) has the exact closed-form `HasDerivAt` solution
   `[DIRF](t) = [DIRF]* + ([DIRF]_0 - [DIRF]*) exp(-d_DIRF t)` converging exponentially
   (`Filter.Tendsto`) to the quasi-steady state `[DIRF]* = (V_DS / d_DIRF) (D / (K_DS + D)) C_S`
   (Eq. 7). The DIRF-modulated growth, dissemination, and metastasis rates (Eqs. 8–11) satisfy
   exact tight bounds (`r_S ≤ r̃_S < 2 r_S`, `r_R ≤ r̃_R < 2 r_R`,
   `α q_M ≤ q̃_M < (α + 1) q_M`, `0 ≤ λ̃ < λ`) and strict monotonicity in `[DIRF]`, `D`, and `C_S`.
3. **BRAFi + MEKi vs. BRAFi + PI3Ki Synergy Mechanism, Eq. (3) Sign Audit & Bliss Identity**
   (`TargetCombinationSynergyAndSignAudit`):
   Adding MEKi to BRAFi (Eqs. 13–14) strictly increases both sensitive-cell killing `d̃_S` and
   resistance-promoting `[DIRF]` (hence raising `r̃_R`, `q̃_M`, `λ̃`), whereas adding PI3Ki to
   BRAFi (Eq. 15) strictly suppresses `[DIRF]_Eff` and strictly reduces `r̃_R`, `q̃_M`, `λ̃`
   without attenuating `d̃_S`. Moreover, under Eq. (13), `1 - d̃_S` in Eq. (3) stays strictly
   positive for all doses iff `d_S ≤ 1/2` (and turns negative at high dual BRAFi+MEKi doses
   whenever `d_S > 1/2`). Finally, the Bliss combination index (Eq. 16) satisfies the exact
   survival-probability identity `CI(R₁, R₂, R₁₂) = (1 - R₁)(1 - R₂) - (1 - R₁₂)`.
-/

namespace BioProblems.Statements.TherapyInducedDrugResistanceDIRF

/-- Positive biophysical and pharmacokinetic parameters of the Sun–Bao–Shao (2016) cancer
drug-resistance model (Eqs. 1–16). -/
structure ResistanceDIRFParams where
  rS : ℝ
  rR : ℝ
  u : ℝ
  dS : ℝ
  KDrug : ℝ
  rK : ℝ
  Kmax : ℝ
  dK : ℝ
  KTm : ℝ
  VDS : ℝ
  KDS : ℝ
  dDIRF : ℝ
  K1D : ℝ
  K2D : ℝ
  K3D : ℝ
  Klam : ℝ
  qM : ℝ
  α : ℝ
  lam : ℝ
  KBRAFi : ℝ
  KMEKi : ℝ
  KDS1 : ℝ
  KDS2 : ℝ
  KPI3Ki : ℝ

/-- Strict positivity admissibility predicate for `ResistanceDIRFParams`. -/
def ResistanceDIRFParams.IsPos (p : ResistanceDIRFParams) : Prop :=
  0 < p.rS ∧ 0 < p.rR ∧ 0 < p.u ∧ 0 < p.dS ∧ 0 < p.KDrug ∧
  0 < p.rK ∧ 0 < p.Kmax ∧ 0 < p.dK ∧ 0 < p.KTm ∧
  0 < p.VDS ∧ 0 < p.KDS ∧ 0 < p.dDIRF ∧
  0 < p.K1D ∧ 0 < p.K2D ∧ 0 < p.K3D ∧ 0 < p.Klam ∧
  0 < p.qM ∧ 0 < p.α ∧ 0 < p.lam ∧
  0 < p.KBRAFi ∧ 0 < p.KMEKi ∧ 0 < p.KDS1 ∧ 0 < p.KDS2 ∧ 0 < p.KPI3Ki

/-- Deterministic drift of drug-sensitive primary tumor cells `C_S` (Eq. 1). -/
noncomputable def dCSDrift (rSe u dSe Tmax CS CR : ℝ) : ℝ :=
  rSe * CS * (1 - (CS + CR) / Tmax) - u * CS - dSe * CS

/-- Deterministic drift of drug-resistant primary tumor cells `C_R` (Eq. 2). -/
noncomputable def dCRDrift (rRe u Tmax CS CR : ℝ) : ℝ :=
  rRe * CR * (1 - (CS + CR) / Tmax) + u * CS

/-- Deterministic drift of angiogenic endothelial cells `C_K` parameterized by `y = (C_S + C_R)^{1/3}`
(Eq. 4). -/
noncomputable def dCKDrift (p : ResistanceDIRFParams) (y CK : ℝ) : ℝ :=
  p.rK * y ^ 3 * (1 - CK / p.Kmax) - p.dK * y ^ 2 * CK

/-- Closed-form unique angiogenic equilibrium `C_K*(y)` (Eq. 4). -/
noncomputable def ckEquilibrium (p : ResistanceDIRFParams) (y : ℝ) : ℝ :=
  p.rK * p.Kmax * y / (p.rK * y + p.dK * p.Kmax)

/-- Angiogenesis-dependent maximal tumor carrying capacity `T_max(C_K) = C_K / (1 + C_K / K_Tm)`. -/
noncomputable def tMaxCapacity (p : ResistanceDIRFParams) (CK : ℝ) : ℝ :=
  CK / (1 + CK / p.KTm)

/-- Quasi-steady-state secreted DIRF concentration `[DIRF]* = (V_DS / d_DIRF) (D / (K_DS + D)) C_S`
(Eq. 7). -/
noncomputable def dirfQSS (p : ResistanceDIRFParams) (D CS : ℝ) : ℝ :=
  (p.VDS / p.dDIRF) * (D / (p.KDS + D)) * CS

/-- Exact analytic solution of the linear DIRF ODE (Eq. 6) at constant `(D, C_S)`. -/
noncomputable def dirfAnalytic (p : ResistanceDIRFParams) (D CS F0 t : ℝ) : ℝ :=
  dirfQSS p D CS + (F0 - dirfQSS p D CS) * Real.exp (-p.dDIRF * t)

/-- DIRF-stimulated growth rate of sensitive tumor cells `r̃_S(F)` (Eq. 8). -/
noncomputable def rSTilde (p : ResistanceDIRFParams) (F : ℝ) : ℝ :=
  p.rS * (1 + F / (p.K1D + F))

/-- DIRF-stimulated growth rate of resistant tumor cells `r̃_R(F)` (Eq. 9). -/
noncomputable def rRTilde (p : ResistanceDIRFParams) (F : ℝ) : ℝ :=
  p.rR * (1 + F / (p.K2D + F))

/-- DIRF-stimulated dissemination rate `q̃_M(F)` (Eq. 10). -/
noncomputable def qMTilde (p : ResistanceDIRFParams) (F : ℝ) : ℝ :=
  p.qM * (p.α + F / (p.K3D + F))

/-- DIRF-stimulated Poisson metastasis intensity `λ̃(F)` (Eq. 11). -/
noncomputable def lamTilde (p : ResistanceDIRFParams) (F : ℝ) : ℝ :=
  p.lam * (F / (p.Klam + F))

/-- Combined BRAF + MEK inhibitor sensitive-cell killing rate `d̃_S(B, M)` (Eq. 13). -/
noncomputable def dSCombo (p : ResistanceDIRFParams) (B M : ℝ) : ℝ :=
  p.dS * (B / (p.KBRAFi + B) + M / (p.KMEKi + M))

/-- Combined BRAF + MEK inhibitor QSS DIRF secretion `[DIRF](B, M, C_S)` (Eq. 14). -/
noncomputable def dirfCombo (p : ResistanceDIRFParams) (B M CS : ℝ) : ℝ :=
  (p.VDS / p.dDIRF) * (B / (p.KDS1 + B) + M / (p.KDS2 + M)) * CS

/-- PI3K-inhibitor-attenuated effective DIRF signal `[DIRF]_Eff` (Eq. 15). -/
noncomputable def dirfEffPI3K (p : ResistanceDIRFParams) (FBRAF P : ℝ) : ℝ :=
  FBRAF * (p.KPI3Ki / (p.KPI3Ki + P))

/-- Bliss Independence combination index `CI = R₁₂ - (R₁ + R₂ - R₁ R₂)` (Eq. 16). -/
def blissCI (R1 R2 R12 : ℝ) : ℝ :=
  R12 - (R1 + R2 - R1 * R2)

/-- Target 1: Unconditional competitive exclusion of sensitive cells (unique nontrivial nonnegative
equilibrium `(0, T_max)` with stable lower-triangular Jacobian eigenvalues `-(u + d̃_S)` and `-r̃_R`),
plus unique positive angiogenic equilibrium `C_K*(y) ∈ (0, K_max)` and saturating carrying capacity
`T_max(C_K) ∈ (0, K_Tm)`. -/
def TargetResistanceTakeoverAndAngiogenesis : Prop :=
  (∀ (rSe rRe u dSe Tmax CS CR : ℝ),
    0 < rSe → 0 < rRe → 0 < u → 0 ≤ dSe → 0 < Tmax → 0 ≤ CS → 0 ≤ CR →
    ((0 < CS + CR ∧ dCSDrift rSe u dSe Tmax CS CR = 0 ∧ dCRDrift rRe u Tmax CS CR = 0) ↔
      (CS = 0 ∧ CR = Tmax))) ∧
  (∀ (rSe rRe u dSe Tmax : ℝ),
    0 < rSe → 0 < rRe → 0 < u → 0 ≤ dSe → 0 < Tmax →
    HasDerivAt (fun x => dCSDrift rSe u dSe Tmax x Tmax) (-(u + dSe)) 0 ∧
    HasDerivAt (fun y => dCSDrift rSe u dSe Tmax 0 y) 0 Tmax ∧
    HasDerivAt (fun x => dCRDrift rRe u Tmax x Tmax) (u - rRe) 0 ∧
    HasDerivAt (fun y => dCRDrift rRe u Tmax 0 y) (-rRe) Tmax ∧
    (-(u + dSe) + (-rRe) < 0) ∧
    (0 < (-(u + dSe)) * (-rRe))) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (y CK : ℝ), 0 < y →
    (dCKDrift p y CK = 0 ↔ CK = ckEquilibrium p y) ∧
    0 < ckEquilibrium p y ∧ ckEquilibrium p y < p.Kmax) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (y1 y2 : ℝ), 0 < y1 → y1 < y2 →
    ckEquilibrium p y1 < ckEquilibrium p y2) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (CK1 CK2 : ℝ), 0 < CK1 → CK1 < CK2 →
    0 < tMaxCapacity p CK1 ∧ tMaxCapacity p CK1 < tMaxCapacity p CK2 ∧
    tMaxCapacity p CK2 < p.KTm)

/-- Target 2: Exact analytic ODE solution and exponential convergence of Eq. (6) to QSS Eq. (7),
together with tight bounds and strict monotonicity of DIRF-modulated rates (Eqs. 8–11). -/
def TargetDIRFQuasiSteadyStateAndFeedback : Prop :=
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (D CS F0 t : ℝ), 0 ≤ D → 0 ≤ CS →
    HasDerivAt (dirfAnalytic p D CS F0)
      ((p.VDS * D / (p.KDS + D)) * CS - p.dDIRF * dirfAnalytic p D CS F0 t) t ∧
    dirfAnalytic p D CS F0 0 = F0) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (D CS F0 : ℝ), 0 ≤ D → 0 ≤ CS →
    Filter.Tendsto (dirfAnalytic p D CS F0) Filter.atTop (nhds (dirfQSS p D CS))) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (F : ℝ), 0 ≤ F →
    p.rS ≤ rSTilde p F ∧ rSTilde p F < 2 * p.rS ∧
    p.rR ≤ rRTilde p F ∧ rRTilde p F < 2 * p.rR ∧
    p.α * p.qM ≤ qMTilde p F ∧ qMTilde p F < (p.α + 1) * p.qM ∧
    0 ≤ lamTilde p F ∧ lamTilde p F < p.lam) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (F1 F2 : ℝ), 0 ≤ F1 → F1 < F2 →
    rSTilde p F1 < rSTilde p F2 ∧
    rRTilde p F1 < rRTilde p F2 ∧
    qMTilde p F1 < qMTilde p F2 ∧
    lamTilde p F1 < lamTilde p F2)

/-- Target 3: Mechanistic comparison of BRAFi+MEKi vs. BRAFi+PI3Ki (Eqs. 13–15), sign-threshold
audit of `1 - d̃_S` in Eq. (3) under dual BRAFi+MEKi, and exact Bliss Independence survival
identity (Eq. 16). -/
def TargetCombinationSynergyAndSignAudit : Prop :=
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (B M CS : ℝ), 0 < B → 0 < M → 0 < CS →
    dSCombo p B 0 < dSCombo p B M ∧ dSCombo p B M < 2 * p.dS ∧
    dirfCombo p B 0 CS < dirfCombo p B M CS ∧
    rRTilde p (dirfCombo p B 0 CS) < rRTilde p (dirfCombo p B M CS) ∧
    qMTilde p (dirfCombo p B 0 CS) < qMTilde p (dirfCombo p B M CS) ∧
    lamTilde p (dirfCombo p B 0 CS) < lamTilde p (dirfCombo p B M CS)) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos → ∀ (FBRAF P : ℝ), 0 < FBRAF → 0 < P →
    0 < dirfEffPI3K p FBRAF P ∧ dirfEffPI3K p FBRAF P < FBRAF ∧
    rRTilde p (dirfEffPI3K p FBRAF P) < rRTilde p FBRAF ∧
    qMTilde p (dirfEffPI3K p FBRAF P) < qMTilde p FBRAF ∧
    lamTilde p (dirfEffPI3K p FBRAF P) < lamTilde p FBRAF) ∧
  (∀ (p : ResistanceDIRFParams), p.IsPos →
    (p.dS ≤ 1 / 2 → ∀ (B M : ℝ), 0 ≤ B → 0 ≤ M → 0 < 1 - dSCombo p B M) ∧
    (1 / 2 < p.dS → ∃ (B M : ℝ), 0 < B ∧ 0 < M ∧ 1 - dSCombo p B M < 0)) ∧
  (∀ (R1 R2 R12 : ℝ),
    blissCI R1 R2 R12 = (1 - R1) * (1 - R2) - (1 - R12) ∧
    blissCI R1 R2 R12 = blissCI R2 R1 R12 ∧
    (0 ≤ R1 → R1 ≤ 1 → 0 ≤ R2 → R2 ≤ 1 → 0 ≤ R12 → R12 ≤ 1 →
      -1 ≤ blissCI R1 R2 R12 ∧ blissCI R1 R2 R12 ≤ 1))

/-- Non-vacuity witness using representative dimensionless melanoma BRAF/MEK/PI3K parameters
consistent with Sun et al. (2016) (`C_S(0) = 0.2`, `C_R(0) = 0.001`, `C_K(0) = 0.1`,
progression threshold `C_Th = 1.6`). -/
theorem nonvacuous :
    let p : ResistanceDIRFParams := {
      rS := 3 / 100
      rR := 2 / 100
      u := 1 / 1000
      dS := 6 / 10
      KDrug := 1
      rK := 1 / 10
      Kmax := 2
      dK := 2 / 100
      KTm := 3
      VDS := 5 / 10
      KDS := 1
      dDIRF := 5
      K1D := 1 / 10
      K2D := 1 / 10
      K3D := 1 / 10
      Klam := 1 / 10
      qM := 1 / 100
      α := 1
      lam := 1 / 10
      KBRAFi := 1
      KMEKi := 1
      KDS1 := 1
      KDS2 := 1
      KPI3Ki := 1
    }
    p.IsPos ∧ 1 / 2 < p.dS ∧ 1 - dSCombo p 9 9 < 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold ResistanceDIRFParams.IsPos; norm_num
  · norm_num
  · unfold dSCombo; norm_num

end BioProblems.Statements.TherapyInducedDrugResistanceDIRF
