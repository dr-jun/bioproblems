import Mathlib

/-!
# Mesenchymal Stem Cell Mechanotransduction & Mechanical Memory Dynamics

Source: Peng T, Liu L, MacLean AL, Wong CW, Zhao W, Nie Q (2017),
*A mathematical model of mechanotransduction reveals how mechanical memory regulates
mesenchymal stem cell fate decisions*, BMC Systems Biology 11:55
(`DOI: 10.1186/s12918-017-0429-x`, `PMID: 28511648`, `PMC5434622`).

We formalize the 6-variable Hill-kinetics MSC mechanotransduction ODE system (Eqs. 1–6)
linking substrate stiffness `S ≥ 0`, effective substrate adhesion area `[SAA]` (`x₁`),
nuclear mechanosensor `[YAP/TAZ]` (`x₂`), and the four lineage master regulators
`[TUBB3]` (neurogenic, `x₃`), `[PPARG]` (adipogenic, `x₄`), `[MYOD1]` (myogenic, `x₅`),
and `[RUNX2]` (osteogenic, `x₆`):
1. **Compact Invariant Trapping Box** (`TargetTrappingBoxInvariance`): For arbitrary positive
   kinetic parameters and nonnegative feedback gain `fb ≥ 0`, the nonnegative orthant is
   positively invariant and the explicit 6D hyper-rectangle
   `[0, (k₁+k₂+k₃+k₄)/d₁] × [0, k₅(k₁+k₂+k₃+k₄)/(d₁ d₂)] × [0, k₆/d₃] × [0, k₇/d₄] × [0, k₈/d₅] × [0, k₉/d₆]`
   is a positively invariant trapping region.
2. **Exact 1D Equilibrium Reduction & Feedback-Ablation Uniqueness** (`TargetFeedbackAblationUniqueness`):
   Every steady state of Eqs. (1–6) reduces exactly to a scalar fixed-point equation in `[SAA]`,
   and when lineage-to-SAA mechanical feedback is ablated (`fb = 0`, Peng et al. Fig. 6),
   every substrate stiffness `S ≥ 0` admits a unique closed-form equilibrium whose `[SAA]` level
   is strictly increasing in `S`, rigorously proving that multistability and mechanical memory
   cannot occur without lineage-to-SAA feedback.
3. **Exact Unimodal Lineage Peak Law** (`TargetUnimodalLineagePeak`): Whenever the repression
   Hill exponent `q` exceeds the activation Hill exponent `p` (as holds for all four lineages
   in Table 2: `(2,8)`, `(2,8)`, `(20,60)`, `(45,55)`), the steady-state lineage expression
   curve `R(x) = (k/d) (x/K_a)^p / (1 + (x/K_a)^p + (x/K_r)^q)` has exact derivative whose sign
   switches once from positive to negative at `(x / K_r)^q = p / (q - p)` — independent of the
   activation threshold `K_a` — analytically explaining the stiffness-ordered four-lineage
   response windows (`TUBB3 < PPARG < MYOD1 < RUNX2`).
-/

noncomputable section

namespace BioProblems.Statements.MSCMechanotransductionMemory

/-- Positive kinetic rates, degradation rates, Hill thresholds, and positive integer Hill
exponents for the 6-variable Peng et al. (2017) MSC mechanotransduction model (Eqs. 1–6). -/
structure MSCParams where
  k1 : ℝ
  k2 : ℝ
  k3 : ℝ
  k4 : ℝ
  k5 : ℝ
  k6 : ℝ
  k7 : ℝ
  k8 : ℝ
  k9 : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  d4 : ℝ
  d5 : ℝ
  d6 : ℝ
  K1 : ℝ
  K2 : ℝ
  K3 : ℝ
  K4 : ℝ
  K5 : ℝ
  K6 : ℝ
  K7 : ℝ
  K8 : ℝ
  K9 : ℝ
  K10 : ℝ
  K11 : ℝ
  K12 : ℝ
  K13 : ℝ
  K14 : ℝ
  K15 : ℝ
  K16 : ℝ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  n5 : ℕ
  n6 : ℕ
  n7 : ℕ
  n8 : ℕ
  n9 : ℕ
  n10 : ℕ
  n11 : ℕ
  n12 : ℕ
  n13 : ℕ
  n14 : ℕ
  n15 : ℕ
  n16 : ℕ
  h_k1 : 0 < k1
  h_k2 : 0 < k2
  h_k3 : 0 < k3
  h_k4 : 0 < k4
  h_k5 : 0 < k5
  h_k6 : 0 < k6
  h_k7 : 0 < k7
  h_k8 : 0 < k8
  h_k9 : 0 < k9
  h_d1 : 0 < d1
  h_d2 : 0 < d2
  h_d3 : 0 < d3
  h_d4 : 0 < d4
  h_d5 : 0 < d5
  h_d6 : 0 < d6
  h_K1 : 0 < K1
  h_K2 : 0 < K2
  h_K3 : 0 < K3
  h_K4 : 0 < K4
  h_K5 : 0 < K5
  h_K6 : 0 < K6
  h_K7 : 0 < K7
  h_K8 : 0 < K8
  h_K9 : 0 < K9
  h_K10 : 0 < K10
  h_K11 : 0 < K11
  h_K12 : 0 < K12
  h_K13 : 0 < K13
  h_K14 : 0 < K14
  h_K15 : 0 < K15
  h_K16 : 0 < K16
  h_n1 : 0 < n1
  h_n3 : 0 < n3
  h_n5 : 0 < n5
  h_n7 : 0 < n7

/-- Non-cooperative OR-gate Hill activation `(u + v) / (1 + u + v)`. -/
def hillOr (u v : ℝ) : ℝ :=
  (u + v) / (1 + u + v)

/-- Competitive Hill activation-repression `u / (1 + u + v)`. -/
def hillComp (u v : ℝ) : ℝ :=
  u / (1 + u + v)

/-- Eq. (1): `[SAA]` ODE RHS with feedback switch `fb ≥ 0` (`fb = 1` full model, `fb = 0` ablated). -/
def dSAA (P : MSCParams) (fb S x1 x3 x4 x5 x6 : ℝ) : ℝ :=
  P.k1 * hillOr ((S / P.K1) ^ P.n1) (fb * (x3 / P.K2) ^ P.n2) +
  P.k2 * hillOr ((S / P.K3) ^ P.n3) (fb * (x4 / P.K4) ^ P.n4) +
  P.k3 * hillOr ((S / P.K5) ^ P.n5) (fb * (x5 / P.K6) ^ P.n6) +
  P.k4 * hillOr ((S / P.K7) ^ P.n7) (fb * (x6 / P.K8) ^ P.n8) - P.d1 * x1

/-- Eq. (2): `[YAP/TAZ]` ODE RHS. -/
def dYAP (P : MSCParams) (x1 x2 : ℝ) : ℝ :=
  P.k5 * x1 - P.d2 * x2

/-- Eq. (3): `[TUBB3]` (neurogenic) ODE RHS. -/
def dTUBB3 (P : MSCParams) (x1 x2 x3 : ℝ) : ℝ :=
  P.k6 * hillComp ((x1 / P.K9) ^ P.n9) ((x2 / P.K10) ^ P.n10) - P.d3 * x3

/-- Eq. (4): `[PPARG]` (adipogenic) ODE RHS. -/
def dPPARG (P : MSCParams) (x1 x2 x4 : ℝ) : ℝ :=
  P.k7 * hillComp ((x1 / P.K11) ^ P.n11) ((x2 / P.K12) ^ P.n12) - P.d4 * x4

/-- Eq. (5): `[MYOD1]` (myogenic) ODE RHS. -/
def dMYOD1 (P : MSCParams) (x1 x2 x5 : ℝ) : ℝ :=
  P.k8 * hillComp ((x2 / P.K13) ^ P.n13) ((x1 / P.K14) ^ P.n14) - P.d5 * x5

/-- Eq. (6): `[RUNX2]` (osteogenic) ODE RHS. -/
def dRUNX2 (P : MSCParams) (x1 x2 x6 : ℝ) : ℝ :=
  P.k9 * hillComp ((x2 / P.K15) ^ P.n15) ((x1 / P.K16) ^ P.n16) - P.d6 * x6

/-- Upper trapping-box bounds for the 6 state variables. -/
def saaMax (P : MSCParams) : ℝ := (P.k1 + P.k2 + P.k3 + P.k4) / P.d1
def yapMax (P : MSCParams) : ℝ := P.k5 * saaMax P / P.d2
def tubbMax (P : MSCParams) : ℝ := P.k6 / P.d3
def ppargMax (P : MSCParams) : ℝ := P.k7 / P.d4
def myodMax (P : MSCParams) : ℝ := P.k8 / P.d5
def runxMax (P : MSCParams) : ℝ := P.k9 / P.d6

/-- Closed-form steady-state maps expressing `[YAP/TAZ]` and the four lineage markers
purely as functions of `[SAA]` (`x₁`). -/
def yapEq (P : MSCParams) (x1 : ℝ) : ℝ := (P.k5 / P.d2) * x1

def tubbEq (P : MSCParams) (x1 : ℝ) : ℝ :=
  (P.k6 / P.d3) * hillComp ((x1 / P.K9) ^ P.n9) ((yapEq P x1 / P.K10) ^ P.n10)

def ppargEq (P : MSCParams) (x1 : ℝ) : ℝ :=
  (P.k7 / P.d4) * hillComp ((x1 / P.K11) ^ P.n11) ((yapEq P x1 / P.K12) ^ P.n12)

def myodEq (P : MSCParams) (x1 : ℝ) : ℝ :=
  (P.k8 / P.d5) * hillComp ((yapEq P x1 / P.K13) ^ P.n13) ((x1 / P.K14) ^ P.n14)

def runxEq (P : MSCParams) (x1 : ℝ) : ℝ :=
  (P.k9 / P.d6) * hillComp ((yapEq P x1 / P.K15) ^ P.n15) ((x1 / P.K16) ^ P.n16)

/-- Closed-form unique `[SAA]` steady state when lineage-to-SAA feedback is ablated (`fb = 0`). -/
def saaNoFeedback (P : MSCParams) (S : ℝ) : ℝ :=
  (P.k1 * hillOr ((S / P.K1) ^ P.n1) 0 +
   P.k2 * hillOr ((S / P.K3) ^ P.n3) 0 +
   P.k3 * hillOr ((S / P.K5) ^ P.n5) 0 +
   P.k4 * hillOr ((S / P.K7) ^ P.n7) 0) / P.d1

/-- Steady-state equilibrium predicate for Eqs. (1–6). -/
def IsEquilibrium (P : MSCParams) (fb S x1 x2 x3 x4 x5 x6 : ℝ) : Prop :=
  dSAA P fb S x1 x3 x4 x5 x6 = 0 ∧
  dYAP P x1 x2 = 0 ∧
  dTUBB3 P x1 x2 x3 = 0 ∧
  dPPARG P x1 x2 x4 = 0 ∧
  dMYOD1 P x1 x2 x5 = 0 ∧
  dRUNX2 P x1 x2 x6 = 0

/-- Generic steady-state MSC lineage response curve as a function of `x = [SAA]`:
`R(x) = (k/d) (x/K_a)^p / (1 + (x/K_a)^p + (x/K_r)^q)`. -/
def lineageCurve (k d Ka Kr : ℝ) (p q : ℕ) (x : ℝ) : ℝ :=
  (k / d) * ((x / Ka) ^ p / (1 + (x / Ka) ^ p + (x / Kr) ^ q))

/-- Exact analytic derivative of `lineageCurve` for `x > 0`. -/
def lineageCurveDeriv (k d Ka Kr : ℝ) (p q : ℕ) (x : ℝ) : ℝ :=
  (k / d) * ((x ^ (p - 1) / Ka ^ p) * ((p : ℝ) - ((q : ℝ) - (p : ℝ)) * (x / Kr) ^ q)) /
    (1 + (x / Ka) ^ p + (x / Kr) ^ q) ^ 2

/-- Target 1: Nonnegative orthant and compact trapping hyper-rectangle invariance
for the full 6-variable MSC mechanotransduction ODE (Eqs. 1–6). -/
def TargetTrappingBoxInvariance : Prop :=
  ∀ (P : MSCParams) (fb S x1 x2 x3 x4 x5 x6 : ℝ),
    0 ≤ fb → 0 ≤ S →
    0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 →
    (0 ≤ dSAA P fb S 0 x3 x4 x5 x6 ∧
     0 ≤ dYAP P x1 0 ∧
     0 ≤ dTUBB3 P x1 x2 0 ∧
     0 ≤ dPPARG P x1 x2 0 ∧
     0 ≤ dMYOD1 P x1 x2 0 ∧
     0 ≤ dRUNX2 P x1 x2 0) ∧
    (dSAA P fb S (saaMax P) x3 x4 x5 x6 < 0 ∧
     (x1 ≤ saaMax P → dYAP P x1 (yapMax P) ≤ 0) ∧
     dTUBB3 P x1 x2 (tubbMax P) < 0 ∧
     dPPARG P x1 x2 (ppargMax P) < 0 ∧
     dMYOD1 P x1 x2 (myodMax P) < 0 ∧
     dRUNX2 P x1 x2 (runxMax P) < 0)

/-- Target 2: Exact 1D equilibrium reduction and feedback-ablation uniqueness theorem
(proving Peng et al. Fig. 6: blocking lineage-to-SAA feedback destroys bistability/memory). -/
def TargetFeedbackAblationUniqueness : Prop :=
  (∀ (P : MSCParams) (fb S x1 x2 x3 x4 x5 x6 : ℝ),
    IsEquilibrium P fb S x1 x2 x3 x4 x5 x6 →
    x2 = yapEq P x1 ∧ x3 = tubbEq P x1 ∧ x4 = ppargEq P x1 ∧
    x5 = myodEq P x1 ∧ x6 = runxEq P x1) ∧
  (∀ (P : MSCParams) (S : ℝ), 0 ≤ S →
    let x1 := saaNoFeedback P S
    0 ≤ x1 ∧ x1 < saaMax P ∧
    IsEquilibrium P 0 S x1 (yapEq P x1) (tubbEq P x1) (ppargEq P x1) (myodEq P x1) (runxEq P x1) ∧
    (∀ y1 y2 y3 y4 y5 y6 : ℝ, IsEquilibrium P 0 S y1 y2 y3 y4 y5 y6 →
      y1 = x1 ∧ y2 = yapEq P x1 ∧ y3 = tubbEq P x1 ∧
      y4 = ppargEq P x1 ∧ y5 = myodEq P x1 ∧ y6 = runxEq P x1)) ∧
  (∀ (P : MSCParams) (S1 S2 : ℝ), 0 ≤ S1 → S1 < S2 →
    saaNoFeedback P S1 < saaNoFeedback P S2)

/-- Target 3: Exact derivative and unimodal stiffness-peak law for MSC lineage response curves
when `0 < p < q` (Table 2: TUBB3 (2,8), PPARG (2,8), MYOD1 (20,60), RUNX2 (45,55)). -/
def TargetUnimodalLineagePeak : Prop :=
  ∀ (k d Ka Kr x : ℝ) (p q : ℕ),
    0 < k → 0 < d → 0 < Ka → 0 < Kr → 0 < x → 0 < p → p < q →
    HasDerivAt (lineageCurve k d Ka Kr p q) (lineageCurveDeriv k d Ka Kr p q x) x ∧
    (0 < lineageCurveDeriv k d Ka Kr p q x ↔
      (x / Kr) ^ q < (p : ℝ) / ((q : ℝ) - (p : ℝ))) ∧
    (lineageCurveDeriv k d Ka Kr p q x = 0 ↔
      (x / Kr) ^ q = (p : ℝ) / ((q : ℝ) - (p : ℝ))) ∧
    (lineageCurveDeriv k d Ka Kr p q x < 0 ↔
      (p : ℝ) / ((q : ℝ) - (p : ℝ)) < (x / Kr) ^ q)

/-- Non-vacuity witness matching Peng et al. (2017) Table 2 exact parameters for the four
MSC lineages (`k₁..k₉`, `dᵢ = 1`, `K₁..K₁₆`, `n₁..n₁₆`), verifying the Table 2 trapping
bound `saaMax = 16.4` and the neurogenic TUBB3 peak exponent ratio `p/(q - p) = 1/3`. -/
theorem nonvacuous :
    ∃ (P : MSCParams), saaMax P = 82 / 5 ∧ (P.n9 : ℝ) / ((P.n10 : ℝ) - (P.n9 : ℝ)) = 1 / 3 := by
  refine ⟨{
    k1 := 1 / 5, k2 := 11 / 5, k3 := 5, k4 := 9, k5 := 4,
    k6 := 29 / 10, k7 := 3, k8 := 5, k9 := 2,
    d1 := 1, d2 := 1, d3 := 1, d4 := 1, d5 := 1, d6 := 1,
    K1 := 600, K2 := 11 / 10, K3 := 1300, K4 := 4 / 5,
    K5 := 20000, K6 := 1, K7 := 60000, K8 := 11 / 10,
    K9 := 1 / 10, K10 := 1 / 2, K11 := 89 / 100, K12 := 4,
    K13 := 12, K14 := 3, K15 := 16, K16 := 9 / 2,
    n1 := 4, n2 := 2, n3 := 6, n4 := 2, n5 := 4, n6 := 20, n7 := 6, n8 := 20,
    n9 := 2, n10 := 8, n11 := 2, n12 := 8, n13 := 20, n14 := 60, n15 := 45, n16 := 55,
    h_k1 := by norm_num, h_k2 := by norm_num, h_k3 := by norm_num, h_k4 := by norm_num,
    h_k5 := by norm_num, h_k6 := by norm_num, h_k7 := by norm_num, h_k8 := by norm_num,
    h_k9 := by norm_num,
    h_d1 := by norm_num, h_d2 := by norm_num, h_d3 := by norm_num,
    h_d4 := by norm_num, h_d5 := by norm_num, h_d6 := by norm_num,
    h_K1 := by norm_num, h_K2 := by norm_num, h_K3 := by norm_num, h_K4 := by norm_num,
    h_K5 := by norm_num, h_K6 := by norm_num, h_K7 := by norm_num, h_K8 := by norm_num,
    h_K9 := by norm_num, h_K10 := by norm_num, h_K11 := by norm_num, h_K12 := by norm_num,
    h_K13 := by norm_num, h_K14 := by norm_num, h_K15 := by norm_num, h_K16 := by norm_num,
    h_n1 := by decide, h_n3 := by decide, h_n5 := by decide, h_n7 := by decide
  }, ?_⟩
  unfold saaMax
  norm_num

/- Peng et al., (1)–(6), (12)–(16), two seeding passages, Fig. 6.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5434622.1/PMC5434622.1.xml -/

noncomputable def FoldAt (res slope : ℝ → ℝ) (x : ℝ) := res x = 0 ∧ slope x = 0

theorem nonvacuous_fold : FoldAt (fun x => x^2) (fun x => 2*x) 0 := by
  norm_num [FoldAt]

end BioProblems.Statements.MSCMechanotransductionMemory
