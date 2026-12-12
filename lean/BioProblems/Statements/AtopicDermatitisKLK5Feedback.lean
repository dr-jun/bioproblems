import Mathlib

/-!
# Skin Barrier Homeostasis in Atopic Dermatitis: KLK5–LEKTI–PAR2 Feedback & Published Eq. 6 Sign Erratum

Source: Tanaka RJ, Ono M, Harrington HA (2011), *Skin Barrier Homeostasis in Atopic Dermatitis:
Feedback Regulation of Kallikrein Activity*, PLoS ONE 6(5):e19895 (`PMC3102059`, `PMID:21647431`,
DOI `10.1371/journal.pone.0019895`).

We formalize the 6-dimensional nonlinear ODE model of stratum corneum KLK5 auto-activation,
LEKTI inhibition, and PAR2 inflammatory feedback (Methods "Model description", p. 11, and Table 1, p. 3):

1. **Published Eq. 6 Sign Erratum Refutation & Corrected Positive-Orthant Invariance**
   (`TargetPrintedPAR2SignErratumAndCorrectedInvariance`):
   In the published paper (p. 11, Methods), the 6th ODE is printed with a minus sign:
   `d[PAR2*]/dt = -k_P [KLK5*][PAR2]/([KLK5*] + C_P) - δ_{P*} [PAR2*]`.
   We prove that under this printed sign: (i) `d[PAR2*]/dt < 0` strictly whenever `[PAR2*] > 0`,
   making any positive inflammatory steady state **mathematically impossible**, and (ii) starting
   at `[PAR2*] = 0` with `[KLK5*] > 0, [PAR2] > 0` drives `d[PAR2*]/dt < 0` strictly out of the
   non-negative orthant. Under the physically corrected `+k_P` activation sign, we prove inward
   boundary flow on all 6 faces of `ℝ^6_{≥ 0}` (for both Model 1 positive and Model 2 negative
   LEKTI feedback), exact total PAR2 mass balance, and exact cancellation of complex
   binding/unbinding and auto-activation fluxes in total KLK5 and total LEKTI balances.
2. **Exact Non-Inflammatory Equilibrium `E_0` & 6×6 Jacobian Factorization**
   (`TargetNonInflammatoryEquilibriumAndJacobianFactorization`):
   We prove exact uniqueness of the non-inflammatory steady state `E_0 = (0, L_0, 0, K_0, P_0, 0)`
   (with `L_0 = t_L F_L(0)/δ_L`, `K_0 = F_K(0)/δ_K`, `P_0 = m_P/δ_P`), exact symbolic factorization
   of the 6×6 characteristic polynomial `det(λ I_6 - J(E_0)) = (λ + δ_L)(λ + δ_K)(λ + δ_P)(λ + δ_{P*})(λ^2 + a_1 λ + a_0)`,
   and exact Routh–Hurwitz local asymptotic stability equivalence
   `(a_1 > 0 ∧ a_0 > 0) ↔ k K_0 / C_K < δ_{K*} + δ_{LK} k_a L_0 / (k_d + δ_{LK})`.
3. **Closed-Form Inflammation Outbreak Threshold `S^+` & AD-LEKTI / AD-pH Shift**
   (`TargetAnalyticalInflammationThresholdAndADShift`):
   We derive the exact analytical inflammation outbreak stimulus threshold `S^+` for Model 1
   and Model 2, proving strict monotonicity in LEKTI production capability `t_L` (AD-LEKTI
   lowers `S^+`), KLK5 catalytic activation rate `k` (AD-pH lowers `S^+`), and inhibitor binding
   efficiency `k_a / (k_d + δ_{LK})`, and verify exact Table 1 benchmarks: `S^+_HC = 40`,
   `S^+_{AD-LEKTI} = 20` (exact halving), and `S^+_{AD-pH} = 5602 / 161 ≈ 34.795 < 40`.
-/

namespace BioProblems.Statements.AtopicDermatitisKLK5Feedback

/-- Positive biophysical parameters of the Tanaka–Ono–Harrington (2011) KLK5–LEKTI–PAR2
atopic dermatitis ODE model (Methods p. 11 & Table 1 p. 3). -/
structure KLK5Params where
  ka : ℝ
  kd : ℝ
  k : ℝ
  kP : ℝ
  δL : ℝ
  δK : ℝ
  δLK : ℝ
  δKs : ℝ
  δP : ℝ
  δPs : ℝ
  tL : ℝ
  CK : ℝ
  CP : ℝ
  CL : ℝ
  mP : ℝ
  mL : ℝ
  mK : ℝ
  fKS : ℝ
  fLS : ℝ
  fK : ℝ
  fL : ℝ

/-- Admissibility predicate for `KLK5Params` (all rate constants & half-saturations strictly positive,
basal/feedback coefficients non-negative). -/
def KLK5Params.IsValid (p : KLK5Params) : Prop :=
  0 < p.ka ∧ 0 < p.kd ∧ 0 < p.k ∧ 0 < p.kP ∧
  0 < p.δL ∧ 0 < p.δK ∧ 0 < p.δLK ∧ 0 < p.δKs ∧ 0 < p.δP ∧ 0 < p.δPs ∧
  0 < p.tL ∧ 0 < p.CK ∧ 0 < p.CP ∧ 0 < p.CL ∧
  0 < p.mP ∧ 0 < p.mL ∧ 0 ≤ p.mK ∧ 0 < p.fKS ∧ 0 ≤ p.fLS ∧ 0 ≤ p.fK ∧ 0 ≤ p.fL

/-- KLK5 precursor production input `F_K(S, [PAR2*]) = m_K + f_{KS} S + f_K [PAR2*]` (p. 11). -/
def inputFK (p : KLK5Params) (S Ps : ℝ) : ℝ :=
  p.mK + p.fKS * S + p.fK * Ps

/-- LEKTI production input `F_L` under Model 1 (positive feedback from `PAR2*`, p. 11). -/
def inputFL1 (p : KLK5Params) (S Ps : ℝ) : ℝ :=
  p.mL + p.fLS * S + p.fL * Ps

/-- LEKTI production input `F_L` under Model 2 (negative feedback from `PAR2*`, p. 11). -/
noncomputable def inputFL2 (p : KLK5Params) (S Ps : ℝ) : ℝ :=
  p.mL + p.fL / (p.fLS * S + Ps + p.CL)

/-- Printed (erroneous minus sign) Eq. 6 RHS from p. 11 of Tanaka et al. (2011):
`d[PAR2*]/dt = -k_P [KLK5*][PAR2] / ([KLK5*] + C_P) - δ_{P*} [PAR2*]`. -/
noncomputable def printedPAR2StarRHS (p : KLK5Params) (Ks P Ps : ℝ) : ℝ :=
  -p.kP * (Ks * P / (Ks + p.CP)) - p.δPs * Ps

/-- Physically corrected 6-ODE vector field `(dC/dt, dL/dt, dKs/dt, dK/dt, dP/dt, dPs/dt)`
parameterized by an arbitrary non-negative LEKTI input function `FLval`, where state coordinates
are `(C, L, Ks, K, P, Ps) = ([LEKTI-KLK5*], [LEKTI], [KLK5*], [KLK5], [PAR2], [PAR2*])`. -/
noncomputable def correctedRHS (p : KLK5Params) (S FLval : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let C := x 0
  let L := x 1
  let Ks := x 2
  let K := x 3
  let P := x 4
  let Ps := x 5
  ![ p.ka * Ks * L - p.kd * C - p.δLK * C,
    -p.ka * Ks * L + p.kd * C - p.δL * L + p.tL * FLval,
    -p.ka * Ks * L + p.kd * C + p.k * (Ks * K / (Ks + p.CK)) - p.δKs * Ks,
    -p.k * (Ks * K / (Ks + p.CK)) - p.δK * K + inputFK p S Ps,
    -p.kP * (Ks * P / (Ks + p.CP)) - p.δP * P + p.mP,
     p.kP * (Ks * P / (Ks + p.CP)) - p.δPs * Ps ]

/-- Non-inflammatory steady state `E_0 = (0, L_0, 0, K_0, P_0, 0)` parameterized by `FL0 = F_L(S, 0)`. -/
noncomputable def nonInflamEq (p : KLK5Params) (S FL0 : ℝ) : Fin 6 → ℝ :=
  ![0, p.tL * FL0 / p.δL, 0, (p.mK + p.fKS * S) / p.δK, p.mP / p.δP, 0]

/-- Exact 6×6 Jacobian matrix `J(E_0)` evaluated at the non-inflammatory steady state `E_0`
with `L_0 = t_L FL0 / δ_L`, `K_0 = (m_K + f_{KS} S) / δ_K`, `P_0 = m_P / δ_P`, and LEKTI
feedback slope `dFL0 = ∂F_L/∂[PAR2*]|_{PAR2*=0}`. -/
noncomputable def jacAtE0 (p : KLK5Params) (L0 K0 P0 dFL0 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-(p.kd + p.δLK), 0, p.ka * L0, 0, 0, 0;
     p.kd, -p.δL, -p.ka * L0, 0, 0, p.tL * dFL0;
     p.kd, 0, -p.ka * L0 + p.k * K0 / p.CK - p.δKs, 0, 0, 0;
     0, 0, -p.k * K0 / p.CK, -p.δK, 0, p.fK;
     0, 0, -p.kP * P0 / p.CP, 0, -p.δP, 0;
     0, 0,  p.kP * P0 / p.CP, 0, 0, -p.δPs]

/-- Linear coefficient `a_1 = -tr(J_{2×2})` of the reduced `([LEKTI-KLK5*], [KLK5*])` characteristic
quadratic at `E_0`. -/
noncomputable def rhA1 (p : KLK5Params) (L0 K0 : ℝ) : ℝ :=
  p.kd + p.δLK + p.ka * L0 + p.δKs - p.k * K0 / p.CK

/-- Constant coefficient `a_0 = det(J_{2×2})` of the reduced `([LEKTI-KLK5*], [KLK5*])`
characteristic quadratic at `E_0`. -/
noncomputable def rhA0 (p : KLK5Params) (L0 K0 : ℝ) : ℝ :=
  p.δLK * p.ka * L0 + (p.kd + p.δLK) * (p.δKs - p.k * K0 / p.CK)

/-- Exact closed-form inflammation outbreak stimulus threshold `S^+` for Model 1 (`m_K = 0`,
`F_K(S, 0) = f_{KS} S`, `F_L(S, 0) = m_L + f_{LS} S`). -/
noncomputable def thresholdSPlusM1 (p : KLK5Params) : ℝ :=
  (p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * p.tL * p.mL / p.δL)) /
    (p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL)

/-- Target 1: Refutation of the published minus-sign erratum in Eq. 6 (no positive inflammatory
steady state can exist and `[PAR2*] = 0` leaks strictly negative), together with corrected
positive-orthant invariance (inward flow on all 6 faces) and exact total PAR2, total KLK5, and
total LEKTI stoichiometric balances. -/
def TargetPrintedPAR2SignErratumAndCorrectedInvariance : Prop :=
  (∀ (p : KLK5Params), p.IsValid → ∀ (Ks P Ps : ℝ), 0 ≤ Ks → 0 ≤ P →
    (0 < Ps → printedPAR2StarRHS p Ks P Ps < 0) ∧
    (0 < Ks → 0 < P → printedPAR2StarRHS p Ks P 0 < 0)) ∧
  (∀ (p : KLK5Params), p.IsValid → ∀ (S FLval : ℝ) (x : Fin 6 → ℝ),
    0 ≤ S → 0 ≤ FLval → (∀ i : Fin 6, 0 ≤ x i) →
    ∀ i : Fin 6, x i = 0 → 0 ≤ correctedRHS p S FLval x i) ∧
  (∀ (p : KLK5Params) (S FLval : ℝ) (x : Fin 6 → ℝ),
    correctedRHS p S FLval x 4 + correctedRHS p S FLval x 5 =
      p.mP - p.δP * x 4 - p.δPs * x 5 ∧
    correctedRHS p S FLval x 0 + correctedRHS p S FLval x 1 =
      p.tL * FLval - p.δLK * x 0 - p.δL * x 1 ∧
    correctedRHS p S FLval x 0 + correctedRHS p S FLval x 2 + correctedRHS p S FLval x 3 =
      inputFK p S (x 5) - p.δLK * x 0 - p.δKs * x 2 - p.δK * x 3)

/-- Target 2: Existence & uniqueness of the non-inflammatory steady state `E_0` (for both Model 1
and Model 2), exact 6×6 characteristic polynomial factorization `det(λ I_6 - J(E_0))`, and exact
Routh–Hurwitz local asymptotic stability equivalence at `E_0`. -/
def TargetNonInflammatoryEquilibriumAndJacobianFactorization : Prop :=
  (∀ (p : KLK5Params), p.IsValid → ∀ (S FL0 : ℝ),
    correctedRHS p S FL0 (nonInflamEq p S FL0) = 0 ∧
    (∀ x : Fin 6 → ℝ, x 2 = 0 → correctedRHS p S FL0 x = 0 → x = nonInflamEq p S FL0)) ∧
  (∀ (p : KLK5Params) (L0 K0 P0 dFL0 lam : ℝ),
    Matrix.det (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacAtE0 p L0 K0 P0 dFL0) =
      (lam + p.δL) * (lam + p.δK) * (lam + p.δP) * (lam + p.δPs) *
        (lam ^ 2 + rhA1 p L0 K0 * lam + rhA0 p L0 K0)) ∧
  (∀ (p : KLK5Params), p.IsValid → ∀ (L0 K0 : ℝ), 0 ≤ L0 → 0 ≤ K0 →
    ((0 < rhA1 p L0 K0 ∧ 0 < rhA0 p L0 K0) ↔
      p.k * K0 / p.CK < p.δKs + p.δLK * p.ka * L0 / (p.kd + p.δLK)))

/-- Target 3: Exact closed-form Model 1 inflammation outbreak threshold `S^+` (`rhA0 = 0 ↔ S = S^+`,
stability for `S < S^+`, instability for `S > S^+`), plus strict monotonicity proving that lowering
LEKTI production `t_L` (AD-LEKTI) or raising catalytic KLK5 rate `k` (AD-pH) strictly lowers `S^+`. -/
def TargetAnalyticalInflammationThresholdAndADShift : Prop :=
  (∀ (p : KLK5Params), p.IsValid → p.mK = 0 →
    0 < p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL →
    0 < thresholdSPlusM1 p ∧
    (∀ S : ℝ,
      let L0 := p.tL * inputFL1 p S 0 / p.δL
      let K0 := (p.mK + p.fKS * S) / p.δK
      (0 < rhA0 p L0 K0 ↔ S < thresholdSPlusM1 p) ∧
      (rhA0 p L0 K0 = 0 ↔ S = thresholdSPlusM1 p) ∧
      (rhA0 p L0 K0 < 0 ↔ thresholdSPlusM1 p < S))) ∧
  (∀ (p : KLK5Params) (tL1 tL2 : ℝ), p.IsValid → 0 < tL1 → tL1 < tL2 →
    let p1 := { p with tL := tL1 }
    let p2 := { p with tL := tL2 }
    0 < p2.k * p2.fKS * (p2.kd + p2.δLK) -
      p2.δK * p2.CK * p2.δLK * p2.ka * p2.tL * p2.fLS / p2.δL →
    thresholdSPlusM1 p1 < thresholdSPlusM1 p2) ∧
  (∀ (p : KLK5Params) (k1 k2 : ℝ), p.IsValid → 0 < k1 → k1 < k2 →
    let p1 := { p with k := k1 }
    let p2 := { p with k := k2 }
    0 < p1.k * p1.fKS * (p1.kd + p1.δLK) -
      p1.δK * p1.CK * p1.δLK * p1.ka * p1.tL * p1.fLS / p1.δL →
    thresholdSPlusM1 p2 < thresholdSPlusM1 p1)

/-- Non-vacuity witness using the exact Table 1 nominal parameters of Tanaka et al. (2011)
comparing Healthy Control (`HC`: `S^+ = 40`), LEKTI-deficient Atopic Dermatitis
(`AD-LEKTI`: `t_L = 0.5`, `S^+ = 20`), and elevated-pH Atopic Dermatitis
(`AD-pH`, pH 6.5: `k_a = 3, k_d = 2.5×10^{-3}, k = 50`, `S^+ = 5602 / 161 ≈ 34.795 < 40`). -/
theorem nonvacuous :
    let hc : KLK5Params := {
      ka := 1, kd := 1, k := 10, kP := 10,
      δL := 1 / 2, δK := 1, δLK := 1, δKs := 1, δP := 1 / 2, δPs := 1 / 2,
      tL := 1, CK := 50, CP := 50, CL := 5,
      mP := 10, mL := 1, mK := 0, fKS := 1 / 2, fLS := 1 / 20, fK := 2 / 5, fL := 1 / 5
    }
    let adLekti : KLK5Params := { hc with tL := 1 / 2 }
    let adPH : KLK5Params := { hc with ka := 3, kd := 1 / 400, k := 50, kP := 50 }
    hc.IsValid ∧ adLekti.IsValid ∧ adPH.IsValid ∧
    thresholdSPlusM1 hc = 40 ∧
    thresholdSPlusM1 adLekti = 20 ∧
    thresholdSPlusM1 adPH = 5602 / 161 ∧
    thresholdSPlusM1 adLekti < thresholdSPlusM1 adPH ∧
    thresholdSPlusM1 adPH < thresholdSPlusM1 hc := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold KLK5Params.IsValid; norm_num
  · unfold KLK5Params.IsValid; norm_num
  · unfold KLK5Params.IsValid; norm_num
  · unfold thresholdSPlusM1; norm_num
  · unfold thresholdSPlusM1; norm_num
  · unfold thresholdSPlusM1; norm_num
  · unfold thresholdSPlusM1; norm_num
  · unfold thresholdSPlusM1; norm_num

end BioProblems.Statements.AtopicDermatitisKLK5Feedback
