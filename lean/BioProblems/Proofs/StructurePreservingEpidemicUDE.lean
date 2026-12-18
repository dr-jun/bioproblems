import BioProblems.Statements.StructurePreservingEpidemicUDE
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Formal Proofs for Structure-Preserving Universal Differential Equations for Epidemic Dynamics

Proves the rank-one R0 spectrum & monotonicity, quantitative trajectory identifiability & sharpness,
neural SEIR backward-bifurcation formula & prevalence corollary, separable SIR Goh-Volterra global
Lyapunov dissipation, rank-one neural-weight sensitivity, and integrating-factor dissipativity for
Alsammani & Martcheva (2026), *arXiv:2611.23291*.
-/

namespace BioProblems.StructurePreservingEpidemicUDE

/-- Solution 1a (Theorem `thm:R0closed`): Rank-one next-generation spectral identities:
    K * (zStar * w) = R0 * (zStar * w) and K^2 = R0 * K. -/
theorem solution_rank_one_R0_spectrum {m : ℕ} (zStar : ℝ) (w beta : Fin m → ℝ)
    (Vinv : Matrix (Fin m) (Fin m) ℝ) :
    let K := nextGenK zStar w beta Vinv
    let R0 := closedR0 zStar w beta Vinv
    let a : Fin m → ℝ := fun i => zStar * w i
    (K.mulVec a = fun i => R0 * a i) ∧
    (K * K = R0 • K) := by
  dsimp only
  have hswap : ∑ j : Fin m, (∑ k : Fin m, beta k * Vinv k j) * (zStar * w j) =
      zStar * ∑ k : Fin m, beta k * ∑ j : Fin m, Vinv k j * w j := by
    calc ∑ j : Fin m, (∑ k : Fin m, beta k * Vinv k j) * (zStar * w j)
        = ∑ j : Fin m, ∑ k : Fin m, beta k * Vinv k j * (zStar * w j) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ k : Fin m, ∑ j : Fin m, beta k * Vinv k j * (zStar * w j) := Finset.sum_comm
      _ = ∑ k : Fin m, zStar * (beta k * ∑ j : Fin m, Vinv k j * w j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = zStar * ∑ k : Fin m, beta k * ∑ j : Fin m, Vinv k j * w j := by
            rw [← Finset.mul_sum]
  constructor
  · ext i
    simp only [nextGenK, closedR0, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hpull : ∑ j : Fin m, zStar * w i * (∑ k : Fin m, beta k * Vinv k j) * (zStar * w j) =
        (zStar * w i) * ∑ j : Fin m, (∑ k : Fin m, beta k * Vinv k j) * (zStar * w j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hswap]
    ring
  · ext i j
    simp only [nextGenK, closedR0, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, dotProduct, Matrix.mulVec]
    have hpull : ∑ l : Fin m,
        zStar * w i * (∑ k : Fin m, beta k * Vinv k l) *
          (zStar * w l * ∑ k : Fin m, beta k * Vinv k j) =
        (zStar * w i * ∑ k : Fin m, beta k * Vinv k j) *
          ∑ l : Fin m, (∑ k : Fin m, beta k * Vinv k l) * (zStar * w l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hpull, hswap]
    ring

/-- Solution 1b (Theorem `thm:R0bounds` & Eq. `eq:R0lip`):
    Monotone sandwich bounds and l_inf Lipschitz continuity of closedR0 when zStar >= 0 and Vinv * w >= 0. -/
theorem solution_R0_monotone_and_lipschitz {m : ℕ} (zStar : ℝ) (hz : 0 ≤ zStar)
    (w beta1 beta2 : Fin m → ℝ) (Vinv : Matrix (Fin m) (Fin m) ℝ)
    (hVw : ∀ i, 0 ≤ (Vinv.mulVec w) i) :
    ((∀ i, beta1 i ≤ beta2 i) → closedR0 zStar w beta1 Vinv ≤ closedR0 zStar w beta2 Vinv) ∧
    (∀ eps : ℝ, (∀ i, |beta1 i - beta2 i| ≤ eps) →
      |closedR0 zStar w beta1 Vinv - closedR0 zStar w beta2 Vinv| ≤
        zStar * (∑ i : Fin m, (Vinv.mulVec w) i) * eps) := by
  constructor
  · intro hle
    simp only [closedR0, dotProduct]
    apply mul_le_mul_of_nonneg_left _ hz
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (hVw i)
  · intro eps heps
    simp only [closedR0, dotProduct]
    have hdiff : zStar * ∑ i : Fin m, beta1 i * Vinv.mulVec w i -
        zStar * ∑ i : Fin m, beta2 i * Vinv.mulVec w i =
        zStar * ∑ i : Fin m, (beta1 i - beta2 i) * Vinv.mulVec w i := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff, abs_mul, abs_of_nonneg hz]
    have hsum : |∑ i : Fin m, (beta1 i - beta2 i) * Vinv.mulVec w i| ≤
        (∑ i : Fin m, Vinv.mulVec w i) * eps := by
      calc |∑ i : Fin m, (beta1 i - beta2 i) * Vinv.mulVec w i|
          ≤ ∑ i : Fin m, |(beta1 i - beta2 i) * Vinv.mulVec w i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |beta1 i - beta2 i| * Vinv.mulVec w i := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [abs_mul, abs_of_nonneg (hVw i)]
        _ ≤ ∑ i : Fin m, eps * Vinv.mulVec w i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (heps i) (hVw i)
        _ = (∑ i : Fin m, Vinv.mulVec w i) * eps := by
            rw [← Finset.mul_sum]; ring
    calc zStar * |∑ i : Fin m, (beta1 i - beta2 i) * Vinv.mulVec w i|
        ≤ zStar * ((∑ i : Fin m, Vinv.mulVec w i) * eps) :=
          mul_le_mul_of_nonneg_left hsum hz
      _ = zStar * (∑ i : Fin m, Vinv.mulVec w i) * eps := by ring

/-- Solution 2 (Theorem `thm:quantid`):
    Quantitative identifiability from trajectory data and exact sharpness lower bound.
    (1) If two L_beta-Lipschitz closures agree within eps at a data point x_flat at distance <= d from E0,
        then |R0(beta1) - R0(beta2)| <= zStar * (1^T Vinv w) * (eps + 2 L_beta d).
    (2) Sharpness: for any beta1(E0) in [0, Gbar]^m,
        |R0(beta1) - R0(0)| + |R0(beta1) - R0(Gbar 1)| = Gbar * zStar * (1^T Vinv w),
        so at least one of beta_circ in {0, Gbar 1} incurs error >= (1/2) Gbar zStar (1^T Vinv w),
        forcing L_beta * d >= Gbar / 4 whenever eps = 0 and zStar * (1^T Vinv w) > 0. -/
theorem solution_quantitative_identifiability_and_sharpness {m : ℕ}
    (zStar : ℝ) (hz : 0 ≤ zStar) (w : Fin m → ℝ) (Vinv : Matrix (Fin m) (Fin m) ℝ)
    (hVw : ∀ i, 0 ≤ (Vinv.mulVec w) i)
    (b1_E0 b2_E0 b1_xf b2_xf : Fin m → ℝ) (eps L_beta d : ℝ)
    (hL1 : ∀ i, |b1_E0 i - b1_xf i| ≤ L_beta * d)
    (hL2 : ∀ i, |b2_E0 i - b2_xf i| ≤ L_beta * d)
    (heps : ∀ i, |b1_xf i - b2_xf i| ≤ eps)
    (Gbar : ℝ) (hGbar_lo : ∀ i, 0 ≤ b1_E0 i) (hGbar_hi : ∀ i, b1_E0 i ≤ Gbar) :
    let C := zStar * ∑ i : Fin m, (Vinv.mulVec w) i
    |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w b2_E0 Vinv| ≤ C * (eps + 2 * L_beta * d) ∧
    (|closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => 0) Vinv| +
     |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => Gbar) Vinv| = Gbar * C) ∧
    (Gbar * C / 2 ≤ max
      |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => 0) Vinv|
      |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => Gbar) Vinv|) := by
  dsimp only
  have htri : ∀ i, |b1_E0 i - b2_E0 i| ≤ eps + 2 * L_beta * d := by
    intro i
    have hsplit : b1_E0 i - b2_E0 i =
        (b1_E0 i - b1_xf i) + (b1_xf i - b2_xf i) + (b2_xf i - b2_E0 i) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((b1_E0 i - b1_xf i) + (b1_xf i - b2_xf i)) (b2_xf i - b2_E0 i)
    have h2 := abs_add_le (b1_E0 i - b1_xf i) (b1_xf i - b2_xf i)
    have h3 : |b2_xf i - b2_E0 i| = |b2_E0 i - b2_xf i| := abs_sub_comm _ _
    linarith [hL1 i, hL2 i, heps i]
  have hupper := (solution_R0_monotone_and_lipschitz zStar hz w b1_E0 b2_E0 Vinv hVw).2
    (eps + 2 * L_beta * d) htri
  have hR0_zero : closedR0 zStar w (fun _ => 0) Vinv = 0 := by
    simp [closedR0, dotProduct]
  have hR0_G : closedR0 zStar w (fun _ => Gbar) Vinv = Gbar * (zStar * ∑ i : Fin m, Vinv.mulVec w i) := by
    simp only [closedR0, dotProduct]
    rw [← Finset.mul_sum]
    ring
  have hR0_lo : 0 ≤ closedR0 zStar w b1_E0 Vinv := by
    rw [← hR0_zero]
    exact (solution_R0_monotone_and_lipschitz zStar hz w (fun _ => 0) b1_E0 Vinv hVw).1 hGbar_lo
  have hR0_hi : closedR0 zStar w b1_E0 Vinv ≤ closedR0 zStar w (fun _ => Gbar) Vinv :=
    (solution_R0_monotone_and_lipschitz zStar hz w b1_E0 (fun _ => Gbar) Vinv hVw).1 hGbar_hi
  have hsum_exact :
      |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => 0) Vinv| +
      |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => Gbar) Vinv| =
      Gbar * (zStar * ∑ i : Fin m, Vinv.mulVec w i) := by
    rw [hR0_zero, sub_zero, abs_of_nonneg hR0_lo, abs_of_nonpos (sub_nonpos.mpr hR0_hi), hR0_G]
    ring
  refine ⟨hupper, hsum_exact, ?_⟩
  have hle1 : |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => 0) Vinv| ≤
      max |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => 0) Vinv|
          |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => Gbar) Vinv| := le_max_left _ _
  have hle2 : |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => Gbar) Vinv| ≤
      max |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => 0) Vinv|
          |closedR0 zStar w b1_E0 Vinv - closedR0 zStar w (fun _ => Gbar) Vinv| := le_max_right _ _
  linarith

/-- Solution 3 (Theorem `thm:backward` & Corollary `cor:backprev`):
    Complete verification of the 4D Neural SEIR UDE center-manifold backward bifurcation:
    (1) seirRightNull and seirLeftNull are exact right/left null vectors of seirJacDFE;
    (2) dotProduct v w = (delt + gam + 2 mu + sig) / (mu + sig) > 0;
    (3) ccsCoeffB = Lam * b0 * sig / (mu * (mu + sig)) > 0;
    (4) ccsCoeffA = paperCoeffA identically;
    (5) Prevalence-only corollary (`bS = bE = bR = 0`): paperCoeffA > 0 iff
        bI / b0 > (mu + sig) * (mu + gam + delt) / (sig * Lam);
    (6) Constant transmission (`bS = bE = bI = bR = 0`): paperCoeffA < 0 (always forward). -/
theorem solution_neural_seir_backward_bifurcation (P : NeuralSEIRParams) (bS bE bI bR : ℝ) :
    (seirJacDFE P).mulVec (seirRightNull P) = 0 ∧
    (seirJacDFE P).transpose.mulVec (seirLeftNull P) = 0 ∧
    dotProduct (seirLeftNull P) (seirRightNull P) =
      (P.delt + P.gam + 2 * P.mu + P.sig) / (P.mu + P.sig) ∧
    0 < dotProduct (seirLeftNull P) (seirRightNull P) ∧
    ccsCoeffB P = P.Lam * P.b0 * P.sig / (P.mu * (P.mu + P.sig)) ∧
    0 < ccsCoeffB P ∧
    ccsCoeffA P bS bE bI bR = paperCoeffA P bS bE bI bR ∧
    (paperCoeffA P 0 0 bI 0 > 0 ↔
      bI / P.b0 > (P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.Lam)) ∧
    paperCoeffA P 0 0 0 0 < 0 := by
  have hLam : P.Lam ≠ 0 := ne_of_gt P.hLam
  have hmu : P.mu ≠ 0 := ne_of_gt P.hmu
  have hsig : P.sig ≠ 0 := ne_of_gt P.hsig
  have hb0 : P.b0 ≠ 0 := ne_of_gt P.hb0
  have hms : P.mu + P.sig ≠ 0 := by linarith [P.hmu, P.hsig]
  have hmgd_pos : 0 < P.mu + P.gam + P.delt := by linarith [P.hmu, P.hgam, P.hdelt]
  have hms_pos : 0 < P.mu + P.sig := by linarith [P.hmu, P.hsig]
  have hvw : dotProduct (seirLeftNull P) (seirRightNull P) =
      (P.delt + P.gam + 2 * P.mu + P.sig) / (P.mu + P.sig) := by
    simp [seirLeftNull, seirRightNull, dotProduct, Fin.sum_univ_four]
    field_simp [hsig, hms]
    ring
  have hb_eq : ccsCoeffB P = P.Lam * P.b0 * P.sig / (P.mu * (P.mu + P.sig)) := by
    simp [ccsCoeffB, seirLeftNull, seirRightNull]
    field_simp [hmu, hms]
  have hLam_pos : 0 < P.Lam := P.hLam
  have hmu_pos : 0 < P.mu := P.hmu
  have hsig_pos : 0 < P.sig := P.hsig
  have hb0_pos : 0 < P.b0 := P.hb0
  have hks_pos : 0 < kappaStar P := by
    simp only [kappaStar]
    have hnum : 0 < P.mu * (P.mu + P.sig) * (P.mu + P.gam + P.delt) := by positivity
    have hden : 0 < P.sig * P.b0 * P.Lam := by positivity
    exact div_pos hnum hden
  refine ⟨?_, ?_, hvw, ?_, hb_eq, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [seirJacDFE, seirRightNull, kappaStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      (field_simp [hLam, hmu, hsig, hb0, hms]; ring)
  · ext i
    fin_cases i <;>
      simp [seirJacDFE, seirLeftNull, kappaStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      (field_simp [hLam, hmu, hsig, hb0, hms]; ring)
  · rw [hvw]
    have hnum : 0 < P.delt + P.gam + 2 * P.mu + P.sig := by
      linarith [P.hdelt, P.hgam, P.hmu, P.hsig]
    exact div_pos hnum hms_pos
  · rw [hb_eq]
    have hnum : 0 < P.Lam * P.b0 * P.sig := by positivity
    have hden : 0 < P.mu * (P.mu + P.sig) := by positivity
    exact div_pos hnum hden
  · simp [ccsCoeffA, paperCoeffA, seirRightNull, seirLeftNull, kappaStar]
    field_simp [hLam, hmu, hsig, hb0, hms]
    ring
  · simp only [paperCoeffA, kappaStar]
    have hpref : 0 < 2 * (P.sig / (P.mu + P.sig)) * (P.Lam / P.mu) *
        (P.mu * (P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.b0 * P.Lam)) := by
      have h1 : 0 < P.sig / (P.mu + P.sig) := div_pos P.hsig hms_pos
      have h2 : 0 < P.Lam / P.mu := div_pos P.hLam P.hmu
      positivity
    have hsimp : P.mu * (P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.b0 * P.Lam) *
        P.b0 / P.mu * (P.b0 + P.Lam / P.mu * 0) =
        P.b0 * ((P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.Lam)) := by
      field_simp [hLam, hmu, hsig, hb0]
      ring
    have hrew : (bI + P.gam / P.mu * 0 +
        P.Lam / P.mu * P.b0 *
          (P.mu * (P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.b0 * P.Lam)) /
          (P.mu + P.sig) * 0 -
        P.mu * (P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.b0 * P.Lam) *
          P.b0 / P.mu * (P.b0 + P.Lam / P.mu * 0)) =
        bI - P.b0 * ((P.mu + P.sig) * (P.mu + P.gam + P.delt) / (P.sig * P.Lam)) := by
      rw [← hsimp]; ring
    rw [hrew, gt_iff_lt, mul_pos_iff_of_pos_left hpref, sub_pos, gt_iff_lt, lt_div_iff₀ P.hb0]
    constructor <;> intro h <;> linarith
  · simp only [paperCoeffA]
    have hpref : 0 < 2 * (P.sig / (P.mu + P.sig)) * (P.Lam / P.mu) * kappaStar P := by
      have h1 : 0 < P.sig / (P.mu + P.sig) := div_pos P.hsig hms_pos
      have h2 : 0 < P.Lam / P.mu := div_pos P.hLam P.hmu
      positivity
    have hneg : 0 + P.gam / P.mu * 0 + P.Lam / P.mu * P.b0 * kappaStar P / (P.mu + P.sig) * 0 -
        kappaStar P * P.b0 / P.mu * (P.b0 + P.Lam / P.mu * 0) < 0 := by
      have hpos : 0 < kappaStar P * P.b0 / P.mu * P.b0 := by
        have h1 : 0 < kappaStar P * P.b0 / P.mu := div_pos (mul_pos hks_pos P.hb0) P.hmu
        exact mul_pos h1 P.hb0
      linarith
    nlinarith

/-- Helper: 3-variable AM-GM inequality x + y + z >= 3 whenever x, y, z > 0 and x * y * z = 1. -/
private lemma amgm_three_unit {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x * y * z = 1) : 3 ≤ x + y + z := by
  -- Use cube-root substitution via Real.rpow: a^3 + b^3 + c^3 - 3 a b c
  -- = (1/2) (a + b + c) ((a - b)^2 + (b - c)^2 + (c - a)^2) >= 0!
  set a := x ^ ((1 : ℝ) / 3)
  set b := y ^ ((1 : ℝ) / 3)
  set c := z ^ ((1 : ℝ) / 3)
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hb : 0 < b := Real.rpow_pos_of_pos hy _
  have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have ha3 : a ^ 3 = x := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  have hb3 : b ^ 3 = y := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul (le_of_lt hy)]
    norm_num
  have hc3 : c ^ 3 = z := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul (le_of_lt hz)]
    norm_num
  have habc3 : (a * b * c) ^ 3 = 1 := by
    calc (a * b * c) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 := by ring
      _ = x * y * z := by rw [ha3, hb3, hc3]
      _ = 1 := hprod
  have habc : a * b * c = 1 := by
    have hpos : 0 < a * b * c := by positivity
    nlinarith [sq_nonneg (a * b * c - 1), habc3]
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
  rw [ha3, hb3, hc3, habc] at hid
  have hrhs : 0 ≤ (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    positivity
  linarith

/-- Solution 4 (Theorem `thm:GASEE` — Separable Neural SIR UDE Global Lyapunov Dissipation):
    Proves the exact Goh-Volterra Lyapunov derivative decomposition and shows W'(S, I) <= 0
    everywhere in (0, inf)^2 whenever h(I) satisfies the classical Korobeinikov monotonicity
    condition (h/h* - 1)(h/h* - I/I*) <= 0 (i.e., h increasing and h(I)/I non-increasing). -/
theorem solution_separable_sir_lyapunov_dissipation
    (mu S Sstar I Istar h hstar : ℝ)
    (hmu : 0 < mu) (hS : 0 < S) (hSs : 0 < Sstar)
    (hI : 0 < I) (hIs : 0 < Istar) (hh : 0 < h) (hhs : 0 < hstar)
    (hmono : (h / hstar - 1) * (h / hstar - I / Istar) ≤ 0) :
    let s := S / Sstar
    let ι := I / Istar
    let ζ := h / hstar
    sirLyapunovDeriv mu S Sstar I Istar h hstar =
      -mu * (S - Sstar) ^ 2 / S +
      Sstar * hstar * ((3 - 1 / s - ι / ζ - s * ζ / ι) + (ζ - 1) * (ζ - ι) / ζ) ∧
    sirLyapunovDeriv mu S Sstar I Istar h hstar ≤ 0 := by
  dsimp only
  have hSne : S ≠ 0 := ne_of_gt hS
  have hSsne : Sstar ≠ 0 := ne_of_gt hSs
  have hIne : I ≠ 0 := ne_of_gt hI
  have hIsne : Istar ≠ 0 := ne_of_gt hIs
  have hhne : h ≠ 0 := ne_of_gt hh
  have hhsne : hstar ≠ 0 := ne_of_gt hhs
  set s := S / Sstar
  set ι := I / Istar
  set ζ := h / hstar
  have hs_pos : 0 < s := div_pos hS hSs
  have hι_pos : 0 < ι := div_pos hI hIs
  have hζ_pos : 0 < ζ := div_pos hh hhs
  have hdecomp : sirLyapunovDeriv mu S Sstar I Istar h hstar =
      -mu * (S - Sstar) ^ 2 / S +
      Sstar * hstar * ((3 - 1 / s - ι / ζ - s * ζ / ι) + (ζ - 1) * (ζ - ι) / ζ) := by
    simp only [sirLyapunovDeriv, s, ι, ζ]
    field_simp [hSne, hSsne, hIne, hIsne, hhne, hhsne]
    ring
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp]
  have hterm1 : -mu * (S - Sstar) ^ 2 / S ≤ 0 := by
    have hnn : 0 ≤ mu * (S - Sstar) ^ 2 / S := by positivity
    have heq : -mu * (S - Sstar) ^ 2 / S = -(mu * (S - Sstar) ^ 2 / S) := by ring
    linarith
  have hamgm : 3 - 1 / s - ι / ζ - s * ζ / ι ≤ 0 := by
    have hprod : (1 / s) * (ι / ζ) * (s * ζ / ι) = 1 := by
      field_simp [ne_of_gt hs_pos, ne_of_gt hι_pos, ne_of_gt hζ_pos]
    have h3 := amgm_three_unit (div_pos one_pos hs_pos) (div_pos hι_pos hζ_pos)
      (div_pos (mul_pos hs_pos hζ_pos) hι_pos) hprod
    linarith
  have hterm3 : (ζ - 1) * (ζ - ι) / ζ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hmono (le_of_lt hζ_pos)
  have hbrack : (3 - 1 / s - ι / ζ - s * ζ / ι) + (ζ - 1) * (ζ - ι) / ζ ≤ 0 := by linarith
  have hsh_pos : 0 < Sstar * hstar := mul_pos hSs hhs
  have hterm2 : Sstar * hstar * ((3 - 1 / s - ι / ζ - s * ζ / ι) + (ζ - 1) * (ζ - ι) / ζ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hsh_pos) hbrack
  linarith

/-- Solution 5 (Proposition `prop:neuralsens` — Rank-One Perron Weight Sensitivity):
    With right eigenvector omega = zStar * w and left eigenvector upsilon = Vinv^T * beta,
    proves the exact rank-one sensitivity quotient identity:
      (upsilon^T * dK * omega) / (upsilon^T * omega)
        = zStar * dbeta^T * Vinv * w - zStar * beta^T * Vinv * dV * Vinv * w
    whenever R0 = closedR0 zStar w beta Vinv != 0. -/
theorem solution_neural_sensitivity_rank_one {m : ℕ}
    (zStar : ℝ) (w beta dbeta : Fin m → ℝ)
    (Vinv dV : Matrix (Fin m) (Fin m) ℝ)
    (hR0 : closedR0 zStar w beta Vinv ≠ 0) :
    let omega : Fin m → ℝ := fun i => zStar * w i
    let upsilon : Fin m → ℝ := Vinv.transpose.mulVec beta
    let dF : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => zStar * w i * dbeta j
    let F : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => zStar * w i * beta j
    let dK : Matrix (Fin m) (Fin m) ℝ := dF * Vinv - F * Vinv * dV * Vinv
    dotProduct upsilon (dK.mulVec omega) / dotProduct upsilon omega =
      zStar * dotProduct dbeta (Vinv.mulVec w) -
      zStar * dotProduct beta (Vinv.mulVec (dV.mulVec (Vinv.mulVec w))) := by
  dsimp only
  -- Prove dotProduct upsilon omega = closedR0 zStar w beta Vinv
  have huv : dotProduct (Vinv.transpose.mulVec beta) (fun i => zStar * w i) =
      closedR0 zStar w beta Vinv := by
    simp only [closedR0, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ i : Fin m, (∑ k : Fin m, Vinv k i * beta k) * (zStar * w i)
        = ∑ i : Fin m, ∑ k : Fin m, Vinv k i * beta k * (zStar * w i) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ k : Fin m, ∑ i : Fin m, Vinv k i * beta k * (zStar * w i) := Finset.sum_comm
      _ = zStar * ∑ k : Fin m, beta k * ∑ i : Fin m, Vinv k i * w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  -- Evaluate numerator = R0 * (zStar * dbeta^T Vinv w - zStar * beta^T Vinv dV Vinv w)
  have hnum :
      dotProduct (Vinv.transpose.mulVec beta)
        (((Matrix.of fun i j => zStar * w i * dbeta j) * Vinv -
          (Matrix.of fun i j => zStar * w i * beta j) * Vinv * dV * Vinv).mulVec
          (fun i => zStar * w i)) =
      closedR0 zStar w beta Vinv *
        (zStar * dotProduct dbeta (Vinv.mulVec w) -
         zStar * dotProduct beta (Vinv.mulVec (dV.mulVec (Vinv.mulVec w)))) := by
    have hsplit : ∀ (A B : Matrix (Fin m) (Fin m) ℝ) (v u : Fin m → ℝ),
        dotProduct u ((A - B).mulVec v) = dotProduct u (A.mulVec v) - dotProduct u (B.mulVec v) := by
      intro A B v u
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsplit]
    -- Helper for rank-one action: (of fun i j => zStar * w i * v j).mulVec u = (dotProduct v u) • omega
    have hrank1 : ∀ (v u : Fin m → ℝ),
        dotProduct (Vinv.transpose.mulVec beta)
          ((Matrix.of fun i j => zStar * w i * v j).mulVec u) =
        closedR0 zStar w beta Vinv * dotProduct v u := by
      intro v u
      have hvec : (Matrix.of fun i j => zStar * w i * v j).mulVec u =
          fun i => (dotProduct v u) * (zStar * w i) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvec]
      have hpull : dotProduct (Vinv.transpose.mulVec beta) (fun i => dotProduct v u * (zStar * w i)) =
          dotProduct v u * dotProduct (Vinv.transpose.mulVec beta) (fun i => zStar * w i) := by
        simp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, huv]
      ring
    -- Helper: Vinv.mulVec (fun i => zStar * w i) = fun i => zStar * (Vinv.mulVec w i)
    have hVscale : Vinv.mulVec (fun i => zStar * w i) = fun i => zStar * (Vinv.mulVec w i) := by
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Term 1: upsilon^T * (dF * Vinv) * omega = R0 * (zStar * dbeta^T Vinv w)
    have ht1 : dotProduct (Vinv.transpose.mulVec beta)
        (((Matrix.of fun i j => zStar * w i * dbeta j) * Vinv).mulVec (fun i => zStar * w i)) =
        closedR0 zStar w beta Vinv * (zStar * dotProduct dbeta (Vinv.mulVec w)) := by
      rw [← Matrix.mulVec_mulVec, hrank1, hVscale]
      congr 1
      simp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    -- Term 2: upsilon^T * (F * Vinv * dV * Vinv) * omega = R0 * (zStar * beta^T Vinv dV Vinv w)
    have ht2 : dotProduct (Vinv.transpose.mulVec beta)
        (((Matrix.of fun i j => zStar * w i * beta j) * Vinv * dV * Vinv).mulVec (fun i => zStar * w i)) =
        closedR0 zStar w beta Vinv * (zStar * dotProduct beta (Vinv.mulVec (dV.mulVec (Vinv.mulVec w)))) := by
      have hassoc : (Matrix.of fun i j => zStar * w i * beta j) * Vinv * dV * Vinv =
          (Matrix.of fun i j => zStar * w i * beta j) * (Vinv * (dV * Vinv)) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, ← Matrix.mulVec_mulVec, hrank1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVscale]
      have hdVscale : dV.mulVec (fun i => zStar * Vinv.mulVec w i) =
          fun i => zStar * dV.mulVec (Vinv.mulVec w) i := by
        ext i; simp only [Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hV2scale : Vinv.mulVec (fun i => zStar * dV.mulVec (Vinv.mulVec w) i) =
          fun i => zStar * Vinv.mulVec (dV.mulVec (Vinv.mulVec w)) i := by
        ext i; simp only [Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdVscale, hV2scale]
      congr 1
      simp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [ht1, ht2]
    ring
  rw [huv, hnum]
  field_simp [hR0]

/-- Solution 6 (Theorem `thm:region` — Dissipativity and Invariant Region):
    If N : R -> R has derivative N'(t) <= Lam - mu * N(t) on [0, t] (with mu > 0),
    then the integrating-factor function g(s) = exp(mu * s) * (N(s) - Lam / mu) has
    g'(s) <= 0 everywhere, implying N(t) <= N(0) * exp(-mu * t) + (Lam / mu) * (1 - exp(-mu * t))
    and forward invariance of {N <= Lam / mu}. -/
theorem solution_dissipativity_bound (N : ℝ → ℝ) (N' : ℝ → ℝ) (Lam mu t : ℝ)
    (hmu : 0 < mu) (ht : 0 ≤ t)
    (hderiv : ∀ s, HasDerivAt N (N' s) s)
    (hineq : ∀ s, N' s ≤ Lam - mu * N s) :
    N t ≤ N 0 * Real.exp (-mu * t) + (Lam / mu) * (1 - Real.exp (-mu * t)) ∧
    (N 0 ≤ Lam / mu → N t ≤ Lam / mu) := by
  let g : ℝ → ℝ := fun s => Real.exp (mu * s) * (N s - Lam / mu)
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (mu * s) * (N' s + mu * N s - Lam)) s := by
    intro s
    have he : HasDerivAt (fun x : ℝ => Real.exp (mu * x)) (Real.exp (mu * s) * mu) s := by
      have hl : HasDerivAt (fun x : ℝ => mu * x) mu s := by
        simpa using (hasDerivAt_id s).const_mul mu
      exact hl.exp
    have hsub : HasDerivAt (fun x : ℝ => N x - Lam / mu) (N' s) s :=
      (hderiv s).sub_const (Lam / mu)
    have hmul : HasDerivAt (fun x : ℝ => Real.exp (mu * x) * (N x - Lam / mu))
        ((Real.exp (mu * s) * mu) * (N s - Lam / mu) + Real.exp (mu * s) * N' s) s :=
      he.mul hsub
    convert hmul using 1
    field_simp [ne_of_gt hmu]
    ring
  have hgt : g t ≤ g 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hlt
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c).deriv] at hc
      have hderiv_le : Real.exp (mu * c) * (N' c + mu * N c - Lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith [hineq c])
      have hslope_le : (g t - g 0) / (t - 0) ≤ 0 := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hslope_le (le_of_lt hlt)
      have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by
        have htne : t ≠ 0 := ne_of_gt hlt
        field_simp [htne]
        ring
      linarith
  have hbound : N t ≤ N 0 * Real.exp (-mu * t) + (Lam / mu) * (1 - Real.exp (-mu * t)) := by
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
    have hexp_pos : 0 < Real.exp (-mu * t) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_left hgt (le_of_lt hexp_pos)
    have hcancel : Real.exp (-mu * t) * (Real.exp (mu * t) * (N t - Lam / mu)) = N t - Lam / mu := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -mu * t + mu * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hm
    linarith
  refine ⟨hbound, ?_⟩
  intro hN0
  have hexp_pos : 0 < Real.exp (-mu * t) := Real.exp_pos _
  nlinarith

end BioProblems.StructurePreservingEpidemicUDE
