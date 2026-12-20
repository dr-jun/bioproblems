import BioProblems.Statements.PsoriasisMSCControl

/-!
# Verified Proofs for Psoriasis Mesenchymal Stem Cell Control

Machine-checked Lean 4 proofs of:
1. Exact positive invariance and inward boundary flow on `Γ` (`solution_invariant_box`).
2. Strict monotone keratinocyte plaque-cap suppression by MSC floor (`solution_msc_keratinocyte_suppression`).
3. Exact closed-form geometric recurrence and periodic ceiling for impulsive MSC dosing
   (`solution_impulsive_msc_periodic_ceiling`).
-/

namespace BioProblems.Proofs.PsoriasisMSCControl

open BioProblems.Statements.PsoriasisMSCControl

private lemma capB1_pos (p : PsoriasisParams) : 0 < capB1 p := by
  unfold capB1
  have h1 : 0 < p.alphaT / p.muT := div_pos p.h_alphaT p.h_muT
  have h2 : 0 < p.eta * p.Tmax / (4 * p.muT) :=
    div_pos (mul_pos p.h_eta p.h_Tmax) (by linarith [p.h_muT])
  linarith

private lemma capB2_pos (p : PsoriasisParams) : 0 < capB2 p := by
  unfold capB2
  exact div_pos p.h_alphaD p.h_muD

private lemma capB4_pos (p : PsoriasisParams) : 0 < capB4 p := by
  unfold capB4
  exact div_pos p.h_alphaSM p.h_muSM

private lemma logistic_upper (eta Tmax T : ℝ) (h_eta : 0 < eta) (h_Tmax : 0 < Tmax) :
    eta * T * (1 - T / Tmax) ≤ eta * Tmax / 4 := by
  have hT_ne : Tmax ≠ 0 := ne_of_gt h_Tmax
  have hsq : 0 ≤ eta / Tmax * (T - Tmax / 2) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos h_eta h_Tmax)) (sq_nonneg _)
  have hident : eta * Tmax / 4 - eta * T * (1 - T / Tmax) = eta / Tmax * (T - Tmax / 2) ^ 2 := by
    field_simp [hT_ne]
    ring
  linarith

theorem solution_invariant_box : TargetInvariantBox := by
  intro p T D K SM Smin hT0 hTB1 hD0 hDB2 hK0 _hKB3 hSmin0 hSminSM
  have hSM0 : 0 ≤ SM := le_trans hSmin0 hSminSM
  have hB1 : 0 < capB1 p := capB1_pos p
  have hB2 : 0 < capB2 p := capB2_pos p
  have hg1_SM : 0 < 1 + p.gamma1 * SM := by nlinarith [p.h_gamma1, hSM0]
  have hg2_SM : 0 < 1 + p.gamma2 * SM := by nlinarith [p.h_gamma2, hSM0]
  have hg1_min : 0 < 1 + p.gamma1 * Smin := by nlinarith [p.h_gamma1, hSmin0]
  have hg2_min : 0 < 1 + p.gamma2 * Smin := by nlinarith [p.h_gamma2, hSmin0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dT
    simp [p.h_alphaT]
  · unfold dT
    have hlog : p.eta * capB1 p * (1 - capB1 p / p.Tmax) ≤ p.eta * p.Tmax / 4 :=
      logistic_upper p.eta p.Tmax (capB1 p) p.h_eta p.h_Tmax
    have hkill1 : 0 ≤ p.beta1 * capB1 p * D / (1 + p.gamma1 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta1) (le_of_lt hB1)) hD0) (le_of_lt hg1_SM)
    have hkill2 : 0 ≤ p.xi * capB1 p * K :=
      mul_nonneg (mul_nonneg (le_of_lt p.h_xi) (le_of_lt hB1)) hK0
    have hmuB1 : p.muT * capB1 p = p.alphaT + p.eta * p.Tmax / 4 := by
      unfold capB1
      have hmu_ne : p.muT ≠ 0 := ne_of_gt p.h_muT
      field_simp [hmu_ne]
    linarith
  · unfold dD
    simp [p.h_alphaD]
  · unfold dD
    have hkill : 0 ≤ p.beta2 * T * capB2 p / (1 + p.gamma2 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta2) hT0) (le_of_lt hB2)) (le_of_lt hg2_SM)
    have hmuB2 : p.muD * capB2 p = p.alphaD := by
      unfold capB2
      exact mul_div_cancel₀ p.alphaD (ne_of_gt p.h_muD)
    linarith
  · unfold dK
    have ht1 : 0 ≤ p.beta1 * T * D / (1 + p.gamma1 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta1) hT0) hD0) (le_of_lt hg1_SM)
    have ht2 : 0 ≤ p.beta2 * T * D / (1 + p.gamma2 * SM) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt p.h_beta2) hT0) hD0) (le_of_lt hg2_SM)
    linarith [p.h_alphaK]
  · unfold dK
    have hTD : T * D ≤ capB1 p * capB2 p := mul_le_mul hTB1 hDB2 hD0 (le_of_lt hB1)
    have hden1 : 1 + p.gamma1 * Smin ≤ 1 + p.gamma1 * SM := by nlinarith [p.h_gamma1, hSminSM]
    have hden2 : 1 + p.gamma2 * Smin ≤ 1 + p.gamma2 * SM := by nlinarith [p.h_gamma2, hSminSM]
    have ht1 : p.beta1 * T * D / (1 + p.gamma1 * SM) ≤
        p.beta1 * capB1 p * capB2 p / (1 + p.gamma1 * Smin) := by
      calc p.beta1 * T * D / (1 + p.gamma1 * SM)
          ≤ p.beta1 * T * D / (1 + p.gamma1 * Smin) := by
            exact div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (le_of_lt p.h_beta1) hT0) hD0) hg1_min hden1
        _ ≤ p.beta1 * capB1 p * capB2 p / (1 + p.gamma1 * Smin) := by
            have : p.beta1 * T * D ≤ p.beta1 * capB1 p * capB2 p := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hTD (le_of_lt p.h_beta1)
            exact div_le_div_of_nonneg_right this (le_of_lt hg1_min)
    have ht2 : p.beta2 * T * D / (1 + p.gamma2 * SM) ≤
        p.beta2 * capB1 p * capB2 p / (1 + p.gamma2 * Smin) := by
      calc p.beta2 * T * D / (1 + p.gamma2 * SM)
          ≤ p.beta2 * T * D / (1 + p.gamma2 * Smin) := by
            exact div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (le_of_lt p.h_beta2) hT0) hD0) hg2_min hden2
        _ ≤ p.beta2 * capB1 p * capB2 p / (1 + p.gamma2 * Smin) := by
            have : p.beta2 * T * D ≤ p.beta2 * capB1 p * capB2 p := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hTD (le_of_lt p.h_beta2)
            exact div_le_div_of_nonneg_right this (le_of_lt hg2_min)
    have hmuB3 : p.muK * capB3 p Smin =
        p.alphaK + p.beta1 * capB1 p * capB2 p / (1 + p.gamma1 * Smin) +
          p.beta2 * capB1 p * capB2 p / (1 + p.gamma2 * Smin) := by
      unfold capB3
      have hmu_ne : p.muK ≠ 0 := ne_of_gt p.h_muK
      have hg1_ne : 1 + p.gamma1 * Smin ≠ 0 := ne_of_gt hg1_min
      have hg2_ne : 1 + p.gamma2 * Smin ≠ 0 := ne_of_gt hg2_min
      field_simp [hmu_ne, hg1_ne, hg2_ne]
    linarith
  · unfold dSM
    simp [p.h_alphaSM]
  · unfold dSM capB4
    rw [mul_div_cancel₀ p.alphaSM (ne_of_gt p.h_muSM), sub_self]

theorem solution_msc_keratinocyte_suppression : TargetMSCKeratinocyteSuppression := by
  intro p S1 S2 hS1 hlt
  unfold capB3
  have hB12 : 0 < capB1 p * capB2 p := mul_pos (capB1_pos p) (capB2_pos p)
  have hnum1 : 0 < p.beta1 * capB1 p * capB2 p := by
    simpa [mul_assoc] using mul_pos p.h_beta1 hB12
  have hnum2 : 0 < p.beta2 * capB1 p * capB2 p := by
    simpa [mul_assoc] using mul_pos p.h_beta2 hB12
  have hden1_pos : 0 < p.muK * (1 + p.gamma1 * S1) :=
    mul_pos p.h_muK (by nlinarith [p.h_gamma1, hS1])
  have hden2_pos : 0 < p.muK * (1 + p.gamma2 * S1) :=
    mul_pos p.h_muK (by nlinarith [p.h_gamma2, hS1])
  have hden1_lt : p.muK * (1 + p.gamma1 * S1) < p.muK * (1 + p.gamma1 * S2) :=
    mul_lt_mul_of_pos_left (by nlinarith [p.h_gamma1, hlt]) p.h_muK
  have hden2_lt : p.muK * (1 + p.gamma2 * S1) < p.muK * (1 + p.gamma2 * S2) :=
    mul_lt_mul_of_pos_left (by nlinarith [p.h_gamma2, hlt]) p.h_muK
  have ht1 : p.beta1 * capB1 p * capB2 p / (p.muK * (1 + p.gamma1 * S2)) <
      p.beta1 * capB1 p * capB2 p / (p.muK * (1 + p.gamma1 * S1)) :=
    div_lt_div_of_pos_left hnum1 hden1_pos hden1_lt
  have ht2 : p.beta2 * capB1 p * capB2 p / (p.muK * (1 + p.gamma2 * S2)) <
      p.beta2 * capB1 p * capB2 p / (p.muK * (1 + p.gamma2 * S1)) :=
    div_lt_div_of_pos_left hnum2 hden2_pos hden2_lt
  linarith

theorem solution_impulsive_msc_periodic_ceiling : TargetImpulsiveMSCPeriodicCeiling := by
  intro p delta tau hdelta htau
  set r : ℝ := Real.exp (-p.muSM * tau)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [p.h_muSM, htau]
  have h1mr : 0 < 1 - r := by linarith
  have h1mr_ne : 1 - r ≠ 0 := ne_of_gt h1mr
  have hclosed : ∀ n : ℕ,
      impulsiveMSC p delta tau n =
        capB4 p * (1 - r ^ n) + delta * (1 - r ^ (n + 1)) / (1 - r) := by
    intro n
    induction n with
    | zero =>
      simp only [impulsiveMSC, pow_zero, sub_self, mul_zero, zero_add, pow_one]
      field_simp [h1mr_ne]
    | succ n ih =>
      simp only [impulsiveMSC]
      change capB4 p + (impulsiveMSC p delta tau n - capB4 p) * r + delta =
        capB4 p * (1 - r ^ (n + 1)) + delta * (1 - r ^ (n + 1 + 1)) / (1 - r)
      rw [ih]
      field_simp [h1mr_ne]
      ring
  refine ⟨hclosed, ?_, ?_⟩
  · intro n
    rw [hclosed n]
    unfold impulsiveCeiling
    change capB4 p * (1 - r ^ n) + delta * (1 - r ^ (n + 1)) / (1 - r) <
      capB4 p + delta / (1 - r)
    have hB4 : 0 < capB4 p := capB4_pos p
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hrn1_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
    have hterm1 : capB4 p * (1 - r ^ n) < capB4 p := by nlinarith
    have hterm2 : delta * (1 - r ^ (n + 1)) / (1 - r) < delta / (1 - r) :=
      div_lt_div_of_pos_right (by nlinarith) h1mr
    linarith
  · unfold impulsiveCeiling
    have hpos : 0 < delta / (1 - r) := div_pos hdelta h1mr
    change capB4 p < capB4 p + delta / (1 - r)
    linarith

/- Kushary et al., (2), (8)–(11), Lemma 3, (12)–(22), Theorem 4 and Tables.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11413237.1/PMC11413237.1.xml -/

theorem solution_unique_interior {x : ℝ} (hx : 0 < x)
    (he : (x-1)*(x^2+46*x+1)=0) : x=1 :=
  sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))

theorem solution_lemma_three_failure :
    max (1/4:ℝ) (1/4) < 7/8 ∧ (7/8:ℝ) < 1 ∧
    ¬ CubicRH (7/8) (1/16) (3/16) := by norm_num [CubicRH]

theorem solution_unstable_root {y : ℝ} (hy : y^2=47/256) :
    let x : ℝ := 1/16
    0 < x ∧ x^3-3*x*y^2+7/8*(x^2-y^2)+x/16+3/16=0 ∧
    y*(3*x^2-y^2+7/4*x+1/16)=0 := by
  dsimp
  rw [hy]
  norm_num

theorem solution_correct_hurwitz {a b c x y : ℝ}
    (hr : CubicRH a b c)
    (re : x^3-3*x*y^2+a*(x^2-y^2)+b*x+c=0)
    (im : y*(3*x^2-y^2+2*a*x+b)=0) : x < 0 := by
  obtain ⟨ha,hc,hd⟩ := hr
  have hb := pos_of_mul_pos_right (hc.trans hd) ha.le
  by_contra! hx
  rcases mul_eq_zero.mp im with hy|hy
  · rw [hy] at re
    have : 0 < x^3+a*x^2+b*x+c := by positivity
    linarith
  · have he : 8*x^3+8*a*x^2+2*a^2*x+2*b*x+(a*b-c)=0 := by
      linear_combination -re + (3*x+a)*hy
    have ht := sub_pos.mpr hd
    exact (show 0 < 8*x^3+8*a*x^2+2*a^2*x+2*b*x+(a*b-c) by positivity).ne he.symm

theorem solution_cap_mismatch : min (1:ℝ) 2 > 1/2 ∧
    max 0 (min (1/2:ℝ) 2)=1/2 := by norm_num

theorem solution_projection {m w : ℝ} (hm : 0 ≤ m) (z u : ℝ)
    (hw : 0 < w) (hu : 0 ≤ u) (hb : u ≤ m) :
    let t := max 0 (min m z)
    0 ≤ t ∧ t ≤ m ∧ w*(u-t)^2 ≤ w*(u-z)^2-w*(t-z)^2 := by
  intro t
  refine ⟨le_max_left _ _,max_le hm (min_le_left _ _), ?_⟩
  have h : 0 ≤ (u-t)*(t-z) := by
    unfold t
    rcases le_total m z with hz|hz
    · rw [min_eq_left hz, max_eq_right hm]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr hz)
    rw [min_eq_right hz]
    rcases le_total 0 z with ht|ht
    · rw [max_eq_right ht, sub_self, mul_zero]
    · rw [max_eq_left ht, sub_zero]
      exact mul_nonneg hu (sub_nonneg.mpr ht)
  linarith [mul_nonneg hw.le h]

theorem solution_boundary_tangent : ¬ ((1:ℝ)-1*1 < 0) ∧
    ∀ a b z : ℝ, a=b*z → a-b*z=0 := by
  exact ⟨by norm_num, fun _ _ _ => sub_eq_zero.mpr⟩

theorem solution_exact_instability (x : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      !![-1/4,-27/4,-7/32; -1/4,-2/4,0; 7,7,-1/8]
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det =
      (x+1)*(x^2-x/8+3/16) := by
  dsimp
  simp [Matrix.det_fin_three]
  ring

theorem solution_interior_witness :
    (1:ℝ)/2+126*(1-1/252)-27-7/8*112-1=0 ∧
    (2:ℝ)-1-1=0 ∧ (28:ℝ)+28-112/2=0 ∧ (1:ℝ)-1=0 ∧
    ∀ t : ℝ, (1/2+125*t-t^2/2-49*t)*(1+t)-54*t-98*t^2 =
      -(t-1)*(t^2+46*t+1)/2 := by
  norm_num
  intro t
  ring

end BioProblems.Proofs.PsoriasisMSCControl
