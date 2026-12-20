import BioProblems.Statements.MSCMechanotransductionMemory

/-!
# Verified Proofs for MSC Mechanotransduction & Mechanical Memory Dynamics

Machine-checked Lean 4 proofs for Peng, Liu, MacLean, Wong, Zhao & Nie (2017), *BMC Systems Biology*:
1. Compact invariant trapping hyper-rectangle (`solution_trapping_box_invariance`).
2. Exact 1D reduction and feedback-ablation uniqueness (`solution_feedback_ablation_uniqueness`).
3. Exact derivative and unimodal stiffness-peak law (`solution_unimodal_lineage_peak`).
-/

namespace BioProblems.Proofs.MSCMechanotransductionMemory

open BioProblems.Statements.MSCMechanotransductionMemory

private lemma hillOr_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ hillOr u v := by
  unfold hillOr
  exact div_nonneg (by linarith) (by linarith)

private lemma hillOr_lt_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : hillOr u v < 1 := by
  unfold hillOr
  rw [div_lt_one (by linarith)]
  linarith

private lemma hillComp_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ hillComp u v := by
  unfold hillComp
  exact div_nonneg hu (by linarith)

private lemma hillComp_lt_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : hillComp u v < 1 := by
  unfold hillComp
  rw [div_lt_one (by linarith)]
  linarith

private lemma hillOr_zero_strictMono {u1 u2 : ℝ} (h1 : 0 ≤ u1) (hlt : u1 < u2) :
    hillOr u1 0 < hillOr u2 0 := by
  unfold hillOr
  have hd1 : 0 < 1 + u1 + 0 := by linarith
  have hd2 : 0 < 1 + u2 + 0 := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

theorem solution_trapping_box_invariance : TargetTrappingBoxInvariance := by
  intro P fb S x1 x2 x3 x4 x5 x6 hfb hS hx1 hx2 hx3 hx4 hx5 hx6
  have hS1 : 0 ≤ (S / P.K1) ^ P.n1 := pow_nonneg (div_nonneg hS P.h_K1.le) _
  have hS3 : 0 ≤ (S / P.K3) ^ P.n3 := pow_nonneg (div_nonneg hS P.h_K3.le) _
  have hS5 : 0 ≤ (S / P.K5) ^ P.n5 := pow_nonneg (div_nonneg hS P.h_K5.le) _
  have hS7 : 0 ≤ (S / P.K7) ^ P.n7 := pow_nonneg (div_nonneg hS P.h_K7.le) _
  have hf3 : 0 ≤ fb * (x3 / P.K2) ^ P.n2 := mul_nonneg hfb (pow_nonneg (div_nonneg hx3 P.h_K2.le) _)
  have hf4 : 0 ≤ fb * (x4 / P.K4) ^ P.n4 := mul_nonneg hfb (pow_nonneg (div_nonneg hx4 P.h_K4.le) _)
  have hf5 : 0 ≤ fb * (x5 / P.K6) ^ P.n6 := mul_nonneg hfb (pow_nonneg (div_nonneg hx5 P.h_K6.le) _)
  have hf6 : 0 ≤ fb * (x6 / P.K8) ^ P.n8 := mul_nonneg hfb (pow_nonneg (div_nonneg hx6 P.h_K8.le) _)
  have ha9 : 0 ≤ (x1 / P.K9) ^ P.n9 := pow_nonneg (div_nonneg hx1 P.h_K9.le) _
  have hb10 : 0 ≤ (x2 / P.K10) ^ P.n10 := pow_nonneg (div_nonneg hx2 P.h_K10.le) _
  have ha11 : 0 ≤ (x1 / P.K11) ^ P.n11 := pow_nonneg (div_nonneg hx1 P.h_K11.le) _
  have hb12 : 0 ≤ (x2 / P.K12) ^ P.n12 := pow_nonneg (div_nonneg hx2 P.h_K12.le) _
  have ha13 : 0 ≤ (x2 / P.K13) ^ P.n13 := pow_nonneg (div_nonneg hx2 P.h_K13.le) _
  have hb14 : 0 ≤ (x1 / P.K14) ^ P.n14 := pow_nonneg (div_nonneg hx1 P.h_K14.le) _
  have ha15 : 0 ≤ (x2 / P.K15) ^ P.n15 := pow_nonneg (div_nonneg hx2 P.h_K15.le) _
  have hb16 : 0 ≤ (x1 / P.K16) ^ P.n16 := pow_nonneg (div_nonneg hx1 P.h_K16.le) _
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dSAA
      have t1 := mul_nonneg P.h_k1.le (hillOr_nonneg hS1 hf3)
      have t2 := mul_nonneg P.h_k2.le (hillOr_nonneg hS3 hf4)
      have t3 := mul_nonneg P.h_k3.le (hillOr_nonneg hS5 hf5)
      have t4 := mul_nonneg P.h_k4.le (hillOr_nonneg hS7 hf6)
      linarith
    · unfold dYAP
      nlinarith [P.h_k5]
    · unfold dTUBB3
      have t := mul_nonneg P.h_k6.le (hillComp_nonneg ha9 hb10)
      linarith
    · unfold dPPARG
      have t := mul_nonneg P.h_k7.le (hillComp_nonneg ha11 hb12)
      linarith
    · unfold dMYOD1
      have t := mul_nonneg P.h_k8.le (hillComp_nonneg ha13 hb14)
      linarith
    · unfold dRUNX2
      have t := mul_nonneg P.h_k9.le (hillComp_nonneg ha15 hb16)
      linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dSAA saaMax
      have h1 := mul_lt_mul_of_pos_left (hillOr_lt_one hS1 hf3) P.h_k1
      have h2 := mul_lt_mul_of_pos_left (hillOr_lt_one hS3 hf4) P.h_k2
      have h3 := mul_lt_mul_of_pos_left (hillOr_lt_one hS5 hf5) P.h_k3
      have h4 := mul_lt_mul_of_pos_left (hillOr_lt_one hS7 hf6) P.h_k4
      have hd1 : P.d1 * ((P.k1 + P.k2 + P.k3 + P.k4) / P.d1) = P.k1 + P.k2 + P.k3 + P.k4 :=
        mul_div_cancel₀ _ (ne_of_gt P.h_d1)
      linarith
    · intro hx1_le
      unfold dYAP yapMax
      have hd2 : P.d2 * (P.k5 * saaMax P / P.d2) = P.k5 * saaMax P :=
        mul_div_cancel₀ _ (ne_of_gt P.h_d2)
      nlinarith [P.h_k5]
    · unfold dTUBB3 tubbMax
      have h := mul_lt_mul_of_pos_left (hillComp_lt_one ha9 hb10) P.h_k6
      have hd3 : P.d3 * (P.k6 / P.d3) = P.k6 := mul_div_cancel₀ _ (ne_of_gt P.h_d3)
      linarith
    · unfold dPPARG ppargMax
      have h := mul_lt_mul_of_pos_left (hillComp_lt_one ha11 hb12) P.h_k7
      have hd4 : P.d4 * (P.k7 / P.d4) = P.k7 := mul_div_cancel₀ _ (ne_of_gt P.h_d4)
      linarith
    · unfold dMYOD1 myodMax
      have h := mul_lt_mul_of_pos_left (hillComp_lt_one ha13 hb14) P.h_k8
      have hd5 : P.d5 * (P.k8 / P.d5) = P.k8 := mul_div_cancel₀ _ (ne_of_gt P.h_d5)
      linarith
    · unfold dRUNX2 runxMax
      have h := mul_lt_mul_of_pos_left (hillComp_lt_one ha15 hb16) P.h_k9
      have hd6 : P.d6 * (P.k9 / P.d6) = P.k9 := mul_div_cancel₀ _ (ne_of_gt P.h_d6)
      linarith

theorem solution_feedback_ablation_uniqueness : TargetFeedbackAblationUniqueness := by
  have hRed :
      ∀ (P : MSCParams) (fb S x1 x2 x3 x4 x5 x6 : ℝ),
        IsEquilibrium P fb S x1 x2 x3 x4 x5 x6 →
        x2 = yapEq P x1 ∧ x3 = tubbEq P x1 ∧ x4 = ppargEq P x1 ∧
        x5 = myodEq P x1 ∧ x6 = runxEq P x1 := by
    intro P fb S x1 x2 x3 x4 x5 x6 ⟨_, h2, h3, h4, h5, h6⟩
    have hx2 : x2 = yapEq P x1 := by
      unfold dYAP at h2
      unfold yapEq
      have hd2 : P.d2 ≠ 0 := ne_of_gt P.h_d2
      field_simp [hd2]
      linarith
    have hx3 : x3 = tubbEq P x1 := by
      unfold dTUBB3 at h3
      rw [hx2] at h3
      unfold tubbEq
      have hd3 : P.d3 ≠ 0 := ne_of_gt P.h_d3
      field_simp [hd3]
      linarith
    have hx4 : x4 = ppargEq P x1 := by
      unfold dPPARG at h4
      rw [hx2] at h4
      unfold ppargEq
      have hd4 : P.d4 ≠ 0 := ne_of_gt P.h_d4
      field_simp [hd4]
      linarith
    have hx5 : x5 = myodEq P x1 := by
      unfold dMYOD1 at h5
      rw [hx2] at h5
      unfold myodEq
      have hd5 : P.d5 ≠ 0 := ne_of_gt P.h_d5
      field_simp [hd5]
      linarith
    have hx6 : x6 = runxEq P x1 := by
      unfold dRUNX2 at h6
      rw [hx2] at h6
      unfold runxEq
      have hd6 : P.d6 ≠ 0 := ne_of_gt P.h_d6
      field_simp [hd6]
      linarith
    exact ⟨hx2, hx3, hx4, hx5, hx6⟩
  refine ⟨hRed, ?_, ?_⟩
  · intro P S hS
    dsimp only
    have hS1 : 0 ≤ (S / P.K1) ^ P.n1 := pow_nonneg (div_nonneg hS P.h_K1.le) _
    have hS3 : 0 ≤ (S / P.K3) ^ P.n3 := pow_nonneg (div_nonneg hS P.h_K3.le) _
    have hS5 : 0 ≤ (S / P.K5) ^ P.n5 := pow_nonneg (div_nonneg hS P.h_K5.le) _
    have hS7 : 0 ≤ (S / P.K7) ^ P.n7 := pow_nonneg (div_nonneg hS P.h_K7.le) _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold saaNoFeedback
      apply div_nonneg _ P.h_d1.le
      have t1 := mul_nonneg P.h_k1.le (hillOr_nonneg hS1 le_rfl)
      have t2 := mul_nonneg P.h_k2.le (hillOr_nonneg hS3 le_rfl)
      have t3 := mul_nonneg P.h_k3.le (hillOr_nonneg hS5 le_rfl)
      have t4 := mul_nonneg P.h_k4.le (hillOr_nonneg hS7 le_rfl)
      linarith
    · unfold saaNoFeedback saaMax
      apply div_lt_div_of_pos_right _ P.h_d1
      have h1 := mul_lt_mul_of_pos_left (hillOr_lt_one hS1 le_rfl) P.h_k1
      have h2 := mul_lt_mul_of_pos_left (hillOr_lt_one hS3 le_rfl) P.h_k2
      have h3 := mul_lt_mul_of_pos_left (hillOr_lt_one hS5 le_rfl) P.h_k3
      have h4 := mul_lt_mul_of_pos_left (hillOr_lt_one hS7 le_rfl) P.h_k4
      linarith
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold dSAA saaNoFeedback
        simp only [zero_mul]
        have hd1 : P.d1 ≠ 0 := ne_of_gt P.h_d1
        field_simp [hd1]
        ring
      · unfold dYAP yapEq
        have hd2 : P.d2 ≠ 0 := ne_of_gt P.h_d2
        field_simp [hd2]
        ring
      · unfold dTUBB3 tubbEq
        have hd3 : P.d3 ≠ 0 := ne_of_gt P.h_d3
        field_simp [hd3]
        ring
      · unfold dPPARG ppargEq
        have hd4 : P.d4 ≠ 0 := ne_of_gt P.h_d4
        field_simp [hd4]
        ring
      · unfold dMYOD1 myodEq
        have hd5 : P.d5 ≠ 0 := ne_of_gt P.h_d5
        field_simp [hd5]
        ring
      · unfold dRUNX2 runxEq
        have hd6 : P.d6 ≠ 0 := ne_of_gt P.h_d6
        field_simp [hd6]
        ring
    · intro y1 y2 y3 y4 y5 y6 hy
      have h1 := hy.1
      unfold dSAA at h1
      simp only [zero_mul] at h1
      have hy1 : y1 = saaNoFeedback P S := by
        unfold saaNoFeedback
        have hd1 : P.d1 ≠ 0 := ne_of_gt P.h_d1
        field_simp [hd1]
        linarith
      have hrest := hRed P 0 S y1 y2 y3 y4 y5 y6 hy
      rw [hy1] at hrest
      exact ⟨hy1, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2⟩
  · intro P S1 S2 hS1 hlt
    unfold saaNoFeedback
    apply div_lt_div_of_pos_right _ P.h_d1
    have hp1 : (S1 / P.K1) ^ P.n1 < (S2 / P.K1) ^ P.n1 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt P.h_K1) (div_nonneg hS1 P.h_K1.le) (Nat.ne_of_gt P.h_n1)
    have hp3 : (S1 / P.K3) ^ P.n3 < (S2 / P.K3) ^ P.n3 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt P.h_K3) (div_nonneg hS1 P.h_K3.le) (Nat.ne_of_gt P.h_n3)
    have hp5 : (S1 / P.K5) ^ P.n5 < (S2 / P.K5) ^ P.n5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt P.h_K5) (div_nonneg hS1 P.h_K5.le) (Nat.ne_of_gt P.h_n5)
    have hp7 : (S1 / P.K7) ^ P.n7 < (S2 / P.K7) ^ P.n7 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt P.h_K7) (div_nonneg hS1 P.h_K7.le) (Nat.ne_of_gt P.h_n7)
    have h1 := mul_lt_mul_of_pos_left
      (hillOr_zero_strictMono (pow_nonneg (div_nonneg hS1 P.h_K1.le) _) hp1) P.h_k1
    have h2 := mul_lt_mul_of_pos_left
      (hillOr_zero_strictMono (pow_nonneg (div_nonneg hS1 P.h_K3.le) _) hp3) P.h_k2
    have h3 := mul_lt_mul_of_pos_left
      (hillOr_zero_strictMono (pow_nonneg (div_nonneg hS1 P.h_K5.le) _) hp5) P.h_k3
    have h4 := mul_lt_mul_of_pos_left
      (hillOr_zero_strictMono (pow_nonneg (div_nonneg hS1 P.h_K7.le) _) hp7) P.h_k4
    linarith

theorem solution_unimodal_lineage_peak : TargetUnimodalLineagePeak := by
  intro k d Ka Kr x p q hk hd hKa hKr hx hp hpq
  have hq : 0 < q := lt_trans hp hpq
  have hden_pos : 0 < 1 + (x / Ka) ^ p + (x / Kr) ^ q := by
    have h1 : 0 < (x / Ka) ^ p := pow_pos (div_pos hx hKa) p
    have h2 : 0 < (x / Kr) ^ q := pow_pos (div_pos hx hKr) q
    linarith
  have hden_ne : 1 + (x / Ka) ^ p + (x / Kr) ^ q ≠ 0 := ne_of_gt hden_pos
  have hKa_ne : Ka ≠ 0 := ne_of_gt hKa
  have hKr_ne : Kr ≠ 0 := ne_of_gt hKr
  have hKap_ne : Ka ^ p ≠ 0 := pow_ne_zero p hKa_ne
  have hKrq_ne : Kr ^ q ≠ 0 := pow_ne_zero q hKr_ne
  have hxp_split : x ^ p = x * x ^ (p - 1) := by
    have hsucc : p = p - 1 + 1 := (Nat.sub_add_cancel hp).symm
    conv_lhs => rw [hsucc, pow_succ]
    ring
  have hxq_split : x ^ q = x * x ^ (q - 1) := by
    have hsucc : q = q - 1 + 1 := (Nat.sub_add_cancel hq).symm
    conv_lhs => rw [hsucc, pow_succ]
    ring
  have hderiv : HasDerivAt (lineageCurve k d Ka Kr p q) (lineageCurveDeriv k d Ka Kr p q x) x := by
    have hu : HasDerivAt (fun t : ℝ => (t / Ka) ^ p)
        ((p : ℝ) * (x / Ka) ^ (p - 1) * (1 / Ka)) x := by
      have hlin : HasDerivAt (fun t : ℝ => t / Ka) (1 / Ka) x :=
        (hasDerivAt_id x).div_const Ka
      simpa using hlin.fun_pow p
    have hv : HasDerivAt (fun t : ℝ => (t / Kr) ^ q)
        ((q : ℝ) * (x / Kr) ^ (q - 1) * (1 / Kr)) x := by
      have hlin : HasDerivAt (fun t : ℝ => t / Kr) (1 / Kr) x :=
        (hasDerivAt_id x).div_const Kr
      simpa using hlin.fun_pow q
    have hdenom : HasDerivAt (fun t : ℝ => 1 + (t / Ka) ^ p + (t / Kr) ^ q)
        ((p : ℝ) * (x / Ka) ^ (p - 1) * (1 / Ka) + (q : ℝ) * (x / Kr) ^ (q - 1) * (1 / Kr)) x := by
      have h1 := (hasDerivAt_const x (1 : ℝ)).fun_add hu
      simpa using h1.fun_add hv
    have hquot : HasDerivAt (lineageCurve k d Ka Kr p q)
        ((k / d) * (((p : ℝ) * (x / Ka) ^ (p - 1) * (1 / Ka) * (1 + (x / Ka) ^ p + (x / Kr) ^ q) -
          (x / Ka) ^ p * ((p : ℝ) * (x / Ka) ^ (p - 1) * (1 / Ka) +
            (q : ℝ) * (x / Kr) ^ (q - 1) * (1 / Kr))) /
          (1 + (x / Ka) ^ p + (x / Kr) ^ q) ^ 2)) x :=
      (hu.fun_div hdenom hden_ne).const_mul (k / d)
    convert hquot using 1
    unfold lineageCurveDeriv
    have hKap_eq : Ka ^ (p - 1) * Ka = Ka ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    have hKrq_eq : Kr ^ (q - 1) * Kr = Kr ^ q := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    simp only [mul_assoc, div_pow]
    field_simp [hden_ne, hKap_ne, hKrq_ne, hKa_ne, hKr_ne, ne_of_gt hd]
    rw [← hKap_eq, ← hKrq_eq, hxp_split, hxq_split]
    ring
  have hpos_pref : 0 < (k / d) * (x ^ (p - 1) / Ka ^ p) / (1 + (x / Ka) ^ p + (x / Kr) ^ q) ^ 2 :=
    div_pos (mul_pos (div_pos hk hd) (div_pos (pow_pos hx _) (pow_pos hKa _))) (sq_pos_of_pos hden_pos)
  have hqp_pos : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have hlt : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
    linarith
  have hfact : lineageCurveDeriv k d Ka Kr p q x =
      ((k / d) * (x ^ (p - 1) / Ka ^ p) / (1 + (x / Ka) ^ p + (x / Kr) ^ q) ^ 2) *
      ((p : ℝ) - ((q : ℝ) - (p : ℝ)) * (x / Kr) ^ q) := by
    unfold lineageCurveDeriv
    ring
  refine ⟨hderiv, ?_, ?_, ?_⟩
  · rw [hfact, mul_pos_iff_of_pos_left hpos_pref, sub_pos, lt_div_iff₀ hqp_pos]
    constructor <;> intro h <;> linarith
  · rw [hfact, mul_eq_zero]
    simp only [ne_of_gt hpos_pref, false_or, sub_eq_zero, eq_div_iff (ne_of_gt hqp_pos)]
    constructor <;> intro h <;> linarith
  · rw [hfact, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · rw [div_lt_iff₀ hqp_pos]
        linarith
      · linarith
    · intro hgt
      left
      refine ⟨hpos_pref, ?_⟩
      rw [div_lt_iff₀ hqp_pos] at hgt
      linarith

/- Peng et al., (1)–(6), (12)–(16), two seeding passages, Fig. 6.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5434622.1/PMC5434622.1.xml -/

theorem solution_singular_equilibrium {d p k z : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hc : z = -d*p*k) : z=0 ↔ k=0 := by
  rw [hc,mul_eq_zero_iff_left (mul_ne_zero (neg_ne_zero.mpr hd.ne') hp.ne')]

theorem solution_no_duration_unfolding (R : ℝ → ℝ) (x t : ℝ) :
    deriv (fun _ : ℝ => R x) t = 0 := by simp

open Filter Topology

theorem solution_crossing_time {g : ℝ → ℝ} {t : ℝ} (hz : g t=0)
    (hg : HasDerivAt g (1 : ℝ) t) :
    ∀ᶠ x in nhds t, x ≠ t → (x-t)*g x > 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  rw [eventually_nhdsWithin_iff] at ht
  filter_upwards [ht] with x hx hne
  have hp := hx hne
  rw [slope_def_field, hz, sub_zero] at hp
  rcases div_pos_iff.mp hp with ha|ha
  · exact mul_pos ha.2 ha.1
  · exact mul_pos_of_neg_of_neg ha.2 ha.1

theorem solution_zero_feedback {c d : ℝ} (hd : 0 < d) :
    ¬ ∃ x, FoldAt (fun y => c-d*y) (fun _ => -d) x := by
  rintro ⟨_,_,h⟩
  exact (neg_ne_zero.mpr hd.ne') h

end BioProblems.Proofs.MSCMechanotransductionMemory
