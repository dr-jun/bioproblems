import BioProblems.Statements.StateDependentCellMaturationDDE

/-!
# Verified Proofs: State-Dependent Cell Maturation DDE Stability Boundary & Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.StateDependentCellMaturationDDE` for Getto, Gyllenberg, Nakata &
Scarabel (2019), *Journal of Mathematical Biology* 79, 281–328 (`PMC6598990`).
-/

namespace BioProblems.Proofs.StateDependentCellMaturationDDE

open BioProblems.Statements.StateDependentCellMaturationDDE

theorem solution_transcritical_and_scaled_characteristic :
    TargetTranscriticalAndScaledCharacteristic := by
  constructor
  · intro q0 mu hmu
    constructor
    · intro z
      rw [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    · constructor
      · intro h
        exact h q0 (by simp)
      · intro hq z hz
        rcases (mul_eq_zero.mp hz) with h1 | h2
        · linarith
        · linarith
  · intro a p kp muw ha hp hkp hmuw
    have h2a : 0 < 2 * a - 1 := by linarith
    have h2ane : 2 * a - 1 ≠ 0 := ne_of_gt h2a
    have hmuwne : muw ≠ 0 := ne_of_gt hmuw
    have hkpne : kp ≠ 0 := ne_of_gt hkp
    have hpne : p ≠ 0 := ne_of_gt hp
    constructor
    · unfold netGrowth divRate
      simp only [mul_zero, add_zero, div_one, sub_pos]
      constructor
      · intro h
        exact (div_lt_iff₀ h2a).mpr (by linarith)
      · intro h
        have := (div_lt_iff₀ h2a).mp h
        linarith
    · intro hpcrit
      dsimp only
      have hprod_gt : muw < (2 * a - 1) * p := by
        have := (div_lt_iff₀ h2a).mp hpcrit
        linarith
      have hrat_gt1 : 1 < (2 * a - 1) * p / muw := (one_lt_div hmuw).mpr hprod_gt
      have hvStar_pos : 0 < ((2 * a - 1) * p / muw - 1) / kp :=
        div_pos (by linarith) hkp
      have hden_eq : 1 + kp * (((2 * a - 1) * p / muw - 1) / kp) = (2 * a - 1) * p / muw := by
        field_simp [hkpne, hmuwne]
        ring
      have hden_pos : 0 < 1 + kp * (((2 * a - 1) * p / muw - 1) / kp) := by
        rw [hden_eq]
        exact div_pos (mul_pos h2a hp) hmuw
      have hden_ne : 1 + kp * (((2 * a - 1) * p / muw - 1) / kp) ≠ 0 := ne_of_gt hden_pos
      refine ⟨hvStar_pos, ?_, ?_, ?_, ?_, ?_⟩
      · unfold netGrowth divRate
        rw [hden_eq]
        field_simp [h2ane, hpne, hmuwne]
        ring
      · intro v hv hq0
        unfold netGrowth divRate at hq0
        have h1kpv : 0 < 1 + kp * v := by nlinarith
        have h1kpv_ne : 1 + kp * v ≠ 0 := ne_of_gt h1kpv
        have heq1 : (2 * a - 1) * (p / (1 + kp * v)) = muw := by linarith
        have heq2 : (2 * a - 1) * p = muw * (1 + kp * v) := by
          field_simp [h1kpv_ne] at heq1
          linarith
        field_simp [hkpne, hmuwne]
        nlinarith
      · have hlt1 : muw / ((2 * a - 1) * p) < 1 := (div_lt_one (mul_pos h2a hp)).mpr hprod_gt
        linarith
      · have hpos : 0 < muw / ((2 * a - 1) * p) := div_pos hmuw (mul_pos h2a hp)
        linarith
      · unfold divRateDeriv divRate
        rw [hden_eq]
        field_simp [h2ane, hpne, hmuwne, hkpne]

private lemma fEta_hasDerivAt (eta w : ℝ) :
    HasDerivAt (fEta eta) (gEta eta w - Real.cos w) w := by
  unfold fEta gEta
  have h1 : HasDerivAt (fun x : ℝ => eta * Real.sin x) (eta * Real.cos w) w :=
    (Real.hasDerivAt_sin w).const_mul eta
  have h2 : HasDerivAt (fun x : ℝ => x * Real.cos x)
      (1 * Real.cos w + w * (-Real.sin w)) w :=
    (hasDerivAt_id w).mul (Real.hasDerivAt_cos w)
  have hsub : HasDerivAt (fun x : ℝ => eta * Real.sin x - x * Real.cos x)
      (eta * Real.cos w - (1 * Real.cos w + w * (-Real.sin w))) w := h1.sub h2
  convert hsub using 1
  ring

private lemma gEta_hasDerivAt (eta w : ℝ) :
    HasDerivAt (gEta eta) (-(fEta eta w) + Real.sin w) w := by
  unfold fEta gEta
  have h1 : HasDerivAt (fun x : ℝ => x * Real.sin x)
      (1 * Real.sin w + w * Real.cos w) w :=
    (hasDerivAt_id w).mul (Real.hasDerivAt_sin w)
  have h2 : HasDerivAt (fun x : ℝ => eta * Real.cos x) (eta * (-Real.sin w)) w :=
    (Real.hasDerivAt_cos w).const_mul eta
  have hadd : HasDerivAt (fun x : ℝ => x * Real.sin x + eta * Real.cos x)
      ((1 * Real.sin w + w * Real.cos w) + eta * (-Real.sin w)) w := h1.add h2
  convert hadd using 1
  ring

theorem solution_imaginary_axis_hopf_parametrization_and_det :
    TargetImaginaryAxisHopfParametrizationAndDet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eta w
    refine ⟨?_, fEta_hasDerivAt eta w, gEta_hasDerivAt eta w⟩
    unfold fEta gEta
    have hsc := Real.sin_sq_add_cos_sq w
    nlinarith [sq_nonneg (Real.sin w), sq_nonneg (Real.cos w)]
  · intro eta m r w hw hm hf hg
    have hwne : w ≠ 0 := ne_of_gt hw
    constructor
    · rintro ⟨h1, h2⟩
      unfold H1Imag at h1
      unfold H2Imag at h2
      have hrf : r * fEta eta w = w := by
        have hfac : m * (w - r * fEta eta w) = 0 := by linarith
        have := (mul_eq_zero.mp hfac).resolve_left hm
        linarith
      have hr : r = rCurve eta w := by
        unfold rCurve
        exact eq_div_of_mul_eq hf hrf
      have hm_eq : m = mCurve eta w := by
        unfold mCurve
        have h1' : m * r * gEta eta w = w ^ 2 := by linarith
        rw [hr] at h1'
        unfold rCurve at h1'
        have hmul : m * gEta eta w = w * fEta eta w := by
          have h1'' : m * (w / fEta eta w) * gEta eta w = w ^ 2 := h1'
          field_simp [hf] at h1''
          exact h1''
        exact eq_div_of_mul_eq hg hmul
      exact ⟨hm_eq, hr⟩
    · rintro ⟨hm_eq, hr_eq⟩
      unfold H1Imag H2Imag
      rw [hm_eq, hr_eq]
      unfold mCurve rCurve
      constructor <;> (field_simp [hf, hg]; ring)
  · intro eta m r w
    unfold hopfDet
    dsimp only
    ring
  · intro eta m r w hw hm hg
    unfold hopfDet
    dsimp only
    have hid :
        r * gEta eta w * -(m * fEta eta w) - m * gEta eta w * (w - r * fEta eta w) =
          -(w * m * gEta eta w) := by ring
    rw [hid]
    have hpos : 0 < w * m * gEta eta w := mul_pos (mul_pos hw hm) hg
    linarith

private lemma sin_mul_cos_lt_self {w : ℝ} (hw : 0 < w) :
    Real.sin w * Real.cos w < w := by
  have h2w : 0 < 2 * w := by linarith
  have hsin : Real.sin (2 * w) < 2 * w := Real.sin_lt h2w
  have h2sin : Real.sin (2 * w) = 2 * Real.sin w * Real.cos w := Real.sin_two_mul w
  linarith

theorem solution_stability_boundary_monotonicity_and_audit :
    TargetStabilityBoundaryMonotonicityAndAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro eta w hg
    unfold mCurve mCurveDeriv
    have hnum : HasDerivAt (fun x : ℝ => x * fEta eta x)
        (1 * fEta eta w + w * (gEta eta w - Real.cos w)) w :=
      (hasDerivAt_id w).mul (fEta_hasDerivAt eta w)
    have hq : HasDerivAt (fun x : ℝ => x * fEta eta x / gEta eta x)
        (((1 * fEta eta w + w * (gEta eta w - Real.cos w)) * gEta eta w -
          (w * fEta eta w) * (-(fEta eta w) + Real.sin w)) / gEta eta w ^ 2) w :=
      hnum.div (gEta_hasDerivAt eta w) hg
    convert hq using 1
    congr 1
    unfold fEta gEta
    linear_combination (-w * (w ^ 2 + eta ^ 2 - eta)) * Real.sin_sq_add_cos_sq w
  · intro eta w hf
    unfold rCurve rCurveDeriv
    have hq : HasDerivAt (fun x : ℝ => x / fEta eta x)
        ((1 * fEta eta w - w * (gEta eta w - Real.cos w)) / fEta eta w ^ 2) w :=
      (hasDerivAt_id w).div (fEta_hasDerivAt eta w) hf
    convert hq using 1
    congr 1
    unfold fEta gEta
    ring
  · intro eta w heta hw hwpi hf hg
    unfold mCurveDeriv
    apply div_pos _ (sq_pos_of_pos hg)
    by_cases h1 : 1 ≤ eta
    · have hquad : 0 ≤ eta ^ 2 - eta := by nlinarith
      have hfg : 0 < fEta eta w * gEta eta w := mul_pos hf hg
      nlinarith
    · push Not at h1
      by_cases hw1 : 1 ≤ w
      · have hquad : 0 < w ^ 2 + eta ^ 2 - eta := by
          have : 0 ≤ (eta - 1 / 2) ^ 2 := sq_nonneg _
          nlinarith
        have hfg : 0 < fEta eta w * gEta eta w := mul_pos hf hg
        nlinarith
      · push Not at hw1
        have hw_half : w < Real.pi / 2 := by
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          linarith
        have hsin_pos : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw hwpi
        have hcos_pos : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith, hw_half⟩
        have hsc : Real.sin w ^ 2 + Real.cos w ^ 2 = 1 := Real.sin_sq_add_cos_sq w
        have hlt : Real.sin w * Real.cos w < w := sin_mul_cos_lt_self hw
        -- Write num = A * eta^2 + B * eta + C and expand around eta0 = w * cos w / sin w
        have hnum_id :
            w * (w ^ 2 + eta ^ 2 - eta) + fEta eta w * gEta eta w =
              (w + Real.sin w * Real.cos w) * eta ^ 2 - (2 * w * Real.cos w ^ 2) * eta +
                w ^ 2 * (w - Real.sin w * Real.cos w) := by
          unfold fEta gEta
          linear_combination (w * eta) * hsc
        rw [hnum_id]
        set eta0 : ℝ := w * Real.cos w / Real.sin w
        have hsin_ne : Real.sin w ≠ 0 := ne_of_gt hsin_pos
        have heta_gt : eta0 < eta := by
          unfold fEta at hf
          exact (div_lt_iff₀ hsin_pos).mpr (by linarith)
        set u : ℝ := eta - eta0
        have hu_pos : 0 < u := by linarith
        have heta_eq : eta = eta0 + u := by linarith
        rw [heta_eq]
        have hbase_id :
            (w + Real.sin w * Real.cos w) * (eta0 + u) ^ 2 -
                (2 * w * Real.cos w ^ 2) * (eta0 + u) +
                w ^ 2 * (w - Real.sin w * Real.cos w) =
              (w + Real.sin w * Real.cos w) * u ^ 2 +
                (2 * w ^ 2 * Real.cos w / Real.sin w) * u +
                (w ^ 2 / Real.sin w ^ 2) * (w - Real.sin w * Real.cos w) := by
          dsimp only [eta0]
          field_simp [hsin_ne]
          linear_combination w ^ 2 * (w - Real.sin w * Real.cos w) * hsc
        rw [hbase_id]
        have ht1 : 0 < (w + Real.sin w * Real.cos w) * u ^ 2 :=
          mul_pos (by nlinarith [mul_pos hsin_pos hcos_pos]) (sq_pos_of_pos hu_pos)
        have ht2 : 0 < (2 * w ^ 2 * Real.cos w / Real.sin w) * u :=
          mul_pos (div_pos (mul_pos (by nlinarith) hcos_pos) hsin_pos) hu_pos
        have ht3 : 0 < (w ^ 2 / Real.sin w ^ 2) * (w - Real.sin w * Real.cos w) :=
          mul_pos (div_pos (sq_pos_of_pos hw) (sq_pos_of_pos hsin_pos)) (by linarith)
        linarith
  · intro eta heta
    have hf_val : fEta eta (Real.pi / 2) = eta := by
      unfold fEta
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    have hr_val : rCurve eta (Real.pi / 2) = Real.pi / (2 * eta) := by
      unfold rCurve
      rw [hf_val]
      ring
    have hdr_val : rCurveDeriv eta (Real.pi / 2) = (eta - Real.pi ^ 2 / 4) / eta ^ 2 := by
      unfold rCurveDeriv
      rw [hf_val, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    have heta2_pos : 0 < eta ^ 2 := sq_pos_of_pos heta
    have heta2_ne : eta ^ 2 ≠ 0 := ne_of_gt heta2_pos
    refine ⟨hf_val, hr_val, hdr_val, ?_, ?_, ?_⟩
    · rw [hdr_val]
      constructor
      · intro h
        have hlt : eta - Real.pi ^ 2 / 4 < 0 := by
          by_contra hge
          push Not at hge
          have : 0 ≤ (eta - Real.pi ^ 2 / 4) / eta ^ 2 := div_nonneg hge (le_of_lt heta2_pos)
          linarith
        linarith
      · intro h
        exact div_neg_of_neg_of_pos (by linarith) heta2_pos
    · rw [hdr_val, div_eq_zero_iff]
      constructor
      · intro h
        have := h.resolve_right heta2_ne
        linarith
      · intro h
        left
        linarith
    · rw [hdr_val]
      rw [div_pos_iff_of_pos_right heta2_pos, sub_pos]
  · intro eta w hw hf hg
    unfold mCurve
    exact div_neg_of_pos_of_neg (mul_pos hw hf) hg

/- (2.1)–(2.8), Sections 3–5, 4.10, Lemma 5.5, Discussion, original H3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6598990.1/PMC6598990.1.xml -/

theorem solution_transversality (t : ℝ) (ht : 0 < t) : 0 < crossingReal t := by
  unfold crossingReal
  positivity

theorem solution_cubic_reversal (t c : ℝ) (ht : 0 < t) :
    ∃ a b : ℝ, c-3*a*crossingReal t < 0 ∧ 0 < c-3*b*crossingReal t := by
  have hv := solution_transversality t ht
  refine ⟨(c+1)/(3*crossingReal t),(c-1)/(3*crossingReal t),?_⟩
  constructor <;> field_simp <;> linarith

theorem solution_nonseparable (a b x y h k : ℝ) (ha : 0<a) (hb : 0<b)
    (hx : x<y) (hh : h<k) :
    (a+b*x*h)*(a+b*y*k) > (a+b*x*k)*(a+b*y*h) := by
  have hv := mul_pos (mul_pos ha hb) (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hh))
  nlinarith

end BioProblems.Proofs.StateDependentCellMaturationDDE
