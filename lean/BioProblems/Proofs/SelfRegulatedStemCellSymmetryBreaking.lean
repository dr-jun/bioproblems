import BioProblems.Statements.SelfRegulatedStemCellSymmetryBreaking

/-!
# Verified Proofs: Self-Regulated Symmetry Breaking Model for Stem Cell Differentiation

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.SelfRegulatedStemCellSymmetryBreaking` for McElroy, Green,
Voulgarakis (2023), *Entropy* 25(5):815 (`PMC10217192`).
-/

namespace BioProblems.Proofs.SelfRegulatedStemCellSymmetryBreaking

open BioProblems.Statements.SelfRegulatedStemCellSymmetryBreaking

theorem solution_landau_phase_transitions_and_exact_rational_thresholds :
    TargetLandauPhaseTransitionsAndExactRationalThresholds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro xi m hxi hm2
    have h1 : mDot 0 1 0 xi m = m * ((1 - xi) - m ^ 2) := by unfold mDot; ring
    have h2 : landauV 0 1 0 xi m = -((1 - xi) / 2) * m ^ 2 + (1 / 4) * (m ^ 2) ^ 2 := by
      unfold landauV; ring
    refine ⟨by rw [h1, hm2]; ring, by rw [h2, hm2]; ring, ?_⟩
    rw [h2, hm2]
    have hpos : 0 < (1 - xi) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  · intro xi m hm
    have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    constructor
    · rintro ⟨hdot, hV⟩
      have h1 : m * ((1 - xi) + m ^ 2 - (m ^ 2) ^ 2) = 0 := by
        unfold mDot at hdot; linarith
      have heq1 : (1 - xi) + m ^ 2 - (m ^ 2) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hm
      have h2 : m ^ 2 * (-((1 - xi) / 2) - m ^ 2 / 4 + (m ^ 2) ^ 2 / 6) = 0 := by
        unfold landauV at hV; linarith
      have heq2 : -((1 - xi) / 2) - m ^ 2 / 4 + (m ^ 2) ^ 2 / 6 = 0 :=
        (mul_eq_zero.mp h2).resolve_left hm2_ne
      have hm2_eq : m ^ 2 * (4 * m ^ 2 - 3) = 0 := by nlinarith
      have h4m : 4 * m ^ 2 - 3 = 0 := (mul_eq_zero.mp hm2_eq).resolve_left hm2_ne
      have hm2v : m ^ 2 = 3 / 4 := by linarith
      have hxiv : xi = 19 / 16 := by nlinarith
      exact ⟨hxiv, hm2v⟩
    · rintro ⟨hxi, hm2⟩
      constructor
      · have h1 : mDot 0 (-1) 1 xi m = m * ((1 - xi) + m ^ 2 - (m ^ 2) ^ 2) := by unfold mDot; ring
        rw [h1, hxi, hm2]; ring
      · have h2 : landauV 0 (-1) 1 xi m =
            m ^ 2 * (-((1 - xi) / 2) - m ^ 2 / 4 + (m ^ 2) ^ 2 / 6) := by unfold landauV; ring
        rw [h2, hxi, hm2]; ring
  · intro xi m hm
    have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    constructor
    · rintro ⟨hdot, hJ⟩
      have h1 : m * ((1 - xi) + m ^ 2 - (m ^ 2) ^ 2) = 0 := by
        unfold mDot at hdot; linarith
      have heq1 : (1 - xi) + m ^ 2 - (m ^ 2) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hm
      unfold J2_11 at hJ
      have hcomb : m ^ 2 * (2 - 4 * m ^ 2) = 0 := by nlinarith
      have h2m : 2 - 4 * m ^ 2 = 0 := (mul_eq_zero.mp hcomb).resolve_left hm2_ne
      have hm2v : m ^ 2 = 1 / 2 := by linarith
      have hxiv : xi = 5 / 4 := by nlinarith
      exact ⟨hxiv, hm2v⟩
    · rintro ⟨hxi, hm2⟩
      constructor
      · have h1 : mDot 0 (-1) 1 xi m = m * ((1 - xi) + m ^ 2 - (m ^ 2) ^ 2) := by unfold mDot; ring
        rw [h1, hxi, hm2]; ring
      · have h2 : J2_11 m xi = (1 - xi) + 3 * m ^ 2 - 5 * (m ^ 2) ^ 2 := by unfold J2_11; ring
        rw [h2, hxi, hm2]; ring
  · intro xi m hm
    have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    constructor
    · rintro ⟨hdot, hV⟩
      have h1 : m * ((1 - xi) + m - m ^ 2) = 0 := by unfold mDot at hdot; linarith
      have heq1 : (1 - xi) + m - m ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hm
      have h2 : m ^ 2 * (-((1 - xi) / 2) - m / 3 + m ^ 2 / 4) = 0 := by
        unfold landauV at hV; linarith
      have heq2 : -((1 - xi) / 2) - m / 3 + m ^ 2 / 4 = 0 :=
        (mul_eq_zero.mp h2).resolve_left hm2_ne
      have hcomb : m * (3 * m - 2) = 0 := by nlinarith
      have h3m : 3 * m - 2 = 0 := (mul_eq_zero.mp hcomb).resolve_left hm
      have hmv : m = 2 / 3 := by linarith
      have hxiv : xi = 11 / 9 := by nlinarith
      exact ⟨hxiv, hmv⟩
    · rintro ⟨hxi, hm2⟩
      constructor
      · unfold mDot; rw [hxi, hm2]; ring
      · unfold landauV; rw [hxi, hm2]; ring
  · intro xi m hm
    constructor
    · rintro ⟨hdot, hJ⟩
      have h1 : m * ((1 - xi) + m - m ^ 2) = 0 := by unfold mDot at hdot; linarith
      have heq1 : (1 - xi) + m - m ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hm
      unfold J3_11 at hJ
      have hcomb : m * (1 - 2 * m) = 0 := by nlinarith
      have h2m : 1 - 2 * m = 0 := (mul_eq_zero.mp hcomb).resolve_left hm
      have hmv : m = 1 / 2 := by linarith
      have hxiv : xi = 5 / 4 := by nlinarith
      exact ⟨hxiv, hmv⟩
    · rintro ⟨hxi, hmv⟩
      constructor
      · unfold mDot; rw [hxi, hmv]; ring
      · unfold J3_11; rw [hxi, hmv]; ring

theorem solution_feedback_stability_hopf_and_universal_supercriticality :
    TargetFeedbackStabilityHopfAndUniversalSupercriticality := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _hG hM
    refine ⟨by unfold mDot; ring, by unfold mDot; ring, by unfold xiDot; ring, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · unfold tr2 J1_11; ring
    · unfold det2 J1_11; ring
    · unfold disc2 tr2 det2 J1_11; ring
  · intro G M hG hM
    have hsqG : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
    have hsqG_ne : Real.sqrt G ≠ 0 := ne_of_gt hsqG
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul_sq : Real.sqrt 2 * Real.sqrt (2 * G) = 2 * Real.sqrt G := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have harg : (2 : ℝ) * (2 * G) = 2 ^ 2 * G := by ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    refine ⟨by unfold mDot; ring, by unfold mDot; ring, by unfold xiDot; ring, ?_, ?_, ?_, ?_, ?_⟩
    · unfold tr2 J2_11; ring
    · unfold det2 J2_11; ring
    · unfold tr2 J2_11
      have hfac : 1 - (1 + M ^ 2 - M ^ 4) + 3 * M ^ 2 - 5 * M ^ 4 + 0 =
          2 * M ^ 2 * (1 - 2 * M ^ 2) := by ring
      rw [hfac]
      constructor
      · intro h
        have h2M2 : 2 * M ^ 2 ≠ 0 := by positivity
        have h12 : 1 - 2 * M ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left h2M2
        have hsq_eq : M ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
          rw [div_pow, hsq2_sq]; linarith
        have hdiff : (M - Real.sqrt 2 / 2) * (M + Real.sqrt 2 / 2) = 0 := by nlinarith
        have hpos : 0 < M + Real.sqrt 2 / 2 := by positivity
        have hsub : M - Real.sqrt 2 / 2 = 0 := (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos)
        linarith
      · intro h
        rw [h, div_pow, hsq2_sq]
        ring
    · rw [div_pow, hsq2_sq]; ring
    · unfold firstLyapunov
      have hnum :
          -Real.sqrt (2 * G) * (-2 * Real.sqrt 2 + 0) - 0 * (Real.sqrt (2 * G) + 0)
            - -2 * Real.sqrt 2 * Real.sqrt (2 * G) + 0 * 0 =
          4 * (Real.sqrt 2 * Real.sqrt (2 * G)) := by ring
      rw [hnum, hmul_sq]
      field_simp [hsqG_ne]
      ring
  · intro G M hG hM
    have hsq2G : 0 < Real.sqrt (2 * G) := Real.sqrt_pos.mpr (by linarith)
    have hsq2G_ne : Real.sqrt (2 * G) ≠ 0 := ne_of_gt hsq2G
    refine ⟨by unfold mDot; ring, by unfold mDot; ring, by unfold xiDot; ring, ?_, ?_, ?_,
      by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · unfold tr2 J3_11; ring
    · unfold det2 J3_11; ring
    · unfold tr2 J3_11
      have hfac : 1 - (1 + M - M ^ 2) + 2 * M - 3 * M ^ 2 + 0 = M * (1 - 2 * M) := by ring
      rw [hfac]
      constructor
      · intro h
        have h12 : 1 - 2 * M = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hM)
        linarith
      · intro h; rw [h]; ring
    · unfold firstLyapunov
      field_simp [hsq2G_ne]
      ring
    · unfold tr2 J3_11; ring
    · unfold tr2 J3_11; nlinarith
    · unfold det2 J3_11; ring
    · unfold det2 J3_11
      have : (1 - (1 - M - M ^ 2) + 2 * -M - 3 * (-M) ^ 2) * 0 - M * (-2 * G * M) =
          2 * G * M ^ 2 := by ring
      rw [this]
      positivity

theorem solution_published_stability_and_positivity_errata_audit :
    TargetPublishedStabilityAndPositivityErrataAudit := by
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun T D => by ring, ?_, ?_, ?_, by norm_num⟩
  · intro G M _hG _hM
    refine ⟨by unfold disc2 tr2 det2 J2_11; ring, ?_, by unfold disc2 tr2 det2 J3_11; ring, ?_⟩
    · unfold disc2 tr2 det2 J2_11
      constructor <;> intro h <;> linarith
    · unfold disc2 tr2 det2 J3_11
      constructor <;> intro h <;> linarith
  · refine ⟨by unfold disc2 tr2 det2 J2_11; norm_num,
      by unfold disc2 tr2 det2 J2_11; norm_num,
      by unfold disc2 tr2 det2 J3_11; norm_num,
      by unfold disc2 tr2 det2 J3_11; norm_num⟩
  · intro M hM
    constructor
    · have hfac : 1 + M - M ^ 2 = ((1 + Real.sqrt 5) / 2 - M) * (M + (Real.sqrt 5 - 1) / 2) := by
        nlinarith [hsq5_sq]
      rw [hfac]
      have hpos : 0 < M + (Real.sqrt 5 - 1) / 2 := by linarith
      rw [mul_pos_iff_of_pos_right hpos]
      constructor <;> intro h <;> linarith
    · have hfac : 1 - M - M ^ 2 = ((Real.sqrt 5 - 1) / 2 - M) * (M + (1 + Real.sqrt 5) / 2) := by
        nlinarith [hsq5_sq]
      rw [hfac]
      have hpos : 0 < M + (1 + Real.sqrt 5) / 2 := by linarith
      rw [mul_pos_iff_of_pos_right hpos]
      constructor <;> intro h <;> linarith

/- PMC10217192, (1)–(3), (4)–(6)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10217192.1/PMC10217192.1.xml -/

theorem solution_stationary_current (D M m y G : ℝ) (hd : 0 < D) (hm : m ≠ 0) (hg : 0 < G) :
    (1-y-m^2)*m - D*(2*m+m^2*logSlope D M m) = (centerXi D M-y)*m ∧
    (centerXi D M-y)*(1+m*logSlope D M m) +
      G*(m^2-M^2)*((centerXi D M-y)/(G*D)) = 0 := by
  unfold logSlope centerXi
  constructor <;> field_simp <;> ring

theorem solution_modal_change (D M m : ℝ) (hd : 0 < D) (hm : 0 < m) :
    (0 < logSlope D M m ↔ D+m^2 < M^2) ∧
    (logSlope D M m = 0 ↔ D+m^2 = M^2) ∧
    (logSlope D M m < 0 ↔ M^2 < D+m^2) := by
  unfold logSlope
  rw [lt_div_iff₀ (mul_pos hd hm), div_eq_iff (mul_pos hd hm).ne',
    div_lt_iff₀ (mul_pos hd hm)]
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_boundary_loss (G M m : ℝ) (hG : 0 < G) (hm : m^2 < M^2) :
    G*(m^2-M^2) < 0 := mul_neg_of_pos_of_neg hG (sub_neg.mpr hm)

theorem solution_action_gap (v u r : ℝ) :
    (v+u+r)^2/4 - (u*v+u*r) = (v-u+r)^2/4 := by ring

end BioProblems.Proofs.SelfRegulatedStemCellSymmetryBreaking
