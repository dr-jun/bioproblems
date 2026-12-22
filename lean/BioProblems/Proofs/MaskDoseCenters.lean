import BioProblems.Statements.MaskDoseCenters
open BioProblems.Statements.MaskDoseCenters

namespace BioProblems.Proofs.MaskDoseCenters

/- PMC13383988 · Dose finding, Statistical Analysis, Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13383988/ -/
theorem solution_left (x : ℝ) :
    doseSegment x (3/20) (1/5) (11/13) (24/25) ↔ x = 257/1480 := by
  constructor
  · intro h
    linarith [h.2.2]
  · rintro rfl
    norm_num [doseSegment]

theorem solution_right (x : ℝ) :
    doseSegment x (1/5) (1/4) (14/17) (21/22) ↔ x = 1123/4900 := by
  constructor
  · intro h
    linarith [h.2.2]
  · rintro rfl
    norm_num [doseSegment]

theorem solution_outside (a b u v x : ℝ) (hab : a < b) (hu : u ≤ v)
    (h : v < 9/10 ∨ 9/10 < u) : ¬doseSegment x a b u v := by
  rintro ⟨ha,hb,he⟩
  rcases h with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu),
               mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu),
               mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)]

theorem solution_rounding : (257:ℚ)/1480 > 1735/10000 ∧
    (257:ℚ)/1480 < 1745/10000 ∧ (1123:ℚ)/4900 > 2285/10000 ∧
    (1123:ℚ)/4900 < 2295/10000 ∧
    (257:ℚ)/1480 - 1123/4900 = -20137/362600 := by norm_num

theorem solution_strict : (2:ℚ)/3 < 11/13 ∧ (11:ℚ)/13 < 9/10 ∧
    (9:ℚ)/10 < 24/25 ∧ (24:ℚ)/25 < 1 ∧ (2:ℚ)/3 < 14/17 ∧
    (14:ℚ)/17 < 9/10 ∧ (9:ℚ)/10 < 21/22 ∧ (21:ℚ)/22 < 1 := by norm_num

end BioProblems.Proofs.MaskDoseCenters
