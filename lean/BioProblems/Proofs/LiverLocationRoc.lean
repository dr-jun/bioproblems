import BioProblems.Statements.LiverLocationRoc
open BioProblems.Statements.LiverLocationRoc

namespace BioProblems.Proofs.LiverLocationRoc

/- PMC5643269 · Fig. 1, Tables 2–3 and ROC thresholds · https://pmc.ncbi.nlm.nih.gov/articles/PMC5643269/ -/
theorem solution_reference (x w p : ℝ) (hw : 0 < w) :
    loc (x-p) w = loc x w - p/w ∧ (loc (x-p) w = loc x w ↔ p=0) := by
  unfold loc
  rw [sub_div]
  simp [hw.ne']

theorem solution_scale (x w c : ℝ) (hc : 0 < c) :
    loc (c*x) (c*w) = loc x w := by
  exact mul_div_mul_left x w hc.ne'

theorem solution_cut (x w h : ℝ) (hw : 0 < w) (_hx : 0 ≤ x)
    (a : ℝ) (ha : 0 ≤ a) (hw' : a < w) :
    (∀ u v : ℝ, x-a ≤ u → u ≤ x+a → w-a ≤ v → v ≤ w+a → h < loc u v) ↔
    h * (w+a) < x-a ∧ h * (w-a) < x-a := by
  constructor
  · intro H
    exact ⟨(lt_div_iff₀ (by linarith : 0 < w+a)).mp (H (x-a) (w+a) le_rfl (by linarith) (by linarith) le_rfl),
      (lt_div_iff₀ (by linarith : 0 < w-a)).mp (H (x-a) (w-a) le_rfl (by linarith) le_rfl (by linarith))⟩
  · rintro ⟨hp,hm⟩ u v h1 _ h2 h3
    refine (lt_div_iff₀ (by linarith : 0 < v)).mpr ?_
    rcases le_total 0 h with hh|hh
    · linarith [mul_le_mul_of_nonneg_left h3 hh]
    · linarith [mul_le_mul_of_nonpos_left h2 hh]

theorem solution_right_medial :
    (28:ℝ)/35 > 5/16 ∧ (7:ℝ)/8 > 2/10 ∧
    (8:ℝ)/10 > 1/8 ∧ (43:ℝ)/57 > 5/19 ∧ (11:ℝ)/13 > 3/14 := by norm_num

theorem solution_rounding_unique (n i j r : ℤ) (_hn : 0 < n) (hm : n < 1000)
    (hi : |2000*i-2*r*n| ≤ n) (hj : |2000*j-2*r*n| ≤ n) : i=j := by
  rw [abs_le] at hi hj
  omega

theorem solution_coordinates (x w p z : ℝ) (hw : 0 < w) :
    loc (x-p) w > z - p/w ↔ loc x w > z := by
  rw [(solution_reference x w p hw).1, gt_iff_lt, sub_lt_sub_iff_right]
theorem solution_convention :
    loc 8 10 > 0.643 ∧ loc (8-2) 10 < 0.643 ∧ loc (8-2) 10 > 0.643-2/10 := by
  norm_num [loc]

end BioProblems.Proofs.LiverLocationRoc
