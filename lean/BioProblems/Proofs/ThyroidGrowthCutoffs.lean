import BioProblems.Statements.ThyroidGrowthCutoffs

noncomputable section
namespace BioProblems.Proofs.ThyroidGrowthCutoffs
open BioProblems.Statements.ThyroidGrowthCutoffs

theorem solution_two_directions :
    (diamEvent 10 13 ∧ ¬volumeEvent (10*8*8) (13*8*8)) ∧
    (¬diamEvent 10 12 ∧ volumeEvent 1000 (12^3)) := by norm_num [diamEvent,volumeEvent]

theorem solution_similarity {d r : ℝ} (h : 0 < d) :
    volumeEvent (d^3) ((r*d)^3) ↔ 3 ≤ 2*r^3 := by
  unfold volumeEvent
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_iff_left₀ (by positivity : 0 < d^3)

theorem solution_diameter {d r : ℝ} (h : 0 < d) :
    diamEvent d (r*d) ↔ 1+3/d ≤ r := by
  unfold diamEvent
  rw [← le_sub_iff_add_le',div_le_iff₀ h]
  constructor <;> intro he <;> linarith

theorem solution_two_visits {t u : ℝ} (h : t < u) (x y : ℝ) :
    numerator t u x y / denom t u = (y-x)/(u-t) := by
  have hd : denom t u = (u-t)^2 := by unfold denom; ring
  unfold numerator
  rw [hd, div_eq_div_iff (pow_ne_zero _ (sub_pos.mpr h).ne') (sub_pos.mpr h).ne']
  ring

theorem solution_printed : (0:ℝ)^2+1^2-(0+1)^2=0 ∧
    denom 0 1 = 1 ∧ numerator 0 1 0 1 = 1 := by norm_num [numerator,denom]

end BioProblems.Proofs.ThyroidGrowthCutoffs
