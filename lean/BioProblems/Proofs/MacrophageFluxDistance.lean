import BioProblems.Statements.MacrophageFluxDistance

noncomputable section
namespace BioProblems.Proofs.MacrophageFluxDistance
open BioProblems.Statements.MacrophageFluxDistance

theorem solution_direction (x y : ℝ) (hx : x<1) :
    0 < gain x y ↔ x<y := by
  unfold gain
  rw [sub_pos, div_lt_iff₀ (sub_pos.mpr hx)]
  constructor <;> intro h <;> linarith
theorem solution_score (x y : ℝ) (hx : x<1) :
    gain x y = (y-x)/(1-x) := by
  unfold gain
  field_simp [ne_of_gt (sub_pos.mpr hx)]
  ring
theorem solution_extreme (x y : ℝ) (hx : x<1) (lo : -1 ≤ y) (hi : y ≤ 1) :
    1 - 2/(1-x) ≤ gain x y ∧ gain x y ≤ 1 := by
  have h := sub_pos.mpr hx
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) h.le) _,
    sub_le_self _ (div_nonneg (by linarith) h.le)⟩
theorem solution_chord (a b x : ℝ) :
    a^2 + b^2 - 2*a*b*x = (a-b)^2 + 2*a*b*(1-x) := by ring
theorem solution_negative : gain (9/10) (-1) = -19 := by norm_num [gain]

end BioProblems.Proofs.MacrophageFluxDistance
