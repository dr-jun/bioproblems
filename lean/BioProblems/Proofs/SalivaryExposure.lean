import BioProblems.Statements.SalivaryExposure

namespace BioProblems.Proofs.SalivaryExposure
open BioProblems.Statements.SalivaryExposure

theorem solution_average (a b t : ℝ) (ht : 0 < t) :
    a/t < (a+b)/(2*t) ↔ a < b := by
  rw [div_lt_div_iff₀ ht (by positivity)]
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_right (show a*t < b*t by linarith) ht.le
  · linarith [mul_lt_mul_of_pos_right h ht]

theorem solution_weights (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    salivaryChange (a*x+b*y) (a+b) =
    (a*salivaryChange (a*x) a+b*salivaryChange (b*y) b)/(a+b) := by
  have := add_pos ha hb
  unfold salivaryChange
  field_simp
  ring

theorem solution_pairing (x y a b : ℝ) (hx : x < y) (ha : a < b) :
    x*b+y*a < x*a+y*b := by nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr ha)]

theorem solution_three_points (f : ℝ → ℝ) (h : ℝ) (hn : h ≠ 0) :
    let g := fun t => f t + h*(t-2)*(t-4)*(t-8)
    g 2=f 2 ∧ g 4=f 4 ∧ g 8=f 8 ∧ g 10 ≠ f 10 := by
  dsimp
  refine ⟨by ring,by ring,by ring,?_⟩
  intro he
  apply hn
  linarith

theorem solution_summary (a b : ℝ) (ha : 0 < a) (hp : 1 ≤ a*b) (hm : a ≤ b) :
    (a*b)*(a/b)=a^2 ∧ (a*b)/(a/b)=b^2 ∧ 1 ≤ a*b ∧ a/b ≤ 1 := by
  have hb := ha.trans_le hm
  refine ⟨?_,?_,hp,(div_le_one hb).mpr hm⟩ <;> field_simp

theorem solution_table :
    (0.9:ℝ)*1.1<1 ∧ (0.91:ℝ)*1.1≥1 ∧ (1.1:ℝ)*1.9>2 := by norm_num

end BioProblems.Proofs.SalivaryExposure
