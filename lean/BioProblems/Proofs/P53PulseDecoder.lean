import BioProblems.Statements.P53PulseDecoder
open BioProblems.Statements.P53PulseDecoder

namespace BioProblems.Proofs.P53PulseDecoder

/- PMC6761572 · Fig. 3 and delayed Hill transcription model in Methods · https://pmc.ncbi.nlm.nih.gov/articles/PMC6761572/ -/
theorem solution_sign (a b x : ℝ) :
    135*x^15*(b+x^14)-40*x^14*(a+x^15)=x^14*bracket a b x := by
  unfold bracket
  ring
theorem solution_increase (a b x y : ℝ) (hb : 0 < b) (hx : 0 ≤ x) (h : x < y) :
    bracket a b x < bracket a b y := by
  unfold bracket
  linarith [pow_le_pow_left₀ hx h.le 15, mul_lt_mul_of_pos_left h hb]
theorem solution_crossover (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃! x : ℝ, 0 < x ∧ bracket a b x = 0 := by
  let m := (40*a+1)/(135*b)
  have hm : 0 < m := by unfold m; positivity
  have hz : bracket a b 0 < 0 := by simp [bracket]; linarith
  have ht : 0 ≤ bracket a b m := by
    have he : 135*b*m = 40*a+1 := by unfold m; field_simp
    unfold bracket
    rw [he]
    linarith [show 0 < m^15 by positivity]
  have hc : Continuous (bracket a b) := by unfold bracket; fun_prop
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hm.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (bracket a b 0) (bracket a b m) from ⟨hz.le,ht⟩)
  have hp : 0 < x := lt_of_le_of_ne hx.1 (by intro e; rw [← e] at hxe; exact hz.ne hxe)
  refine ⟨x, ⟨hp,hxe⟩, ?_⟩
  rintro y ⟨hy,he⟩
  rcases lt_trichotomy y x with h|h|h
  · linarith [solution_increase a b y x hb hy.le h]
  · exact h
  · linarith [solution_increase a b x y hb hp.le h]
theorem solution_bracket_at (p : ℕ) (hp : p=2 ∨ p=3) :
    (p*(95*p^7+135*490^7)^2 < 1600*407^15 ↔ p=2) ∧
    (1600*407^15 < p*(95*p^7+135*490^7)^2 ↔ p=3) := by
  rcases hp with rfl | rfl <;> norm_num
theorem solution_cycle (k u v y : ℝ) (h : u*v < 1) :
    let peak := k*(1-u)/(1-u*v)
    u*v*y+k*(1-u)-peak=u*v*(y-peak) := by
  dsimp
  have hd : 0 < 1-u*v := sub_pos.mpr h
  field_simp
  ring

end BioProblems.Proofs.P53PulseDecoder
