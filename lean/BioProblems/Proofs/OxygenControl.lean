import BioProblems.Statements.OxygenControl

namespace BioProblems.Proofs.OxygenControl
open BioProblems.Statements.OxygenControl

theorem solution_consumption (A k u z : ℝ) (hk : 0 < k) (hz : 0 ≤ z) :
    HasDerivAt (fee A k u) (A*u*k/(k+z)^2) z := by
  unfold fee
  convert ((hasDerivAt_id' z).const_mul (A*u)).div ((hasDerivAt_id' z).const_add k)
    (show k+z ≠ 0 by positivity) using 1 <;> first | rfl | ring

theorem solution_general_coefficient :
    (1/10 : ℝ) / (1/10+1)^2 = 10/121 ∧ (1:ℝ)/(1/10+1)^2 = 100/121 ∧
    (10/121 : ℝ) ≠ 100/121 := by norm_num

theorem solution_switch (g x : ℝ) :
    minimumSwitch g x ↔ 0 ≤ x ∧ x ≤ 1 ∧ (0 < g → x=0) ∧ (g < 0 → x=1) := by
  constructor
  · rintro ⟨hl,hu,h⟩
    exact ⟨hl,hu,fun hp => by nlinarith [h 0 le_rfl (by norm_num)],
      fun hn => by nlinarith [h 1 (by norm_num) le_rfl]⟩
  · rintro ⟨hl,hu,hp,hn⟩
    refine ⟨hl,hu,?_⟩
    intro y hy hy'
    rcases lt_trichotomy g 0 with h|h|h
    · rw [hn h]; exact mul_nonneg_of_nonpos_of_nonpos h.le (by linarith)
    · simp [h]
    · rw [hp h,sub_zero]; exact mul_nonneg h.le hy

theorem solution_budget {ι : Type*} [Fintype ι] (g w x y : ι → ℝ) (l B : ℝ)
    (hl : 0 ≤ l) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, minimumSwitch (g i+l) (x i))
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (he : l*(B-∑ i, w i*x i) = 0) (hc : ∑ i, w i*y i ≤ B) :
    ∑ i, w i*g i*x i ≤ ∑ i, w i*g i*y i := by
  have step : ∀ i, w i*g i*x i + l*(w i*x i) ≤ w i*g i*y i+l*(w i*y i) := by
    intro i
    linarith [mul_nonneg (hw i) ((hx i).2.2 _ (hy i).1 (hy i).2)]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at H
  linarith [mul_le_mul_of_nonneg_left hc hl]

theorem solution_rate_floor (s b z : ℝ) (hs : 0 < s) (hb : 0 < b) (hu : b ≤ 1)
    (hz : 0 ≤ z) :
    0 < s*b ∧ s*b ≤ s*(z+b*(1-z)) := by
  refine ⟨mul_pos hs hb,mul_le_mul_of_nonneg_left ?_ hs.le⟩
  nlinarith

theorem solution_zero_floor (s : ℝ) : ¬ ∃ r : ℝ, 0 < r ∧
    ∀ z : ℝ, 0 ≤ z → r ≤ s*(z+0*(1-z)) := by
  rintro ⟨r,hr,h⟩
  linarith [h 0 le_rfl]

end BioProblems.Proofs.OxygenControl
