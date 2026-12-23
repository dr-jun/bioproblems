import BioProblems.Statements.LungAntibodyFrontier
open BioProblems.Statements.LungAntibodyFrontier

namespace BioProblems.Proofs.LungAntibodyFrontier

/- PMC12848809 · Methods, Basic analysis Table 3, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12848809/ -/
theorem solution_intermediate (t c a b i j w : ℝ)
    (ht : 0 < t) (h : t < c) (ha : a = t*i) (hb : b = c*j) (hij : j < i) :
    gain w t a < max 0 (gain w c b) := by
  unfold gain
  rcases lt_or_ge w i with hw|hw
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    nlinarith
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hw),
      mul_pos (ht.trans h) (sub_pos.mpr hij)]

theorem solution_cut (c j w : ℝ) (hc : 0 < c) :
    (0 < gain w c (c*j) ↔ j < w) ∧ (gain w c (c*j) = 0 ↔ w = j) ∧
    (gain w c (c*j) < 0 ↔ w < j) := by
  rw [show gain w c (c*j) = (w-j)*c by unfold gain; ring]
  refine ⟨?_,?_,?_⟩
  · rw [mul_pos_iff_of_pos_right hc, sub_pos]
  · simp [hc.ne', sub_eq_zero]
  · constructor
    · intro hn
      by_contra! he
      exact not_lt_of_ge (mul_nonneg (sub_nonneg.mpr he) hc.le) hn
    · exact fun h => mul_neg_of_neg_of_pos (sub_neg.mpr h) hc

theorem solution_rounded (t c a b i j : ℝ) (ha : 12268 ≤ a) (ha' : a ≤ 12270)
    (hb : 22242 ≤ b) (hi : 195660 ≤ i) (hj : 164982 ≤ j) (hj' : j ≤ 164984)
    (ht : a = t*i) (hc : b = c*j) :
    0 < t ∧ t < c ∧ gain 287247 t a < gain 287247 c b ∧ 0 < gain 287247 c b := by
  have tp : 0 < t := by by_contra! hn; nlinarith
  have cp : 0 < c := by by_contra! hn; nlinarith
  have tm : t < 1/10 := by nlinarith
  have cm : 1/10 < c := by nlinarith
  have g := solution_intermediate t c a b i j 287247 tp (tm.trans cm) ht hc (by linarith)
  have z : 0 < gain 287247 c b := by unfold gain; nlinarith
  rw [max_eq_right z.le] at g
  exact ⟨tp,tm.trans cm,g,z⟩

theorem solution_literal_counter :
    (1.1 : ℝ) - 1.1 ≠ 0.1 ∧ (1.2 : ℝ) - 1.1 = 0.1 ∧
    (22243 : ℝ)/(1.2-1.1) = 222430 ∧ (222430 : ℝ) ≠ 164983 ∧
    gain 287247 0 12269 < 0 ∧ 0 < gain 287247 (1.2-1.1) 22243 := by
  norm_num [gain]

theorem solution_round_only : gain 287247 (1.16-1.14) 22243 < 0 ∧
    0 < gain 287247 (1.2-1.1) 22243 := by norm_num [gain]

theorem solution_extended (t c a b i j : ℝ)
    (ht : 0 < t) (h : t < c) (ha : a = t*i) (hb : b = c*j) (hij : j < i) :
    0 < t/c ∧ t/c < 1 ∧ t/c*c = t ∧ t/c*b < a := by
  have hc := ht.trans h
  refine ⟨by positivity, (div_lt_one hc).mpr h, div_mul_cancel₀ t hc.ne', ?_⟩
  rw [hb, ← mul_assoc, div_mul_cancel₀ t hc.ne',ha]
  exact mul_lt_mul_of_pos_left hij ht

end BioProblems.Proofs.LungAntibodyFrontier
