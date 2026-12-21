import BioProblems.Statements.StemDelayBand
open BioProblems.Statements.StemDelayBand

namespace BioProblems.Proofs.StemDelayBand

/- eq:one-ge-circuit, Figures 1c–d and 2, text following Figure 2 · https://arxiv.org/abs/1306.2538 -/
theorem solution_straddle (l u e high : ℝ) (hl : l < u)
    (hmin : l ≤ e ∨ high ≤ l) (hmax : u = 0 ∨ e ≤ u ∧ u ≤ high)
    (hn : 0 ≤ l) : straddles l u e := by
  unfold straddles
  rcases hmax with h|h
  · linarith
  exact ⟨hmin.resolve_right (by linarith [h.2]),h.1⟩

theorem solution_no_band (l u l' u' e : ℝ) (a : straddles l u e)
    (b : straddles l' u' e) (sep : u < l') : False :=
  (not_lt_of_ge (le_trans b.1 a.2)) sep

theorem solution_feedback (a b k : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (h : a < b) :
    a / (k+a) < b / (k+b) := by
  have hb := lt_of_le_of_lt ha h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right h hk]

end BioProblems.Proofs.StemDelayBand
