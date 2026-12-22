import BioProblems.Statements.StarpacDoseRace
open BioProblems.Statements.StarpacDoseRace

namespace BioProblems.Proofs.StarpacDoseRace

/- PMC6595589 · The STARPAC design and rules, Fig. 1, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6595589/ -/
theorem solution_cap (a b c d e : ℕ) (h : a+b+c+d+e = 24)
    (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6) (he : e < 6) :
    4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c ∧ 4 ≤ d ∧ 4 ≤ e ∧
    (a=4 ∨ b=4 ∨ c=4 ∨ d=4 ∨ e=4) := by omega

theorem solution_before_first_event (a b c d : ℕ) (h : ¬stopped 0 a b c d) :
    a+b+c+d ≤ 20 := by unfold stopped at h; omega

theorem solution_higher (a b : ℝ) (h : a < b) :
    (b-0.3)^2 ≤ (a-0.3)^2 ↔ a+b ≤ 0.6 := by
  rw [← sub_nonpos, show (b-0.3)^2-(a-0.3)^2 = (b-a)*(a+b-0.6) by ring]
  constructor
  · intro hx; by_contra! hn; exact (mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)).not_ge hx
  · intro hx; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem solution_tradeoff (p q r : ℝ) (hp' : p < 1)
    (hq' : q < 1) (hr : 0 < r) :
    (1-p)*(1-q)*(1-r) < (1-p)*(1-q) := by
  exact mul_lt_of_lt_one_right (mul_pos (by linarith) (by linarith)) (by linarith)

end BioProblems.Proofs.StarpacDoseRace
