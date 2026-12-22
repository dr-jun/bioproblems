import BioProblems.Statements.AntigenShieldBounds
open BioProblems.Statements.AntigenShieldBounds

namespace BioProblems.Proofs.AntigenShieldBounds

/- PMC9561977 · §2.3 and §§3.1–3.3, Figs. 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9561977/ -/
theorem solution_extremes (n k m : ℕ) (hk : k ≤ n) (hm : m ≤ n) :
    feasible n k m (k+m-n) ∧ feasible n k m (min k m) ∧
    ∀ x, feasible n k m x ↔ k+m-n ≤ x ∧ x ≤ min k m := by
  unfold feasible
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro x; omega

theorem solution_unique (n k m : ℕ) (hk : k ≤ n) (hm : m ≤ n) :
    k+m-n = min k m ↔ k = 0 ∨ m = 0 ∨ k = n ∨ m = n := by omega

theorem solution_jump : death 60000 - 0.204 = 21/1625 := by norm_num [death]
theorem solution_increase (n m : ℝ) (hn : 0 ≤ n) (h : n < m) :
    death n < death m ∧ death m < 0.225 := by
  have hm := hn.trans h.le
  unfold death
  constructor
  · rw [add_lt_add_iff_right, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    linarith

end BioProblems.Proofs.AntigenShieldBounds
