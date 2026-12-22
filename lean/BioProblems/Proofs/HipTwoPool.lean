import BioProblems.Statements.HipTwoPool

namespace BioProblems.Proofs.HipTwoPool
open BioProblems.Statements.HipTwoPool

theorem solution_interlace (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < poly a b c 0 ∧ poly a b c (a+b) < 0 ∧ 0 < poly a b c (a+b+c) := by
  unfold poly
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_pos ha hc, mul_pos hb hc]

theorem solution_weight (u v r : ℝ) (h : v < r) (j : r < u) :
    let w := (r-v)/(u-v)
    0 < w ∧ w < 1 ∧ w*u+(1-w)*v=r := by
  have hp : 0 < u-v := by linarith
  dsimp
  refine ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem solution_decrease (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : w < 1) : StrictAnti (mix u v w) := by
  intro x y hxy
  unfold mix
  apply add_lt_add
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hw
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (by linarith)

theorem solution_interval (f : ℝ → ℝ) (ha : StrictAnti f) (hp : ∀ t, 0 < f t)
    (T d L H : ℝ) (ht : 0 ≤ T) (hd : 0 < d) :
    (∀ t ∈ Set.Icc (0:ℝ) T, L < d*f t ∧ d*f t ≤ H) ↔ L/f T < d ∧ d ≤ H/f 0 := by
  rw [div_lt_iff₀ (hp T), le_div_iff₀ (hp 0)]
  constructor
  · intro h
    exact ⟨(h T ⟨ht,le_rfl⟩).1,(h 0 ⟨le_rfl,ht⟩).2⟩
  · intro h t ht'
    exact ⟨h.1.trans_le (mul_le_mul_of_nonneg_left (ha.antitone ht'.2) hd.le),
      (mul_le_mul_of_nonneg_left (ha.antitone ht'.1) hd.le).trans h.2⟩

theorem solution_repeat (x y d b : ℝ) :
    (2*d)*x+(2*b)*y = 2*(d*x+b*y) := by ring

end BioProblems.Proofs.HipTwoPool
