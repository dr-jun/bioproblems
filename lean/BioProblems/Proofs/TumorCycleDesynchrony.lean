import BioProblems.Statements.TumorCycleDesynchrony

namespace BioProblems.Proofs.TumorCycleDesynchrony

/- PMC10313040 · Eqs. (1)–(5), Figs. 2–3, S2–S4 and period variability · https://pmc.ncbi.nlm.nih.gov/articles/PMC10313040/ -/
open BioProblems.Statements.TumorCycleDesynchrony

theorem solution_period_shift (p e : ℝ) :
    mid p e - center p e=e/3 ∧ (mid p e=center p e ↔ e=0) := by
  unfold mid center
  exact ⟨by ring,by constructor <;> intro h <;> linarith⟩

theorem solution_corrected (a p e : ℝ) : dna a (mid p e) (mid p e)=3*a/2 := by
  simp [dna]
  ring

theorem solution_monotone (a m t s : ℝ) (ha : 0 < a) (h : t < s) :
    dna a t m < dna a s m := by
  unfold dna
  apply mul_lt_mul_of_pos_left _ ha
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_right (Real.exp_lt_exp.mpr (by linarith)) _

theorem solution_cut_invariance (hi lo y : ℝ) :
    spread (hi-y) (lo-y)=spread hi lo := by unfold spread; ring

theorem solution_stability (hi lo u v e : ℝ) (h : |hi-u| ≤ e) (k : |lo-v| ≤ e) :
    |spread hi lo - spread u v| ≤ 2*e := by
  unfold spread
  rw [abs_le] at h k ⊢
  constructor <;> linarith

theorem solution_equal_moments :
    ((1:ℝ)+3)/2=1/3+2/2+4/6 ∧ ((1:ℝ)^2+3^2)/2=1^2/3+2^2/2+4^2/6 ∧
    (3:ℕ)%1=0 ∧ (3:ℕ)%3=0 ∧ (3:ℕ)%2 ≠ 0 ∧ (3:ℕ)%4 ≠ 0 := by norm_num

theorem solution_return (F : ℝ → ℝ → ℝ) (p t : ℝ)
    (h : ∀ x y : ℝ, F (x+p) y = F x y) (n : ℕ) (z : ℝ) :
    F (t+n*p) z - F t z = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,h]
    exact ih

theorem solution_phase_bound (d t V : ℝ) (ht : 0 < t)
    (h : |d| * t ≤ V) : -V/t ≤ d ∧ d ≤ V/t := by
  rw [neg_div,← abs_le]
  exact (le_div_iff₀ ht).mpr h

theorem solution_two_slices (a b c d x y s t : ℝ)
    (ha : |a-x| ≤ s) (hb : |b-x| ≤ t)
    (hc : |c-y| ≤ s) (hd : |d-y| ≤ t) :
    spread (a-b) (c-d) ≤ 2*(s+t) := by
  unfold spread
  rw [abs_le] at ha hb hc hd
  linarith

end BioProblems.Proofs.TumorCycleDesynchrony
