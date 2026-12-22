import BioProblems.Statements.BreastImmunePredictors

noncomputable section
namespace BioProblems.Proofs.BreastImmunePredictors
open BioProblems.Statements.BreastImmunePredictors

theorem solution_scale (t a b k : ℝ) (hk : 0 < k) :
    immune (k*t) (k*a) (k*b) = immune t a b := by
  unfold immune
  rw [← mul_add, ← mul_add, mul_pow, mul_mul_mul_comm k (t+a) k (t+b), ← pow_two]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hk.ne')
theorem solution_effector (t u a b : ℝ) (ht : 0 < t) (hu : t<u) (ha : 0 < a) (hb : 0 < b) :
    immune t a b < immune u a b := by
  have hu0 : 0 < u := ht.trans hu
  unfold immune
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < (u-t)*((a+b)*u*t+a*b*(u+t)) := by
    have : 0 < u-t := sub_pos.mpr hu
    positivity
  linarith
theorem solution_block (g d h r : ℝ) (hh : 0 < h) :
    g-d-h*r < 0 ↔ (g-d)/h < r := by
  rw [div_lt_iff₀ hh]
  constructor <;> intro w <;> linarith
theorem solution_increment : (7:ℝ)/10>6/10 ∧ (7:ℝ)/10-6/10 < 6/10-1/10 := by norm_num
theorem solution_rank : (659:ℕ)>631 ∧ (631:ℕ)>570 ∧ (570:ℕ)>554 ∧ (554:ℕ)>507 := by decide

end BioProblems.Proofs.BreastImmunePredictors
