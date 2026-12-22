import BioProblems.Statements.ImmuneResponseSuperposition

noncomputable section
namespace BioProblems.Proofs.ImmuneResponseSuperposition
open BioProblems.Statements.ImmuneResponseSuperposition

theorem solution_ratio (a b c d u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    mix a b u / mix c d v = (a/c)*(b/d)/(u/v) := by
  unfold mix
  field_simp

theorem solution_rank (a b c d u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    mix c d v < mix a b u ↔ c*d*u < a*b*v := by
  exact div_lt_div_iff₀ hv hu

theorem solution_new_mode :
    (3:ℝ)<4 ∧ mix 4 1 1 < mix 3 3 1 ∧ mix 1 4 1 < mix 3 3 1 ∧
    mix 3 3 1 / 3 < mix 4 1 1 := by norm_num [mix]

theorem solution_identifiable (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Real.exp a*p / (Real.exp b*q) = p/q ↔ a=b := by
  rw [div_eq_div_iff (mul_pos (Real.exp_pos _) hq).ne' hq.ne']
  constructor
  · intro e
    apply Real.exp_injective
    apply mul_right_cancel₀ (mul_pos hp hq).ne'
    linarith
  · intro h
    rw [h]; ring

end BioProblems.Proofs.ImmuneResponseSuperposition
