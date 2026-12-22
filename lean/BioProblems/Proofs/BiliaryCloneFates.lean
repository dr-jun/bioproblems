import BioProblems.Statements.BiliaryCloneFates

namespace BioProblems.Proofs.BiliaryCloneFates

/- PMC4951195 · Figs. 4, 6 and 7a–f, Modeling and parameters · https://pmc.ncbi.nlm.nih.gov/articles/PMC4951195/ -/
open BioProblems.Statements.BiliaryCloneFates

theorem solution_fates (r s : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (hl : -1 ≤ s) (hh : s ≤ 1) :
    0 ≤ r*(1+s) ∧ 0 ≤ 1-2*r ∧ 0 ≤ r*(1-s) ∧ r*(1+s)+(1-2*r)+r*(1-s)=1 :=
  ⟨mul_nonneg hr (by linarith), by linarith, mul_nonneg hr (by linarith), by ring⟩

theorem solution_extinction (m r s x : ℝ) (hm : 0 < m) (hr : 0 < r) :
    offspring m r s x 1 = x ↔ x = 1 ∨ (1+s)*x = 1-s := by
  rw [← sub_eq_zero, show offspring m r s x 1-x=m*r*((x-1)*((1+s)*x-(1-s))) by
    unfold offspring; ring, mul_eq_zero, or_iff_right (mul_pos hm hr).ne', mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

theorem solution_means (a b : ℝ) (n : ℕ) :
    (a-b)*mix a b n = a^n-b^n := by
  induction n with
  | zero => simp [mix]
  | succ n ih =>
    rw [mix, pow_succ, pow_succ]
    linear_combination b*ih

theorem solution_coincident (a : ℝ) (n : ℕ) :
    mix a a (n+1) = (n+1:ℝ)*a^n := by
  induction n with
  | zero => simp [mix]
  | succ n ih =>
    rw [mix, ih, pow_succ, Nat.cast_succ]
    ring

theorem solution_reported : offspring (7/40) (3/20) (3/50) (47/53) 1 = 47/53 ∧
    (47/53:ℝ) < 1 := by norm_num [offspring]

theorem solution_losses (m r s x l : ℝ) :
    l+(1-l)*offspring m r s x 1 - x =
      (x-1)*((1-l)*m*r*((1+s)*x-1+s)-l) := by unfold offspring; ring

end BioProblems.Proofs.BiliaryCloneFates
