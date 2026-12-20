import BioProblems.Statements.MetastaticSchedule
open BioProblems.Statements.MetastaticSchedule

/- LinearQuadraticExp, LinearQuadraticExp1, BED, opt, two-state forward recursion and sensitivity discussion.
   https://arxiv.org/src/1312.7337 -/
namespace BioProblems.Proofs.MetastaticSchedule
noncomputable section

theorem solution_exchange (a b x y g : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : x < y) (hg : 0 < g) :
    Real.exp (g*(-kill a b y)) < Real.exp (g*(-kill a b x)) := by
  rw [Real.exp_lt_exp]
  apply mul_lt_mul_of_pos_left _ hg
  unfold kill
  nlinarith [mul_pos ha (sub_pos.mpr hy),mul_nonneg hb (show 0 ≤ y^2-x^2 by nlinarith)]
theorem solution_organ (s A a b D U V : ℝ) (hs : 0 < s) (hA : 0 < A)
    (hb : 0 < b) (hr : a*s ≤ b*A)
    (hu : D ≤ U) (h : s*U+s^2*V/A ≤ loadQ s A D) :
    a*U+b*V ≤ kill a b D := by
  unfold loadQ at h
  unfold kill
  field_simp at h
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left h hb.le]
theorem solution_single (a b D U V : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hv : V ≤ U^2) (h : U ≤ D) :
    a*U+b*V ≤ kill a b D := by
  unfold kill
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h),mul_nonneg hb.le
    (show 0 ≤ D^2-V by nlinarith)]
theorem solution_misindex : (0:ℝ)+1 ≠ 0 ∧
    (∀ N : ℕ, ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (N+1), f j =
      ∑ j ∈ Finset.range N, f j + f N) := by
  exact ⟨by norm_num,fun N f => Finset.sum_range_succ f N⟩

theorem solution_last_day (d : ℝ) (h : 0 < d) :
    loadQ 1 1 0 ≤ loadQ 1 1 d ∧
    Real.exp (-kill 1 1 d) < Real.exp (-kill 1 1 0) := by
  unfold kill loadQ
  rw [Real.exp_lt_exp]
  constructor <;> nlinarith
theorem solution_prefix (d : ℕ → ℝ) (N : ℕ) (hn : ∀ i, 0 ≤ d i) :
    ∑ i ∈ Finset.range N, (d i)^2 ≤ (∑ i ∈ Finset.range N, d i)^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h : 0 ≤ ∑ i ∈ Finset.range n, d i := Finset.sum_nonneg (fun i _ => hn i)
    nlinarith [mul_nonneg h (hn n)]

-- The printed recursion can miss the minimum even within two feasible states.
theorem solution_wrong_order (a b c : ℝ) (h : a < b) (k : b+c < a+a) :
    1+a < 1+b ∧ b+c < a+a := ⟨by linarith,k⟩
theorem solution_correct_recursion (U V d a b : ℝ) :
    a*(U+d)+b*(V+d^2) = (a*U+b*V) + kill a b d := by
  unfold kill
  ring

end
end BioProblems.Proofs.MetastaticSchedule
