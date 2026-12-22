import BioProblems.Statements.ClonalThresholdKernel

noncomputable section
namespace BioProblems.Proofs.ClonalThresholdKernel
open BioProblems.Statements.ClonalThresholdKernel

theorem solution_residual_floor (n : ℕ) :
    81/2431*(7/12+tailBound n) ≤ leftover (4+n) := by
  induction n with
  | zero => norm_num [leftover,tailBound]
  | succ n ih =>
    have h : tailBound n ≤ 5/12 := by
      unfold tailBound
      have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have ht : 0 < tailBound n := by unfold tailBound; positivity
    have hn : tailBound (n+1)=tailBound n/2 := by
      unfold tailBound
      rw [pow_succ]
      ring
    have hr : leftover (4+(n+1)) = leftover (4+n)/(1+tailBound n/2) := by
      rw [← Nat.add_assoc, leftover, pow_add]
      unfold tailBound
      norm_num
      ring
    rw [hn,hr,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]

theorem solution_defect (n : ℕ) : 1-leftover (4+n) < 99/100 := by
  have h : 0 < tailBound n := by unfold tailBound; positivity
  linarith [solution_residual_floor n]
theorem solution_depth_repair (a x : ℝ) (ha : 0 ≤ a) (hb : a ≤ 3/10)
    (hx : 0 ≤ x) : x*a/(1+a) ≤ (3/13)*x := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hb hx]
theorem solution_no_normalization :
    ¬ Filter.Tendsto (fun n => 1-leftover (4+n)) Filter.atTop (nhds 1) := by
  intro h
  have le : (1:ℝ) ≤ 99/100 :=
    le_of_tendsto h (Filter.Eventually.of_forall fun i => (solution_defect i).le)
  norm_num at le
theorem solution_depth_convergence (x : ℕ → ℝ) (h₀ : x 0=1) (hn : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x (i+1) ≤ (3/13)*x i) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  have bound : ∀ i, x i ≤ ((3:ℝ)/13)^i := by
    intro i
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      rw [pow_succ, mul_comm]
      exact (hs i).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  exact squeeze_zero hn bound (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
theorem solution_threshold_counter (p : ℝ) (hp : p < 1) : (1:ℝ)*p+(1-1)*0 ≠ 1 := by
  linarith
theorem solution_threshold_repair (a b w p : ℝ) (h : b < a) :
    w*a+(1-w)*b=p ↔ w=(p-b)/(a-b) := by
  rw [eq_div_iff (sub_pos.mpr h).ne']
  constructor <;> intro t <;> nlinarith
theorem solution_markers : (1/2:ℝ)+1/2=1 ∧ (1/2:ℝ)+1/2+1/2+1/2≠1 := by norm_num

end BioProblems.Proofs.ClonalThresholdKernel
