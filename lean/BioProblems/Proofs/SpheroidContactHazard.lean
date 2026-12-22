import BioProblems.Statements.SpheroidContactHazard
open BioProblems.Statements.SpheroidContactHazard

namespace BioProblems.Proofs.SpheroidContactHazard

/- PMC9747056, induction, parameter sensitivity and discrepancy equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC9747056/ -/
theorem solution_contacts (c p q : ℝ) : (1-induced c p)*(1-induced c q)=1-induced c (p+q) := by
  simp only [induced,sub_sub_cancel,← Real.exp_add,mul_add]

theorem solution_aggregate (c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.range n, (1-induced c (f i)))=1-induced c (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.prod_empty, Finset.sum_empty]; simp [induced]
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ,ih,solution_contacts]

theorem solution_rescale (c q r : ℝ) (hr : 0 < r) :
    induced (r*c) (q/r)=induced c q := by
  unfold induced
  rw [show -(r*c)*(q/r) = -c*q by field_simp]

theorem solution_signed_counter :
    ((1:ℝ)-11/10)/|1-11/10| * (11/10)/(11/10) = -1 ∧
    ((1:ℝ)-9/10)/|1-9/10| * (9/10)/(9/10) = 1 := by norm_num

theorem solution_signed_slope (x y b : ℝ) (hx : 0<x) (hy : 0<y) (hb : b≠1) :
    (b*y-y)/(b*x-x)*(x/y)=1 := by
  have h : b*x-x ≠ 0 := by rw [← sub_one_mul]; exact mul_ne_zero (sub_ne_zero.mpr hb) hx.ne'
  field_simp

end BioProblems.Proofs.SpheroidContactHazard
