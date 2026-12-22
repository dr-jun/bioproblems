import BioProblems.Statements.ParentMetaboliteResidence

noncomputable section
namespace BioProblems.Proofs.ParentMetaboliteResidence
open BioProblems.Statements.ParentMetaboliteResidence

theorem solution_total (u a b c d e f : ℝ) :
    (u-a)+(a-b)+(b-c)+(c-d+e-f)+(d-e)=u-f := by ring
theorem solution_area (D V CL I : ℝ) (hv : 0 < V) (hc : 0 < CL)
    (h : CL/V*I=D) : I/V = D/CL := by
  rw [← h]
  field_simp
theorem solution_swap (a b c d e f x : ℝ) :
    den a b c d e f x = den c b a d e f x ∧ a*b*c=c*b*a := by
  unfold den
  constructor <;> ring
theorem solution_decay (d e f : ℝ) (hd : 0<d) (he : 0<e) (hf : 0<f) :
    0 < (d+e+f)^2-4*e*f ∧ (d+e+f)^2-4*e*f < (d+e+f)^2 := by
  constructor
  · nlinarith [sq_nonneg (e-f),mul_pos hd (add_pos he hf),sq_pos_of_pos hd]
  · nlinarith [mul_pos he hf]
theorem solution_range_error : ¬ ((608:ℕ) ≤ 1794 ∧ (1794:ℕ) ≤ 350) ∧
    ¬ ((350:ℕ) ≤ 1794 ∧ (1794:ℕ) ≤ 608) := by decide
theorem solution_correct_interval (a m b : ℝ) :
    a ≤ m ∧ m ≤ b ↔ 0 ≤ m-a ∧ 0 ≤ b-m := by constructor <;> intro h <;> constructor <;> linarith

end BioProblems.Proofs.ParentMetaboliteResidence
