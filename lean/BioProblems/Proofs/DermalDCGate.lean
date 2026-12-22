import BioProblems.Statements.DermalDCGate
open BioProblems.Statements.DermalDCGate

namespace BioProblems.Proofs.DermalDCGate

/- PMC6643141 · Mathematical model and Model parameters, Eqs 1–5 · https://pmc-oa-opendata.s3.amazonaws.com/PMC6643141.1/PMC6643141.1.xml -/
theorem solution_ambiguous :
    gate 1 2 1 (1/2) 1 ∧ gate 1 2 1 (1/2) (1/2) ∧
    rate (1/4) (1/2) 1 1 1 ≠ rate (1/4) (1/2) 1 1 (1/2) := by
  norm_num [gate,rate]
theorem solution_hole (y cap f g k : ℝ) (h : cap ≤ y) : ¬ gate y cap f g k := by
  simp [gate,not_lt.mpr h]
theorem solution_loss (r d x y : ℝ) (hx : 0 < x) (hr : 0 < r) (hd : 0 < d) (hy : 0 < y) :
    rate r d x y (d*y/x) = -(r*d*y) ∧ rate r d x y (d*y/x) < 0 := by
  have h : rate r d x y (d*y/x) = -(r*d*y) := by unfold rate; field_simp; ring
  exact ⟨h, h.trans_lt (by exact neg_neg_of_pos (by positivity))⟩
theorem solution_balanced (r d x y k : ℝ) (hx : 0 < x) (hr : r < 1) :
    rate r d x y k = 0 ↔ k = d*y/((1-r)*x) := by
  rw [eq_div_iff ((mul_pos (sub_pos.mpr hr) hx).ne' : (1-r)*x ≠ 0)]
  unfold rate
  constructor <;> intro h <;> linarith
theorem solution_cap (r d x y k : ℝ) (hx : 0 < x) (hr : r < 1) :
    rate r d x y (min k (d*y/((1-r)*x))) = min (rate r d x y k) 0 := by
  have hp : 0 < (1-r)*x := mul_pos (sub_pos.mpr hr) hx
  have hb := (solution_balanced r d x y _ hx hr).mpr rfl
  rcases le_total k (d*y/((1-r)*x)) with h|h
  · rw [min_eq_left h,min_eq_left]
    unfold rate at *
    linarith [mul_le_mul_of_nonneg_right h hp.le]
  · rw [min_eq_right h,min_eq_right,hb]
    unfold rate at *
    linarith [mul_le_mul_of_nonneg_right h hp.le]

end BioProblems.Proofs.DermalDCGate
