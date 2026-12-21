import BioProblems.Statements.ErythroidAgeInverse
open BioProblems.Statements.ErythroidAgeInverse

namespace BioProblems.Proofs.ErythroidAgeInverse

/- PMC5093908, Eqs. 1–4, Differential survival in S and non-S RBCs and Figs. S1–S2 · https://doi.org/10.1002/ajh.24449 -/
theorem solution_age (z s : ℕ → ℝ) (a X r : ℝ) (hr : 0 < r) (h : r*z 0=a*X)
    (step : ∀ i, z (i+1)=s i*z i) (n : ℕ) :
    z n = (a*X/r) * ∏ i ∈ Finset.range n, s i := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,mul_one]
    rw [eq_div_iff hr.ne',mul_comm,h]
  | succ n ih =>
    rw [step,ih,Finset.prod_range_succ]
    ring

theorem solution_missing_rate : (2:ℝ)*1 ≠ 1 ∧ (2:ℝ)*(1/2)=1 := by norm_num

theorem solution_full_inverse (r x y : ℝ) (hr : 0 < r) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (y ≤ output r x ↔ threshold r y ≤ x) ∧ (output r x=y ↔ x=threshold r y) := by
  have a : 0 < x+r*(1-x) := by
    rcases lt_or_eq_of_le hx.2 with h|h
    · exact add_pos_of_nonneg_of_pos hx.1 (mul_pos hr (sub_pos.mpr h))
    · rw [h]; norm_num
  have b : 0 < 1-y+r*y := by
    rcases lt_or_eq_of_le hy.1 with h|h
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hy.2) (mul_pos hr h)
    · rw [← h]; norm_num
  unfold output threshold
  rw [le_div_iff₀ a,div_le_iff₀ b,div_eq_iff a.ne',eq_div_iff b.ne']
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_endpoints (r : ℝ) (hr : 0 < r) :
    threshold r 0 = 0 ∧ threshold r 1 = 1 := by simp [threshold,hr.ne']

theorem solution_geometric (A B : ℝ) (ha : 1 < A) (hb : 1 < B) :
    (1-1/A)/(1-1/B) = (A-1)/(B-1)*(B/A) ∧
    (1-1/(2:ℝ))/(1-1/4) ≠ (2-1)/(4-1)*(2/4) := by
  have h : 0 < B-1 := by linarith
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  constructor
  · field_simp
  · norm_num

end BioProblems.Proofs.ErythroidAgeInverse
