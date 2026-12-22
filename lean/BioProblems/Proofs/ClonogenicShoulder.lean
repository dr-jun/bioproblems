import BioProblems.Statements.ClonogenicShoulder
open BioProblems.Statements.ClonogenicShoulder

namespace BioProblems.Proofs.ClonogenicShoulder

/- PMC6636319 · Clonogenic assay, multitarget survival equation, Fig. 4, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6636319/ -/
theorem solution_shoulder {d n : ℝ} (hd : 0 < d) (hn : 0 < n) (x : ℝ) :
    tailLine d n x=1 ↔ x=d*Real.log n := by
  have hh : n * Real.exp (-x/d)=Real.exp (Real.log n + -x/d) := by
    rw [Real.exp_add,Real.exp_log hn]
  rw [tailLine,hh,Real.exp_eq_one_iff]
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_obstruction {d n x : ℝ} (hd : 0 < d) (hn : 0 < n)
    (h : d*(n-1)<x) : tailLine d n x ≠ 1 := by
  rw [ne_eq,solution_shoulder hd hn]
  have ha := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn) hd.le
  linarith

theorem solution_row_one :
    tailLine (920/1000) (4434/1000) (4079/1000) ≠ 1 := by
  apply solution_obstruction <;> norm_num

theorem solution_fraction {a b m n : ℝ} (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) :
    (b/n)/(a/m)=b*m/(n*a) ∧ ((b/n)/(a/m) ≤ 1 ↔ b*m ≤ n*a) := by
  have he : (b/n)/(a/m)=b*m/(n*a) := by field_simp
  rw [he,div_le_iff₀ (by positivity : 0 < n*a)]
  simp

theorem solution_rounding {s u v : ℝ} (hs : 0 ≤ 1-s) (_hu : 0 ≤ u)
    (h : (1-s)^2 ≤ u) (hv : u < (1-v)^2) (hz : v ≤ 1) : v < s := by
  by_contra! hh
  have h2 : (1-v)^2 ≤ (1-s)^2 := by nlinarith
  linarith

theorem solution_tail_coefficient (n : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - (1-x)^n) n 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const (p := n)
    (Or.inl (by norm_num : (1:ℝ)-0 ≠ 0))
  convert! h.const_sub 1 using 1
  norm_num

theorem solution_intercept_monotonic {d n x y : ℝ} (hd : 0 < d) (hn : 0 < n) :
    tailLine d n x < tailLine d n y ↔ y < x := by
  unfold tailLine
  rw [mul_lt_mul_iff_right₀ hn, Real.exp_lt_exp,div_lt_div_iff_of_pos_right hd,neg_lt_neg_iff]

end BioProblems.Proofs.ClonogenicShoulder
