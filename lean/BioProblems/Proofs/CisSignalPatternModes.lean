import BioProblems.Statements.CisSignalPatternModes

noncomputable section
namespace BioProblems.Proofs.CisSignalPatternModes
open BioProblems.Statements.CisSignalPatternModes

theorem solution_switch (m e r l : ℝ) (hm : 0 ≤ m) (hr : 0 < r) (hl : 0 < l) :
    signal m e r l < m/(1+m) ↔ e < m/(1+m) := by
  have h : 0 < 1+m := by linarith
  have d : 0 < 1+m+r*l := by positivity
  unfold signal
  rw [div_lt_div_iff₀ d h,lt_div_iff₀ h]
  conv_rhs => rw [← mul_lt_mul_iff_of_pos_right (mul_pos hr hl)]
  constructor <;> intro t <;> nlinarith
theorem solution_neutral (m e r l : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (h : e*(1+m)=m) : signal m e r l=m/(1+m) := by
  unfold signal
  have hm' : 0 < 1+m := by linarith
  apply (div_eq_div_iff (by positivity : 1+m+r*l ≠ 0) hm'.ne').2
  linear_combination r*l*h
theorem solution_saturated (m r l : ℝ) (hm : 0 ≤ m) (hr : 0 < r) (hl : 0 < l) :
    signal m 1 r l > m/(1+m) := by
  unfold signal
  rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hr hl]
theorem solution_all_roots (l : ℝ) :
    nullcline l=0 ↔ l=1/10 ∨ l=1/5 ∨ l=1/2 := by
  have h : nullcline l= -100*((l-1/10)*((l-1/5)*(l-1/2))) := by unfold nullcline; ring
  rw [h]
  simp only [mul_eq_zero,sub_eq_zero]
  norm_num
theorem solution_mode (u v w : ℝ) (hv : 0 < v) :
    (-1)*(-v)-u*(v*w)<0 ↔ 1<w*u := by
  conv_rhs => rw [← mul_lt_mul_iff_of_pos_left hv]
  constructor <;> intro h <;> nlinarith
theorem solution_lattice (x y s t : ℝ) (ha : x^2+s^2=1) (hb : y^2+t^2=1) :
    -(1/2) ≤ (x+y+x*y+s*t)/3 := by
  nlinarith [sq_nonneg (1+x+y),sq_nonneg (s+t)]

end BioProblems.Proofs.CisSignalPatternModes
