import BioProblems.Statements.FluoresceinBathBalance

noncomputable section
namespace BioProblems.Proofs.FluoresceinBathBalance
open BioProblems.Statements.FluoresceinBathBalance

theorem solution_units :
    (28:ℝ) < 1000*11.7/412.3 ∧ (1000:ℝ)*11.7/412.3 < 28.5 ∧
    (1000:ℝ)*11.75/412.25 < 35.5 ∧ (2:ℝ)*0.1/412.3=2/4123 := by norm_num

theorem solution_dominates (c : ℝ) (hc : 0 < c) :
    load 413.5 11.7 c < load 649.4 4.4 c := by
  rw [load,load,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem solution_monotone (a k v x y : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hv : 0 < v) (hx : 0 ≤ x) (h : x < y) : mass a k v x < mass a k v y := by
  have hy := hx.trans_lt h
  unfold mass load
  apply add_lt_add (mul_lt_mul_of_pos_left h hv)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (mul_pos ha hk) (sub_pos.mpr h)]

theorem solution_positive (a k v m : ℝ) (hk : 0 < k) (hv : 0 < v) (hm : 0 < m) :
    0 < crossing k a v m := by
  have he := Real.sq_sqrt (show 0 ≤ (v*k+a-m)^2+4*v*m*k by positivity)
  have hn := Real.sqrt_nonneg ((v*k+a-m)^2+4*v*m*k)
  unfold crossing
  apply div_pos _ (by positivity)
  nlinarith [show 0 < 4*v*m*k by positivity]

theorem solution_balance (a k v m : ℝ) (hk : 0 < k) (hv : 0 < v) (hm : 0 < m) :
    mass a k v (crossing k a v m) = m := by
  have hp := solution_positive a k v m hk hv hm
  have eq : v*(crossing k a v m)^2+(v*k+a-m)*crossing k a v m=m*k := by
    unfold crossing
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (v*k+a-m)^2+v*k*m*4 by positivity)]
  unfold mass load
  rw [← eq_sub_iff_add_eq',div_eq_iff (by positivity : crossing k a v m+k ≠ 0)]
  linarith

theorem solution_unique (a k v m : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hv : 0 < v) (hm : 0 < m) :
    ∃! c : ℝ, 0 ≤ c ∧ mass a k v c = m := by
  have hx := solution_positive a k v m hk hv hm
  have he := solution_balance a k v m hk hv hm
  refine ⟨_,⟨hx.le,he⟩,?_⟩
  rintro y ⟨hy,e⟩
  rcases lt_trichotomy y (crossing k a v m) with h|h|h
  · linarith [solution_monotone a k v y _ ha hk hv hy h]
  · exact h
  · linarith [solution_monotone a k v _ y ha hk hv hx.le h]

theorem solution_time (A b x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    (x*delay A b x-y*delay A b y)/(x-y) = b := by
  rw [div_eq_iff (sub_ne_zero.mpr hne)]
  unfold delay
  field_simp
  ring

end BioProblems.Proofs.FluoresceinBathBalance
