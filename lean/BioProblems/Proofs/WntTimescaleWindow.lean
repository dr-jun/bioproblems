import BioProblems.Statements.WntTimescaleWindow
open BioProblems.Statements.WntTimescaleWindow

namespace BioProblems.Proofs.WntTimescaleWindow

/- PMC12823063 · Fig. 4, Fig. 5, Appendix 3 (21)–(41), main (3)–(10) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12823063/ -/
theorem solution_cycle {x y : ℝ} (hx : 0 < x) (hu : x < 1) (_hy : 0 < y) (hv : y < 1) (a : ℝ) :
    y*(1-(1-a)*x)=a ↔ a=y*(1-x)/(1-x*y) := by
  have he : 0 < 1-x*y := by nlinarith
  rw [eq_div_iff he.ne']
  constructor <;> intro h <;> linarith

theorem solution_high_gap {p q d r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hd : 0 < d) (hu : d < 1) (hr : 0 < r) :
    middle r d < fast r d p q ↔ q < (1+r)*p := by
  have he : 0 < 1-d := by linarith
  have eq : fast r d p q - middle r d =
      r*d*(1-d)*((1+r)*p-q)/((d*p+(1-d)*q)*(1+r*(1-d))) := by
    unfold fast middle
    field_simp
    ring
  rw [← sub_pos,eq,div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by positivity),sub_pos]

theorem solution_low_gap {d r h : ℝ} (hd : 0 < d) (hu : d < 1)
    (hr : 0 < r) (hh : 0 < h) :
    hill h (middle r d-1) < d*hill h r ↔ r^2*d < h^2*(1+2*r+r^2*(1-d)) := by
  have he : 0 < 1-d := by linarith
  have e : middle r d-1 = r*d/(1+r*(1-d)) := by
    unfold middle
    field_simp
    ring
  have eq : d*hill h r - hill h (middle r d-1) =
      d*(1-d)*r^2*(h^2*(1+2*r+r^2*(1-d))-r^2*d)/
      ((r^2+h^2)*(r^2*d^2+h^2*(1+r*(1-d))^2)) := by
    rw [e]
    unfold hill
    field_simp
    ring
  rw [← sub_pos,eq,div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by positivity),sub_pos]

theorem solution_limits {p q r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    fast r 0 p q=middle r 0 ∧ fast r 1 p q=middle r 1 := by
  unfold fast middle
  constructor
  · simp [div_self (by positivity : 1+r ≠ 0)]
  · simp [mul_div_cancel_right₀ _ hp.ne']

theorem solution_correct_Hill {h x : ℝ} (hh : 0 < h) :
    0 ≤ hill h x ∧ hill h x < 1 := by
  unfold hill
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith [sq_pos_of_pos hh]

theorem solution_pole :
    (1:ℝ)^2 - 1^2 = 0 ∧ (1:ℝ)^2/(1^2-2^2)<0 ∧ hill 2 1=1/5 := by norm_num [hill]

theorem solution_primitive_origin {r u k : ℝ} (hu : 0 < u) (hk : 0 < k) (_hr : 0 < r) :
    ((1+r)-(1-u)*r)/(1+u*k)=1 ↔ r=k := by
  rw [div_eq_iff (by positivity : 1+u*k ≠ 0)]
  constructor
  · intro h
    apply mul_left_cancel₀ hu.ne'
    linarith
  · rintro rfl
    ring

theorem solution_Hill_order {h u v : ℝ} (hh : 0 < h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    hill h u < hill h v ↔ u < v := by
  unfold hill
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro he
    by_contra! e
    have hd : v^2 ≤ u^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg h)]
  · intro he
    have hd : u^2 < v^2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hd (sq_pos_of_pos hh)]

theorem solution_window_error {m u v x y z e : ℝ}
    (hm : m + 2*e < min u v)
    (hx : |x-m| ≤ e) (hy : |y-u| ≤ e) (hz : |z-v| ≤ e) :
    x < y ∧ x < z := by
  rw [lt_min_iff] at hm
  rw [abs_le] at hx hy hz
  constructor <;> linarith

theorem solution_separation :
    (1:ℝ)/10 + 2*(1/25) < min (1/5) (1/4) := by norm_num

end BioProblems.Proofs.WntTimescaleWindow
