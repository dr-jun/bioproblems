import BioProblems.Statements.RefusalDilution
open BioProblems.Statements.RefusalDilution

namespace BioProblems.Proofs.RefusalDilution

/- PMC5000409 · Table 1, Analysis methods, Simulation procedure, Discussion of 2SPS/2SRI · https://pmc.ncbi.nlm.nih.gov/articles/PMC5000409/ -/
theorem solution_itt (p q yc yt yr : ℝ) :
    uptake p q*yt+(1-uptake p q)*yr-(uptake p q*yc+(1-uptake p q)*yr) =
    uptake p q*(yt-yc) := by ring

theorem solution_divisor {r : ℝ} (h : r < 1) (e : ℝ) :
    (1-r)*e/(1-r)=e := by rw [div_eq_iff (sub_pos.mpr h).ne',mul_comm]

theorem solution_wrong {r e : ℝ} (hr : 0 < r) :
    (1-r)*e/r=e ↔ r=1/2 ∨ e=0 := by
  rw [div_eq_iff hr.ne']
  have eq : (1-r)*e-e*r=(1-2*r)*e := by ring
  rw [← sub_eq_zero,eq,mul_eq_zero]
  exact or_congr (by constructor <;> intro h <;> linarith) Iff.rfl

theorem solution_pp (u yc yt yr : ℝ) :
    yt-(u*yc+(1-u)*yr) = (yt-yc)+(1-u)*(yc-yr) := by ring

theorem solution_risk {a b u r : ℝ} (_ha : 0 < a) (_hb : 0 < b)
    (hu : 0 < u) (hr : 0 < r) (h : a < b) :
    a < (u*a+r*b)/(u+r) ∧ (u*a+r*b)/(u+r) < b := by
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem solution_power {r n : ℝ} (hr : 0 < r) (hu : r < 1) (hn : 0 < n) :
    (1-r)^2*n < n ∧ n < n/(1-r)^2 ∧ (1-r)^2*(n/(1-r)^2)=n := by
  have h : 0 < 1-r := by linarith
  have l : (1-r)^2 < 1 := by nlinarith
  have hc := mul_lt_mul_of_pos_right l hn
  rw [lt_div_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith,by field_simp⟩

theorem solution_logscale (u v y₀ y₁ : ℝ) (h : u ≠ 0)
    (hc : v*u=y₁-y₀) : v=(y₁-y₀)/u := (eq_div_iff h).mpr hc

theorem solution_short_horizon {p q u : ℝ} (hq : 0 < q) (hp : 0 < p) (hu : 0 < u)
    (he : u < 1) : u < (p*u+q)/(p+q) ∧ (p*u+q)/(p+q) < 1 := by
  simpa using solution_risk hu (by norm_num : (0:ℝ)<1) hp hq he

theorem solution_conditional_risk {h m u : ℝ} (hh : 0 < h) (hm : 0 < m) (hu : 0 < u) :
    h*u/(h*u+m)=h/(h+m) ↔ u=1 := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have v : 0 < h*m := by positivity
  conv_rhs => rw [← mul_right_inj' v.ne']
  constructor <;> intro h1 <;> linarith

theorem solution_correct_hazard {p m h b : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hb : 0 < b) (he : p=h*b/(h*b+m)) : p*m/((1-p)*h)=b := by
  rw [he]
  have h1 : 0 < 1 - h*b/(h*b+m) := by
    rw [sub_pos,div_lt_one (by positivity)]
    linarith
  rw [div_eq_iff (by positivity : (1-h*b/(h*b+m))*h ≠ 0)]
  field_simp
  ring

theorem solution_mean_error {s n : ℝ} (hs : 0 < s) (hn : 1 < n) :
    (s/Real.sqrt n)^2 = n*s^2/n^2 ∧ (s/n)^2 < n*s^2/n^2 := by
  have hp : 0 < n := by linarith
  rw [div_pow,Real.sq_sqrt hp.le,div_pow]
  constructor
  · field_simp
  · rw [div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hn) (sq_pos_of_pos hs)]

theorem solution_error_counter :
    ((1:ℝ)/1000)^2 ≠ 1/1000 ∧ ((1:ℝ)/Real.sqrt 1000)^2=1/1000 := by
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1000)]
  norm_num

theorem solution_information {n u p : ℝ} (hn : 0 < n) (_h : 0 < u) (hu : u < 1)
    (hp : 0 < p) (ht : p < 1) :
    n*u*(p*(1-p)) < n*(p*(1-p)) := by
  exact mul_lt_mul_of_pos_right (by nlinarith) (mul_pos hp (sub_pos.mpr ht))

end BioProblems.Proofs.RefusalDilution
