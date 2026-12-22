import BioProblems.Statements.GlycemicSlidingMismatch
open BioProblems.Statements.GlycemicSlidingMismatch

namespace BioProblems.Proofs.GlycemicSlidingMismatch

/- PMC11602081 · Eqs. (1)–(12), (16)–(39), Table 2 and Section 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11602081/ -/
theorem solution_initial (z : ℝ) (hz : z ≤ 1/2) :
    0 < surfaceRate 4 z := by unfold surfaceRate; linarith

theorem solution_not_sliding (s z : ℝ) (hs : 0 < s) (hz : z ≤ 1/2) :
    0 < s * surfaceRate 4 z := mul_pos hs (solution_initial z hz)

theorem solution_completion (r k x u : ℝ) (hr : 0 < r) (h : u ≠ -k*x) :
    0 < r*u^2 + 2*r*k*x*u + r*k^2*x^2 := by
  have hn : u+k*x ≠ 0 := by intro he; apply h; linarith
  nlinarith [mul_pos hr (sq_pos_of_ne_zero hn)]

theorem solution_riccati_corner :
    (61/100 : ℝ) - 105/100*(112/1000000)^2 = 6099999868288/10000000000000 ∧
    (61/100 : ℝ) ≠ 105/100*(112/1000000)^2 := by norm_num

theorem solution_matching :
    (88/10000 : ℝ)/(52/10000) ≠ 159/100 ∧
    (52/10000 : ℝ)*(22/13) = 88/10000 ∧
    (52/10000 : ℝ)*(712/100) > 88/10000*4 := by norm_num

theorem solution_ideal (s g d b : ℝ) (hs : s ≠ 0) (hg : 0 < g) (hd : |d| < b) :
    -g*b*|s| + g*d*s < 0 := by
  have hw := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd (abs_pos.mpr hs)) hg
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (d*s)) hg.le
  rw [abs_mul] at hh
  linarith

theorem solution_auxiliary (g i : ℝ) (h : g ≠ 0) :
    -g-i = -(g+i) ∧ -(-g) ≠ -g := by
  constructor
  · ring
  · intro he; apply h; linarith

theorem solution_feedback_initial :
    -(38/10000 : ℝ)*200-24/10000*50 = -88/100 ∧
    (88/10000 : ℝ)*200+52/10000*50 = 202/100 := by norm_num

theorem solution_positive_cost (t r : ℝ) (ht : 1 ≤ t) (h : r ≤ 40*t) :
    (40*t)^2 ≤ (80*t-r)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 40*t-r by linarith) (show 0 ≤ 120*t-r by linarith)]

theorem solution_mismatch (s w u : ℝ) (hs : 0 < s) (hw : 0 < w) :
    u-712/100*w*Real.tanh s < u := by
  have he : 0 < Real.tanh s := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hs) (Real.cosh_pos _)
  exact sub_lt_self _ (by positivity)

theorem solution_sign_fix (s : ℝ) :
    s * (if s < 0 then (-1 : ℝ) else if s = 0 then 0 else 1) = |s| := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [if_pos h, abs_of_neg h]; ring
  · simp [h]
  · rw [if_neg (not_lt_of_ge h.le), if_neg h.ne', abs_of_pos h, mul_one]

theorem solution_corner_fix (r k : ℝ) (hr : 0 < r) (hk : 0 ≤ k) :
    r*k^2 = 61/100 ↔ k = Real.sqrt ((61/100)/r) := by
  rw [eq_comm (a := k), Real.sqrt_eq_iff_eq_sq (by positivity) hk, div_eq_iff hr.ne']
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.GlycemicSlidingMismatch
