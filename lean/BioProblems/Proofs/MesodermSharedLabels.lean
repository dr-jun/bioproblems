import BioProblems.Statements.MesodermSharedLabels
open BioProblems.Statements.MesodermSharedLabels

namespace BioProblems.Proofs.MesodermSharedLabels

/- PMC5052131 · Graphical and Statistical Analysis, Results Fig. 3 and lineage sharing analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC5052131/ -/
theorem solution_shared_origin (n p q r : ℝ) (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (n*p*q)*(n*q*r)*(n*r*p)/(n*p*q*r)^2 = n ∧
    n*p*q*r/(n*p*q)=r := by
  constructor <;> field_simp

theorem solution_union (p q r : ℝ) :
    1-(1-p)*(1-q)*(1-r) = p+q+r-(p*q+q*r+r*p)+p*q*r ∧
    p*q*(1-r)+p*r*(1-q)+q*r*(1-p) = p*q+p*r+q*r-3*p*q*r := by
  constructor <;> ring

theorem solution_zero_signal (n p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    n*p*q*r=0 ↔ n=0 := by simp [hp.ne',hq.ne',hr.ne']

theorem solution_mixture (x y z t p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 < t) :
    ((x+t)*p*q)*((y+t)*q*r)*((z+t)*r*p)/(t*p*q*r)^2 =
      (x+t)*(y+t)*(z+t)/t^2 ∧ t ≤ (x+t)*(y+t)*(z+t)/t^2 := by
  constructor
  · field_simp
  · rw [le_div_iff₀ (by positivity : 0 < t^2)]
    nlinarith [mul_nonneg hx (sq_nonneg t), mul_nonneg hy (sq_nonneg t),
      mul_nonneg hz (sq_nonneg t), show 0 ≤ x*y*z by positivity,
      show 0 ≤ x*y*t by positivity, show 0 ≤ x*z*t by positivity, show 0 ≤ y*z*t by positivity]

theorem solution_fig3 : (100:ℝ)*(1/4)^2 = 25/4 ∧ (100:ℝ)*(1/4)^3 = 25/16 := by norm_num

theorem solution_binary_split :
    (1+1:ℝ)*(1+1)*(1+1)/1^2 = 8 ∧ (0+1:ℝ)*(0+1)*(0+1)/1^2 = 1 := by norm_num

theorem solution_mode_recurrence (j : ℕ) (hj : j < 100) :
    (((100:ℝ)-j) / (63*(j+1)) > 1 ↔ j = 0) ∧
    (((100:ℝ)-j) / (15*(j+1)) > 1 ↔ j < 6) := by
  have k : (j:ℝ) < 100 := by exact_mod_cast hj
  rw [gt_iff_lt, lt_div_iff₀ (by positivity : (0:ℝ)<63*(j+1)), gt_iff_lt,
    lt_div_iff₀ (by positivity : (0:ℝ)<15*(j+1))]
  constructor
  · by_cases h : j = 0
    · norm_num [h]
    · have j1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      exact iff_of_false (by linarith) h
  · by_cases h : j < 6
    · have l : (j:ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
      exact iff_of_true (by linarith) h
    · have l : (6:ℝ) ≤ j := by exact_mod_cast (show 6 ≤ j by omega)
      exact iff_of_false (by linarith) h

end BioProblems.Proofs.MesodermSharedLabels
