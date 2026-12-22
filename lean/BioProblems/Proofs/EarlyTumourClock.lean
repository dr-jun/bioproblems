import BioProblems.Statements.EarlyTumourClock

noncomputable section
namespace BioProblems.Proofs.EarlyTumourClock
open BioProblems.Statements.EarlyTumourClock

theorem solution_normal {n t u y z m b : ℝ} (hd : 0 < n*u-t^2)
    (h₁ : n*b+t*m=y) (h₂ : t*b+u*m=z) : growthFit n t u y z = m := by
  unfold growthFit
  rw [div_eq_iff hd.ne',← h₁,← h₂]
  ring

theorem solution_minimizer {n t u : ℝ} (hn : 0 < n) (hd : 0 < n*u-t^2)
    (b m : ℝ) (hne : b ≠ 0 ∨ m ≠ 0) :
    0 < n*b^2+2*t*b*m+u*m^2 := by
  have hi : n*(n*b^2+2*t*b*m+u*m^2)=(n*b+t*m)^2+(n*u-t^2)*m^2 := by ring
  apply pos_of_mul_pos_right _ hn.le
  rw [hi]
  by_cases hm : m=0
  · rw [hm]
    have hb := hne.resolve_right (not_not.mpr hm)
    simpa using sq_pos_of_ne_zero (mul_ne_zero hn.ne' hb)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hm))

theorem solution_time_shift (n t u y z r : ℝ) :
    growthFit n (t+n*r) (u+2*r*t+n*r^2) y (z+r*y) = growthFit n t u y z := by
  unfold growthFit
  congr 1 <;> ring

theorem solution_birth_lower {k t h : ℝ} (hk : 0 < k) (hh : 0 < h) (ht : h < t) :
    clockRate k t < clockRate k (t-h) :=
  div_lt_div_of_pos_left hk (by linarith) (by linarith)

theorem solution_printed_counter :
    (1:ℝ)^2+2^2-(1+2)^2 = -4 ∧ growthFit 2 3 5 3 5 = 1 ∧
    (2*5-3*3:ℝ)/(1^2+2^2-(1+2)^2) < 0 := by norm_num [growthFit]

end BioProblems.Proofs.EarlyTumourClock
