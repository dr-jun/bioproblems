import BioProblems.Statements.EpithelialDivisionCutoff
open BioProblems.Statements.EpithelialDivisionCutoff

namespace BioProblems.Proofs.EpithelialDivisionCutoff

/- arXiv:1112.0465 · Single cell analysis, master equation, Fig. 4E–F, growth model and Fig. 5 · https://arxiv.org/abs/1112.0465 -/
theorem solution_hill (a h r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    0 < hill a h r := by unfold hill; positivity
theorem solution_cutoff (a h r : ℝ) (hr : 0 < r) :
    pointRate a h r = 0 ↔ a ≤ h := by
  unfold pointRate
  rw [max_eq_right_iff]
  constructor
  · intro le
    by_contra! lt
    exact (not_lt_of_ge le) (mul_pos hr (sub_pos.mpr lt))
  · intro le
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr le)
theorem solution_hill_rise (a b h r : ℝ) (ha : 0 ≤ a) (hab : a < b) (hh : 0 < h)
    (hr : 0 < r) : hill a h r < hill b h r := by
  unfold hill
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have m := pow_lt_pow_left₀ hab ha (by decide : (4:ℕ) ≠ 0)
  nlinarith [mul_lt_mul_of_pos_right m (show 0 < r*h^4 by positivity)]
theorem solution_halving (a f : ℝ) : 2*(a/2)*f-a*f = 0 ∧ 2*f-f=f := by
  constructor <;> ring
theorem solution_linear_measure (g a : ℝ) (p : 0 < g) (q : 0 < a) :
    2*(a/2)*g/2-a*g < 0 ∧ 4*(a/2)*g/2-a*g=0 := by
  constructor
  · nlinarith [mul_pos q p]
  · ring
theorem solution_count_inverse (loss incoming deriv : ℝ) (e : deriv=2*incoming-loss) :
    loss=2*incoming-deriv := by linarith
theorem solution_time_gap (r a h : ℝ) (hr : 0 < r) (ha : 0 < a) :
    1/hill (a/2) h r-1/hill a h r = 15*h^4/(r*a^4) := by
  unfold hill
  simp only [one_div,inv_div]
  field_simp
  ring

end BioProblems.Proofs.EpithelialDivisionCutoff
