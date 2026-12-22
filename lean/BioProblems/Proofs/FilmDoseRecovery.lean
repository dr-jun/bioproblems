import BioProblems.Statements.FilmDoseRecovery

noncomputable section
namespace BioProblems.Proofs.FilmDoseRecovery
open BioProblems.Statements.FilmDoseRecovery

theorem solution_invert {a b c d : ℝ} (ha : a ≠ 0) (_hd : c+d ≠ 0) :
    invert a b c (channel a b c d) = d := by
  unfold invert channel
  rw [add_sub_cancel_right,div_div_eq_mul_div]
  field_simp
  ring

theorem solution_error {a b c y h : ℝ} (hy : y-b ≠ 0) (hh : y+h-b ≠ 0) :
    invert a b c (y+h)-invert a b c y = -a*h/((y-b)*(y+h-b)) := by
  unfold invert
  field_simp
  ring

theorem solution_standards {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : a ≠ 0) :
    (channel a b c 0-channel a b c 1)/(channel a b c 1-channel a b c 2)=(c+2)/c := by
  unfold channel
  simp only [add_zero,add_sub_add_right_eq_sub]
  have h : a/(c+1)-a/(c+2) ≠ 0 := by
    rw [ne_eq,sub_eq_zero,div_eq_div_iff (by positivity) (by positivity)]
    intro h1
    apply ha
    linarith
  rw [div_eq_div_iff h hc.ne']
  field_simp
  ring

theorem solution_common_shift (r b e : ℝ) : (r+e)-(b+e)=r-b := by ring

theorem solution_degenerate (b c d e : ℝ) : channel 0 b c d = channel 0 b c e := by simp [channel]

end BioProblems.Proofs.FilmDoseRecovery
