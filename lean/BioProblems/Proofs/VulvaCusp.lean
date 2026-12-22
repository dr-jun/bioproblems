import BioProblems.Statements.VulvaCusp
open BioProblems.Statements.VulvaCusp

namespace BioProblems.Proofs.VulvaCusp

/- PMC8195438 · Fig 2, Eqs 1–10, binary flip with cusp · https://pmc-oa-opendata.s3.amazonaws.com/PMC8195438.1/PMC8195438.1.xml -/
theorem solution_collision (m c y : ℝ) :
    fold m c y = 0 ∧ foldSlope m c y = 0 ↔
    (y = 0 ∧ c = -m^2) ∨ (y = m ∧ c = 0) := by
  unfold fold foldSlope
  constructor
  · rintro ⟨h,hd⟩
    rcases mul_eq_zero.mp h with h0|h0
    · left
      have : y = 0 := neg_eq_zero.mp h0
      exact ⟨this, by rw [this] at hd; nlinarith⟩
    · have hz : y*(y-m) = 0 := by linarith
      rcases mul_eq_zero.mp hz with he|he
      · left; exact ⟨he,by rw [he] at h0; nlinarith⟩
      · right; exact ⟨sub_eq_zero.mp he,by rw [he] at h0; linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring
theorem solution_extra (a b : ℝ) (h : 8*a^3 + 27*b^2 ≠ 0) :
    fold 1 (-1) 0 = 0 ∧ foldSlope 1 (-1) 0 = 0 ∧
    (¬ ((-1:ℝ) = 0 ∨ 8*a^3+27*b^2 = 0)) := by
  norm_num [fold, foldSlope, h]
theorem solution_cusp (a b x : ℝ) :
    cusp a b x = 0 ∧ -12*x^2-2*a = 0 ↔ a = -6*x^2 ∧ b = 8*x^3 := by
  unfold cusp
  constructor
  · rintro ⟨f,g⟩
    have ha : a = -6*x^2 := by linarith
    exact ⟨ha, by rw [ha] at f; linarith⟩
  · rintro ⟨rfl,rfl⟩; constructor <;> ring
theorem solution_spacing (r m : ℝ) (hr : 0 < r) :
    fold m (-r^2) (m+r) = 0 ∧ fold m (-r^2) (m-r) = 0 ∧
    m+r-(m-r) = 2*r ∧ 0 < 2*r := by
  unfold fold
  refine ⟨by ring, by ring, by ring, by positivity⟩
theorem solution_tip (x : ℝ) : cusp 0 0 x = 0 ↔ x = 0 := by
  simp [cusp]
theorem solution_smoothing (a b x w : ℝ) (hw : 0 < w) :
    w*cusp a b x-(1-w)*x = w*cusp (a+(1-w)/(2*w)) b x := by
  unfold cusp
  field_simp
  ring
theorem solution_smooth_failure (a b w : ℝ) (hw : 0 < w) (hb : b ≠ 0) :
    w*cusp a b 0-(1-w)*0 ≠ 0 := by simp [cusp,hw.ne',hb]
theorem solution_shifted (a b w x : ℝ) (hw : 0 < w)
    (h : w*cusp a b x-(1-w)*x = 0)
    (hs : w*(-12*x^2-2*a)-(1-w) = 0) :
    8*(a+(1-w)/(2*w))^3 + 27*b^2 = 0 := by
  rw [solution_smoothing a b x w hw] at h
  have h0 : -12*x^2-2*(a+(1-w)/(2*w)) = 0 := by
    field_simp
    linarith
  obtain ⟨ha,hb⟩ := (solution_cusp _ _ _).mp ⟨(mul_eq_zero.mp h).resolve_left hw.ne',h0⟩
  rw [ha,hb]
  ring

end BioProblems.Proofs.VulvaCusp
