import BioProblems.Statements.ZooClockDecay
open BioProblems.Statements.ZooClockDecay

namespace BioProblems.Proofs.ZooClockDecay

/- PMC10321541 · STAR Methods, HES7 protein half-life, HES7 intron delay assay, Simulations of HES7 oscillations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10321541/ -/
theorem solution_curvature (a b r s : ℝ) (n : ℕ) :
    signal a b r s n * signal a b r s (n+2) - signal a b r s (n+1)^2 =
    a*b*r^n*s^n*(r-s)^2 := by
  simp only [signal, pow_add]
  ring

theorem solution_detect (a b r s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    signal a b r s n * signal a b r s (n+2) = signal a b r s (n+1)^2 ↔ r = s := by
  rw [← sub_eq_zero, solution_curvature]
  simp [ha.ne', hb.ne', hr.ne', hs.ne', sub_eq_zero]

theorem solution_tail (a b r s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (h : s < r) (n : ℕ) :
    s < signal a b r s (n+1) / signal a b r s n ∧
    signal a b r s (n+1) / signal a b r s n < r := by
  have hr := hs.trans h
  have hd : 0 < signal a b r s n := by unfold signal; positivity
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  simp only [signal, pow_succ]
  constructor
  · nlinarith [mul_pos (show 0 < a*r^n by positivity) (sub_pos.mpr h)]
  · nlinarith [mul_pos (show 0 < b*s^n by positivity) (sub_pos.mpr h)]

theorem solution_scale (k t c : ℝ) (hk : 0 < k) (ht : 0 < t) (hc : 0 < c) :
    (k/c)*(c*t) = k*t ∧ ((k*c)*(c*t) = k*t ↔ c = 1) := by
  constructor
  · field_simp
  · rw [show k*c*(c*t) = k*t*c^2 by ring]
    constructor
    · intro h
      have h1 : c^2 = 1 := mul_left_cancel₀ (show k*t ≠ 0 by positivity) (by simpa using h)
      nlinarith
    · rintro rfl; ring

end BioProblems.Proofs.ZooClockDecay
