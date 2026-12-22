import BioProblems.Statements.AngiogenesisStripWave
open BioProblems.Statements.AngiogenesisStripWave

namespace BioProblems.Proofs.AngiogenesisStripWave

/- arXiv 1609.00821, front conditions, planar wave definition, main system and KPP lemma · https://arxiv.org/abs/1609.00821 -/
theorem solution_speed (e a s : ℝ) (he : 0 ≤ e) (hs : 0 < s)
    (ha : a = (1+e)*s^2) : s=Real.sqrt (a/(1+e)) := by
  rw [ha, mul_div_cancel_left₀ _ (by linarith : 1+e ≠ 0),Real.sqrt_sq hs.le]

theorem solution_barriers (s r u : ℝ) (hs : 0 < s) (hr : s < r)
    (hu : 0 < u) (hv : u < 1) : 0 < fieldV s r u 0 ∧ fieldV s r u s < 0 := by
  have h := mul_pos hs (hs.trans hr)
  unfold fieldV
  constructor <;> nlinarith [mul_pos h hu,mul_pos h (sub_pos.mpr hv)]

theorem solution_tail (s r u w : ℝ) :
    -fieldV s r u (s-w) = -(r-s+w)*w+s*r*u := by unfold fieldV; ring

theorem solution_KPP (e s r u v : ℝ) (hr : e*r = (1+e)*s) :
    e*(v^2-fieldV s r u v)*u-(1+2*e)*s*v*u+(1+e)*s^2*u*(1-u)=0 := by
  unfold fieldV
  linear_combination (v*u-s*u+s*u^2)*hr

theorem solution_zero_diff (s a : ℝ) (ha : 0 < a) :
    -(s*a)/(1+a)^2 = -s*(1/(1+a))*(1-1/(1+a)) := by field_simp; ring

theorem solution_left_sign (s : ℝ) (hs : 0 < s) : -s ≠ s ∧ 0 < s := by
  exact ⟨by linarith,hs⟩

theorem solution_left_tail (a w : ℝ) (ha : 0 < a) (hw : 0 < w) :
    (1-1/(1+a*w))/w = a/(1+a*w) := by field_simp; ring

theorem solution_sign_obstruction (n x d : ℝ) (h : n-x=d) (hp : d ≠ 0) :
    x ≠ n+d ∧ x=n-d := by
  constructor
  · intro he
    apply hp
    linarith
  · linarith

end BioProblems.Proofs.AngiogenesisStripWave
