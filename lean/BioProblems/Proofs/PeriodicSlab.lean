import BioProblems.Statements.PeriodicSlab
open BioProblems.Statements.PeriodicSlab

namespace BioProblems.Proofs.PeriodicSlab

/- 1.13aa–1.155, thm:1.1a, thm:1.1, thm:1.2 and 1.17
   https://arxiv.org/src/2508.19954 -/

theorem solution_threshold (m T avg b : ℝ) (hm : 0 < m) (hT : 0 < T) :
    multiplier m T avg b ≤ 1 ↔ avg ≤ b := by
  unfold multiplier
  rw [Real.exp_le_one_iff, ← mul_zero (m*T),mul_le_mul_iff_right₀ (mul_pos hm hT), sub_nonpos]

theorem solution_zero (p : ℝ → ℝ) (a : ℝ)
    (h : ∀ x, 0 < x → p x / x < a) (ha : a ≤ 1)
    (x : ℝ) (hx : 0 < x) : p x < x := by
  simpa using (div_lt_iff₀ hx).mp ((h x hx).trans_le ha)

theorem solution_order (p : ℝ → ℝ) (h : averagedDrop p)
    (hp : StrictMonoOn p (Set.Ioi 0)) (r : ℝ) (hr : 0 < r) (he : p r = r)
    (x : ℝ) (hx : 0 < x) :
    (x < r → x < p x ∧ p x < r) ∧ (r < x → r < p x ∧ p x < x) := by
  constructor
  · intro hxr
    have ht := h x r hx hxr
    rw [he,div_self hr.ne'] at ht
    exact ⟨by simpa using (lt_div_iff₀ hx).mp ht,he ▸ hp hx hr hxr⟩
  · intro hrx
    have ht := h r x hr hrx
    rw [he,div_self hr.ne'] at ht
    exact ⟨he ▸ hp hr hx hrx,by simpa using (div_lt_iff₀ hx).mp ht⟩

theorem solution_no_common_constant (r C δ : ℝ) (hr : 0 < r) (hc : 0 < C) :
    ∃ x : ℝ, 0 < x ∧ C*Real.exp (-δ*0) < |x-r| := by
  refine ⟨r+C+1, by positivity, ?_⟩
  simp only [mul_zero,Real.exp_zero,mul_one]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end BioProblems.Proofs.PeriodicSlab
