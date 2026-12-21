import BioProblems.Statements.AngiogenesisDelay
open BioProblems.Statements.AngiogenesisDelay

namespace BioProblems.Proofs.AngiogenesisDelay

/- nonlinear, Sta, Ang, Ang2, Ang2tau, Op and Discussion conjectures 1–2 · https://arxiv.org/abs/1105.3260 -/
theorem solution_inward (z L D : ℝ) (hz : 0 < z) (hl : 0 ≤ L) (hd : 0 < D) :
    (target z L D-1)*(L+D*z^2) = (z-1)*(L*(z^2+z+1)+D*z^2) ∧
    (target z L D-z^3)*(L+D*z^2) = D*z^3*(1-z^2) := by
  unfold target
  constructor <;> field_simp <;> ring

theorem solution_sign (η L : ℝ) (h : L < η) :
    0 < η-L+(η-L) ∧ η-L-(η-L)=0 ∧ 0 < η-(η+2*L)/3 := by
  constructor
  · linarith
  exact ⟨by ring, by linarith⟩

theorem solution_hopf :
    let τ := Real.pi/4 + 2*Real.pi
    0 < Real.sqrt 2 ∧ Real.sqrt 2 < τ ∧
    -1 + Real.sqrt 2 * Real.cos τ = 0 ∧ 1 - Real.sqrt 2 * Real.sin τ = 0 := by
  dsimp
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · nlinarith [Real.pi_gt_three]
  · nlinarith
  · nlinarith

theorem solution_fixed_delay_screen (a b w : ℝ) (_ha : 0<a) (hb : 0<b)
    (hw : 0<w) (h : w^4+a^2*w^2=b^2) : a*w < b := by
  nlinarith [show 0 < w^4 by positivity, sq_nonneg (a*w+b),mul_pos _ha hw,
    show 0 < (a*w+b) by positivity, show (a*w)^2 = a^2*w^2 by ring]

end BioProblems.Proofs.AngiogenesisDelay
