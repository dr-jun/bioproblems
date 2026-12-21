import BioProblems.Statements.AdaptationMomentLaw
open BioProblems.Statements.AdaptationMomentLaw

namespace BioProblems.Proofs.AdaptationMomentLaw

/- PMC12204626, Eqs. 1–12 and 17, Figs. 2–7 and §§2–3 · https://doi.org/10.1371/journal.pcbi.1013202 -/
theorem solution_diffusion : (2:ℝ)*(1/20) ≠ (1/20)^2 ∧
    ∀ b : ℝ, 2*(b^2/2)=b^2 := by
  exact ⟨by norm_num, fun b => by ring⟩

theorem solution_mean_alias :
    amplitude 1 (1/2) 1 = amplitude (1/2) 4 1 ∧ (1:ℝ)^2*(1/2) ≠ (1/2)^2*4 := by
  norm_num [amplitude]

theorem solution_joint_recovery (k u v w n p slope : ℝ)
    (hk : k ≠ 0) (hs : slope ≠ 0)
    (h₁ : n*slope = p*slope) (h₂ : amplitude k v n = amplitude u w p)
    (h₃ : k^2*v = u^2*w) : n = p ∧ k = u ∧ v = w := by
  have hn := mul_right_cancel₀ hs h₁
  subst p
  unfold amplitude at h₂
  rw [h₃] at h₂
  have hu := add_right_cancel h₂
  subst u
  exact ⟨rfl,rfl,mul_left_cancel₀ (pow_ne_zero _ hk) h₃⟩

theorem solution_gaussian_balance (x m z n k b v : ℝ) (hv : v ≠ 0) :
    let mp := -n*(m-z)+k*v
    let vp := b^2-2*n*v
    k*m-vp/(2*v)+(x-m)*mp/v+(x-m)^2*vp/(2*v^2) =
      n-n*(x-z)*(x-m)/v+b^2/2*((x-m)^2/v^2-1/v)+k*x := by
  dsimp
  field_simp
  ring

end BioProblems.Proofs.AdaptationMomentLaw
