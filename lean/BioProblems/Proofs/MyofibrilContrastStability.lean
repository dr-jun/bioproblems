import BioProblems.Statements.MyofibrilContrastStability
open BioProblems.Statements.MyofibrilContrastStability

namespace BioProblems.Proofs.MyofibrilContrastStability

/- PMC13574337 · Results, Fig. 4C, equations (1)–(7), force–velocity interpretation · https://pmc.ncbi.nlm.nih.gov/articles/PMC13574337/ -/
theorem solution_common_load (a b load : ℝ) : (a-load)-(b-load)=a-b := by ring

theorem solution_signed_power (m k x v a slope drag : ℝ)
    (h : m*a=(slope-drag)*v-k*x) :
    m*v*a+k*x*v=(slope-drag)*v^2 := by linear_combination v*h

theorem solution_negative_slope {s d v : ℝ} (hs : s < 0) (hd : 0 ≤ d) (hv : v ≠ 0) :
    (s-d)*v^2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr (hs.trans_le hd)) (sq_pos_of_ne_zero hv)

theorem solution_sign_counterexample :
    (-2:ℝ)<0 ∧ ((-2:ℝ)-1)*1^2 = -3 ∧ ((2:ℝ)-1)*1^2 = 1 := by norm_num

theorem solution_cubic (c b f g d v : ℝ) :
    HasDerivAt (force c b f g d) (c*(b+2*f*v+3*g*v^2)-d) v := by
  unfold force
  have hh := (((((hasDerivAt_id' v).const_mul b).add
    (((hasDerivAt_id' v).pow 2).const_mul f)).add
    (((hasDerivAt_id' v).pow 3).const_mul g)).const_mul c).sub
    ((hasDerivAt_id' v).const_mul d)
  norm_num at hh
  convert! hh using 1
  ring

theorem solution_positive_window {c b f g d : ℝ} (hc : 0 < c) (hg : g < 0) :
    (∃ v : ℝ, 0 < c*(b+2*f*v+3*g*v^2)-d) ↔
    0 < c*(b-f^2/(3*g))-d := by
  have e : ∀ v : ℝ, c*(b+2*f*v+3*g*v^2)-d =
      c*(b-f^2/(3*g))-d + c*3*g*(v+f/(3*g))^2 := by
    intro v
    field_simp [hg.ne]
    ring
  constructor
  · rintro ⟨v,h⟩
    rw [e] at h
    linarith [mul_nonpos_of_nonpos_of_nonneg (show c*3*g ≤ 0 by
      exact (mul_neg_of_pos_of_neg (by positivity) hg).le) (sq_nonneg (v+f/(3*g)))]
  · intro h
    use -(f/(3*g))
    rwa [e, neg_add_cancel, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]

end BioProblems.Proofs.MyofibrilContrastStability
