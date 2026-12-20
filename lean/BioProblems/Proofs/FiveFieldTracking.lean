import BioProblems.Statements.FiveFieldTracking
open BioProblems.Statements.FiveFieldTracking

/- Iprima–Icauchy, HPconst–HPsigz, Wellposedness, Optimum and nc.
   https://arxiv.org/src/2407.18162 -/
namespace BioProblems.Proofs.FiveFieldTracking
noncomputable section

-- Iquarta has n in the coupling but quarta has phi.
theorem solution_nutrient (t : ℝ) :
    1/4-(1/2:ℝ)*(1/2)=0 ∧ (1/4-(1/2)*(t/4)=0 ↔ t=2) ∧
    (0:ℝ)-(1/2)*0=0 ∧ (0:ℝ)-(1/2)*(1/2)≠0 := by
  refine ⟨by norm_num,?_,by norm_num,by norm_num⟩
  constructor <;> intro h <;> linarith

theorem solution_clip (p b u M : ℝ) (hb : 0 < b) (hm : 0 ≤ M) :
    box p b u M ↔ u=max 0 (min M (-p/b)) := by
  have hu : 0 ≤ max 0 (min M (-p/b)) := le_max_left _ _
  have hv : max 0 (min M (-p/b)) ≤ M := max_le hm (min_le_left _ _)
  have ok : box p b (max 0 (min M (-p/b))) M := by
    refine ⟨hu,hv,fun v h0 hM => ?_⟩
    rcases le_total M (-p/b) with h|h
    · rw [min_eq_left h, max_eq_right hm]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [(le_div_iff₀ hb).mp h]) (by linarith)
    · rw [min_eq_right h]
      rcases le_total 0 (-p/b) with k|k
      · rw [max_eq_right k, mul_div_cancel₀ _ hb.ne', add_neg_cancel,zero_mul]
      · rw [max_eq_left k]
        exact mul_nonneg (by nlinarith [(div_le_iff₀ hb).mp k]) (by linarith)
  constructor
  · rintro ⟨hl,hh,h⟩
    by_contra hn
    have r := mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith [h _ hu hv,ok.2.2 u hl hh]
  · rintro rfl
    exact ok

-- Eliminate the chemical potential and integrate the two taxis fluxes by parts.
theorem solution_transpose (x y n z p q r t C D A B H K L G Y u : ℝ) :
    p*(C*x+D*n)+q*(A*y+B*z+u)+r*(H*x+K*n+L*z)+t*(G*y+Y*z)
      - (x*(C*p+H*r)+y*(A*q+G*t)+n*(D*p+K*r)+z*(B*q+L*r+Y*t)) = q*u := by
  ring

end
end BioProblems.Proofs.FiveFieldTracking
