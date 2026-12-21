import BioProblems.Statements.IncidenceWindowResponse
open BioProblems.Statements.IncidenceWindowResponse

namespace BioProblems.Proofs.IncidenceWindowResponse

/- Eqs. (1)–(9), prop:q-only-corrected, prop:c-only-corrected and thm:cvq-dominate-corrected
   https://arxiv.org/src/2511.19964 -/

theorem solution_order (q c₁ c₂ : ℝ) :
    exactResponse q c₂ = printedResponse q c₁ ↔ c₂=c₁ := by
  unfold exactResponse printedResponse
  rw [Real.exp_injective.eq_iff]
  constructor <;> intro h <;> linarith

theorem solution_memory (M τ : ℝ) (hM : 0 < M) (ht : 0 < τ) :
    |-(M*τ^2)/2| > M*τ*0 := by
  rw [mul_zero]
  exact abs_pos.mpr (by exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num))

theorem solution_signed (a : ℝ) (h : a > 0) : |a + (-a)| < |a|+|-a| := by
  rw [abs_neg,abs_of_pos h,add_neg_cancel,abs_zero]
  linarith

theorem solution_rate_update (a b m x y w D : ℝ) :
    firstRate (a-D) b m w y - firstRate a b m x y =
      -D*(2*x-1)+2*(a-D)*(w-x) := by unfold firstRate; ring

theorem solution_switch (x g c : ℝ) (h : x < 0) :
    (0 < c*x+g ↔ c < -g/x) ∧ (c*x+g < 0 ↔ -g/x < c) := by
  rw [lt_div_iff_of_neg h,div_lt_iff_of_neg h]
  constructor <;> constructor <;> intro e <;> linarith

theorem solution_uniform_failure (a b δ : ℝ)
    (hb : 0 < b) (hsmall : δ < a/b) : b*δ < a := by
  have h := (lt_div_iff₀ hb).mp hsmall
  linarith

end BioProblems.Proofs.IncidenceWindowResponse
