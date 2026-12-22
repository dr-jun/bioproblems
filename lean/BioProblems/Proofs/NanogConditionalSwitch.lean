import BioProblems.Statements.NanogConditionalSwitch

noncomputable section
namespace BioProblems.Proofs.NanogConditionalSwitch
open BioProblems.Statements.NanogConditionalSwitch

theorem solution_stationary (d K a b x : ℝ) (hK : 0<K) :
    drift d K a b x=0 ↔ cubic d K a b x=0 := by
  have h : 0<K+x^2 := by positivity
  have he : drift d K a b x*(K+x^2) = -cubic d K a b x := by
    unfold drift cubic; field_simp; ring
  simpa [h.ne'] using (show drift d K a b x*(K+x^2)=0 ↔ -cubic d K a b x=0 by rw [he])

theorem solution_no_negative (d K a b x : ℝ) (hd : 0<d) (hk : 0<K)
    (ha : 0≤a) (hb : 0≤b) (hx : x<0) : 0 < drift d K a b x := by
  unfold drift
  exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg hd hx) (by positivity))

theorem solution_three (x : ℝ) :
    drift 1 11 (60/11) (6/11) x=0 ↔ x=1 ∨ x=2 ∨ x=3 := by
  rw [solution_stationary _ _ _ _ _ (by norm_num),
    show cubic 1 11 (60/11) (6/11) x=(x-1)*((x-2)*(x-3)) by unfold cubic; ring]
  simp only [mul_eq_zero,sub_eq_zero]

theorem solution_fold (d K a x : ℝ) :
    4*d*cubic d K a 0 x=x*((2*d*x-a)^2+4*d^2*K-a^2) := by unfold cubic; ring

theorem solution_triple (x : ℝ) :
    cubic 1 3 (8/3) (1/3) x=(x-1)^3 := by unfold cubic; ring

theorem solution_inhibition (d K L a b x : ℝ) (hK : 0<K) (h : K<L)
    (ha : 0<a) (hx : 0<x) : drift d L a b x < drift d K a b x := by
  unfold drift
  rw [sub_lt_sub_iff_right,add_lt_add_iff_left]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

end BioProblems.Proofs.NanogConditionalSwitch
