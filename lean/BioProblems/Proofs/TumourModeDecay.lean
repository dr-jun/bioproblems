import BioProblems.Statements.TumourModeDecay
open BioProblems.Statements.TumourModeDecay

namespace BioProblems.Proofs.TumourModeDecay

/- CH-study, initial data-con, main thm B1–B5, CH-H-com20 and M-def · https://arxiv.org/abs/2009.10423 -/
theorem solution_gap (l k : ℝ) (hl : 0<l) (hk : 0<k) (hb : k<1+l) :
    0< mode l k ∧ mode l k < (mode l k+l)/2 ∧ (mode l k+l)/2<l := by
  have hp : 0<k/(1+l) := by positivity
  have hu : k/(1+l)<1 := (div_lt_one (by positivity)).mpr hb
  have hs : mode l k<l := by unfold mode; nlinarith
  exact ⟨mul_pos hl (sub_pos.mpr hu),by linarith,by linarith⟩
theorem solution_corrected (l k s : ℝ) (hl : 0<l) :
    s < mode l k ↔ l*k < (l-s)*(1+l) := by
  unfold mode
  field_simp
  constructor <;> intro h <;> nlinarith
theorem solution_forcing (a e c l m : ℝ) (ha : 0<a) (he : |e|≤a/2)
    (hl : 0<l) (hm : m<c) :
    0 < a+e ∧ 0 < l/(c-m) := by
  have h := (abs_le.mp he).1
  exact ⟨by linarith,div_pos hl (sub_pos.mpr hm)⟩
theorem solution_no_fast_rate (a M m s : ℝ) (ha : 0<a) (hs : m<s) :
    ∃ t : ℝ, 0≤t ∧ M < a*Real.exp ((s-m)*t) := by
  let t := (|M|/a)/(s-m)
  have hg := sub_pos.mpr hs
  have he : (s-m)*t=|M|/a := mul_div_cancel₀ _ hg.ne'
  refine ⟨t,by unfold t; positivity,?_⟩
  rw [he]
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|M|/a)) ha.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne'] at hb
  linarith [le_abs_self M]

end BioProblems.Proofs.TumourModeDecay
