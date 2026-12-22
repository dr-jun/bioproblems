import BioProblems.Statements.SclerostinTurnoverAudit

namespace BioProblems.Proofs.SclerostinTurnoverAudit

/- PMC4592532 · Tables 1–3, Eqs. (2)–(7), Discussion and Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4592532/ -/
open BioProblems.Statements.SclerostinTurnoverAudit

theorem solution_printed (e h k : ℝ) (he : 0 < e) (hh : 0 < h) (hk : 0 < k) :
    0 < k*stim e h 1-k := by
  unfold stim
  rw [mul_add, mul_one, add_sub_cancel_left]
  positivity

theorem solution_normal (e h k : ℝ) (he : 0 < e) (hh : 0 < h) :
    k*(stim e h 1/stim e h 1)-k*1=0 := by
  have hs : 0 < stim e h 1 := by unfold stim; positivity
  rw [div_self hs.ne', sub_self]

theorem solution_Ocy (b f c : ℝ) (hc : 0 < c) :
    b*f-(b*f/c)*c=0 := by rw [div_mul_cancel₀ _ hc.ne',sub_self]

theorem solution_unscaled (b f c : ℝ) (hb : 0 < b) (hf : 0 < f) :
    b*f-b*f*c=0 ↔ c=1 := by
  rw [sub_eq_zero]
  constructor
  · intro h
    exact mul_left_cancel₀ (mul_pos hb hf).ne' (by rwa [mul_one,eq_comm])
  · intro h; rw [h,mul_one]

theorem solution_contraction (a b c x y : ℝ) :
    pulse a b c x-pulse a b c y=a*b*(x-y) := by unfold pulse; ring

theorem solution_attenuation (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : pulse a b c x < x) : pulse a b c (pulse a b c x) < pulse a b c x := by
  apply sub_neg.mp
  rw [solution_contraction]
  exact mul_neg_of_pos_of_neg (mul_pos ha hb) (sub_neg.mpr h)

theorem solution_recovery (a b d c : ℝ) (ha : a < 1) (hc : c < 1)
    (h : d < b) : pulse a b c 1 < pulse a d c 1 := by
  have hh := mul_pos (sub_pos.mpr h) (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hc))
  unfold pulse
  linarith

theorem solution_pool (a b c : ℝ) : (a+c)+(b-c)=a+b := by ring

theorem solution_interval :
    ¬ ((777:ℝ)/1000 ≤ 993/100 ∧ (993:ℝ)/100 ≤ 103/100) ∧
    ((777:ℝ)/1000+103/100)/2=1807/2000 := by norm_num

end BioProblems.Proofs.SclerostinTurnoverAudit
