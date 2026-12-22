import BioProblems.Statements.TurnoverLagResolution
open BioProblems.Statements.TurnoverLagResolution

namespace BioProblems.Proofs.TurnoverLagResolution

/- PMC9931437 · Eqs. (1)–(7), Fig. 1, copeptin and aldosterone turnover models · https://pmc.ncbi.nlm.nih.gov/articles/PMC9931437/ -/
theorem solution_shift (k d z r b : ℝ) :
    k*Real.exp (b*d)*Real.exp (b*(z-(r+d)))=k*Real.exp (b*(z-r)) := by
  rw [mul_assoc, ← Real.exp_add]
  ring_nf
theorem solution_doubling (b : ℝ) (hb : 0<b) : Real.exp (b*(Real.log 2/b))=2 := by
  rw [mul_div_cancel₀ _ hb.ne', Real.exp_log (by norm_num : (0:ℝ)<2)]
theorem solution_interchange (a b u v : ℝ) :
    response a b u v = response b a v u := by
  unfold response
  rw [← neg_div_neg_eq (a*v-b*u) (a-b), neg_sub, neg_sub]
theorem solution_lag (a b u v : ℝ) (ha : 0 < a) (h : a<b) (e : v<u) :
    response a b u v < 1-u := by
  unfold response
  apply sub_lt_sub_left
  apply (lt_div_iff₀ (sub_pos.mpr h)).2
  nlinarith [mul_lt_mul_of_pos_left e ha]
theorem solution_ode (a b u v : ℝ) (ne : a≠b) :
    a*b*(u-v)/(b-a)+b*response a b u v = b*(1-u) := by
  unfold response
  have d := sub_ne_zero.mpr ne.symm
  field_simp
  ring
theorem solution_equal_lag (a t : ℝ) (ha : 0 < a) (ht : 0<t) :
    1-(1+a*t)*Real.exp (-a*t) < 1-Real.exp (-a*t) := by
  nlinarith [mul_pos (mul_pos ha ht) (Real.exp_pos (-a*t))]

end BioProblems.Proofs.TurnoverLagResolution
