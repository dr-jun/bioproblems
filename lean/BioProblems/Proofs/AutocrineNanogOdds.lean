import BioProblems.Statements.AutocrineNanogOdds
open BioProblems.Statements.AutocrineNanogOdds

namespace BioProblems.Proofs.AutocrineNanogOdds

/- PMC4189679, thermodynamic model (1)–(14) and FGF feedback · https://pmc.ncbi.nlm.nih.gov/articles/PMC4189679/ -/
theorem solution_feedback (h a r f g : ℝ) (hh : 0 < h) (hr : 0 < r) (ha : a < 0)
    (hf : 0 ≤ f) (hfg : f < g) : response h a r g < response h a r f := by
  unfold response
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_neg_of_neg_of_pos ha (show 0 < r*h*(g-f) by
    exact mul_pos (mul_pos hr hh) (sub_pos.mpr hfg))]

theorem solution_binding (u A B z w : ℝ) (hu : 0 < u) (hA : 0 ≤ A)
    (hB : 0 < B) (hz : 0 < z) (hw : z < w) : occ u A B z < occ u A B w := by
  have : 0 < w := hz.trans hw
  unfold occ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hu hB) (sub_pos.mpr hw)]

theorem solution_nonidentifiable (h a r f k : ℝ) (hk : 0 < k) :
    response h (a*k) (r/k) f = response h a r f := by
  unfold response
  rw [show a*k*(r/k) = a*r by field_simp]

theorem solution_threshold (h a r f t : ℝ) (hf : 0 < h+f) (ht : a*r ≠ t) :
    response h a r f = t ↔ f = t*h/(a*r-t) := by
  rw [response, div_eq_iff hf.ne', eq_div_iff (sub_ne_zero.mpr ht)]
  constructor <;> intro he <;> nlinarith

end BioProblems.Proofs.AutocrineNanogOdds
