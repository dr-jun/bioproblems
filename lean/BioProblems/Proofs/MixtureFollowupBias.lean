import BioProblems.Statements.MixtureFollowupBias
open BioProblems.Statements.MixtureFollowupBias

namespace BioProblems.Proofs.MixtureFollowupBias

/- PMC8738626 · Seven scenarios, 30-year restricted mean, Discussion exponential fit · https://pmc.ncbi.nlm.nih.gov/articles/PMC8738626/ -/
theorem solution_gap (p y z u v : ℝ) (hy : 0 < y) (hz : 0 < z) :
    events p u v*(p/y+(1-p)/z)-exposure p y z u v =
      p*(1-p)*(z-y)*(u-v)/(y*z) := by
  unfold exposure events; field_simp; ring
theorem solution_bias (p y z u v : ℝ) (hp : 0 < p) (hq : p < 1)
    (hy : 0 < y) (hz : y < z) (hu : u < 1) (hv : v < u) :
    1/(p/y+(1-p)/z) < events p u v/exposure p y z u v := by
  have ha : 0 < z := by linarith
  have hb := sub_pos.mpr hq
  have hc := sub_pos.mpr hu
  have hd := sub_pos.mpr hv
  have he := sub_pos.mpr hz
  have hf : 0 < 1-v := by linarith
  have h : 0 < exposure p y z u v := by unfold exposure; positivity
  rw [div_lt_div_iff₀ (by positivity) h,one_mul]
  apply sub_pos.mp
  rw [solution_gap p y z u v hy ha]
  positivity
theorem solution_exponential (y z t : ℝ) (h : y < z) (ht : 0 < t) :
    Real.exp (-z*t) < Real.exp (-y*t) :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) ht)

end BioProblems.Proofs.MixtureFollowupBias
