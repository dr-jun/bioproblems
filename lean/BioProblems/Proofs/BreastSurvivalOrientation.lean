import BioProblems.Statements.BreastSurvivalOrientation
open BioProblems.Statements.BreastSurvivalOrientation

namespace BioProblems.Proofs.BreastSurvivalOrientation

/- PMC8271219 · Population dynamics model formulation and Fig. 5A–F · https://pmc.ncbi.nlm.nih.gov/articles/PMC8271219/ -/
theorem solution_orientation {c x y : ℝ} (hc : 0 < c) (h : x < y) :
    printed c x < printed c y ∧ death c y < death c x := by
  have he := Real.exp_lt_exp.mpr h
  unfold printed death
  constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;>
    nlinarith [mul_lt_mul_of_pos_left he hc]

theorem solution_counterexample : printed (3/5) (-2) < printed (3/5) 2 ∧
    death (3/5) 2 < death (3/5) (-2) :=
  solution_orientation (by norm_num) (by norm_num)

theorem solution_complement {c : ℝ} (hc : 0 < c) (x : ℝ) :
    1-printed c x = death c x := by
  unfold printed death
  field_simp
  ring

theorem solution_switch (a b r p q d : ℝ) (h : a < b) (hd : d < 1) :
    (1-d)*((1-r)*a+r*b) < (1-d)*((1-(r*(1-q)+(1-r)*p))*a+(r*(1-q)+(1-r)*p)*b)
    ↔ q*r < p*(1-r) := by
  rw [mul_lt_mul_iff_right₀ (sub_pos.mpr hd)]
  have h1 : (1-(r*(1-q)+(1-r)*p))*a+(r*(1-q)+(1-r)*p)*b - ((1-r)*a+r*b) =
      (p*(1-r)-q*r)*(b-a) := by ring
  rw [← sub_pos,h1,mul_pos_iff_of_pos_right (sub_pos.mpr h),sub_pos]

end BioProblems.Proofs.BreastSurvivalOrientation
