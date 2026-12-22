import BioProblems.Statements.DrugSafetyAdjustment
open BioProblems.Statements.DrugSafetyAdjustment

namespace BioProblems.Proofs.DrugSafetyAdjustment

/- PMC3540180 · Design equations [1]–[3], covariate sets, results and limitations · https://pmc.ncbi.nlm.nih.gov/articles/PMC3540180/ -/
theorem solution_bias (p a b h k : ℝ) (hq : 0 < mix p a b) (hu : mix p a b<1) :
    mix p (a*h) (b*k)/mix p a b-mix p ((1-a)*h) ((1-b)*k)/(1-mix p a b) =
      p*(1-p)*(a-b)*(h-k)/(mix p a b*(1-mix p a b)) := by
  have hv := sub_pos.mpr hu
  field_simp
  unfold mix
  ring
theorem solution_loss (p a b : ℝ) (ha : 0<a) (hb : 0<b) (hq : 0 < mix p a b) :
    p/a+(1-p)/b-1/mix p a b=p*(1-p)*(a-b)^2/(a*b*mix p a b) := by
  field_simp
  unfold mix
  ring
theorem solution_precision (p a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hp : 0<p) (hu : p<1) (hd : a ≠ b) :
    1/mix p a b < p/a+(1-p)/b := by
  have h := sub_pos.mpr hu
  have hq : 0 < mix p a b := by unfold mix; positivity
  rw [← sub_pos,solution_loss p a b ha hb hq]
  exact div_pos (mul_pos (mul_pos hp h) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))) (by positivity)

end BioProblems.Proofs.DrugSafetyAdjustment
