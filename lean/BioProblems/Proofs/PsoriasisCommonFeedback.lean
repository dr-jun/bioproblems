import BioProblems.Statements.PsoriasisCommonFeedback

open BioProblems.Statements.PsoriasisCommonFeedback

/- Equations 1–6, Table 2, Figs. 2–5 and sensitivity analysis
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11176455.1/PMC11176455.1.xml -/
namespace BioProblems.Proofs.PsoriasisCommonFeedback
noncomputable section

theorem solution_lift (α c γ z x : ℝ) (h : 0<γ) :
    cellFlux α c γ z x = 0 ↔ x=(α+c*z)/γ := by
  unfold cellFlux
  rw [eq_div_iff h.ne']
  constructor <;> intro he <;> linarith

theorem solution_gain (a b c p q r : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < a*b*c-p*b*c-q*a*c-r*a*b ↔ p/a+q/b+r/c<1 := by
  rw [← mul_lt_mul_iff_left₀ (show 0<a*b*c by positivity)]
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_dissipates (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : x≠y) :
    (Real.log x-Real.log y)*(y-x)<0 := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log hx hlt)) (sub_pos.mpr hlt)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (Real.log_lt_log hy hgt)) (sub_neg.mpr hgt)

theorem solution_initial (b e p : ℝ) : drive b e p = drive e b p := by
  unfold drive
  ring

theorem solution_second (b e f g p pt : ℝ) (hb : 0<b) (he : 0<e)
    (hp : 0<p) (ht : 0<pt) (h : f<g) :
    b*e*pt*drive b f p < b*e*pt*drive b g p := by
  unfold drive
  gcongr

theorem solution_dependence :
    (4:ℝ)*2*(1/3)*(4*1*(1/5)) < 4*2*(1/3)*(4*2*(1/5)) ∧
    cellFlux 0.5 0.5 0.5 2 3=0 ∧ cellFlux 0.5 2 0.5 2 3≠0 := by
  norm_num [cellFlux]

end
end BioProblems.Proofs.PsoriasisCommonFeedback
