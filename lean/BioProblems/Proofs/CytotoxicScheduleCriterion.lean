import BioProblems.Statements.CytotoxicScheduleCriterion

open BioProblems.Statements.CytotoxicScheduleCriterion

/- Equations 1–8, Selection between MTD and LDHF, Figs. 4–6
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6505692.1/PMC6505692.1.xml -/
namespace BioProblems.Proofs.CytotoxicScheduleCriterion
noncomputable section

theorem solution_factor (z w d : ℝ) (hz : 0<z) (hw : 0<w) :
    diffKill z w d = z/((1+z)*(w+z))*gate z w d := by
  unfold gate diffKill
  field_simp
  ring

private theorem negProd {a b : ℝ} (h : 0<a) : a*b<0 ↔ b<0 := by
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ h : a*b<a*0 ↔ b<0)

theorem solution_cut (z w d : ℝ) (hz : 0<z) (hw : 0<w) (hd : d<1) :
    (0 < diffKill z w d ↔ (d-w)/(1-d) < z) ∧
    (diffKill z w d = 0 ↔ z = (d-w)/(1-d)) ∧
    (diffKill z w d < 0 ↔ z < (d-w)/(1-d)) := by
  have hp : 0<z/((1+z)*(w+z)) := by positivity
  have hd' := sub_pos.mpr hd
  rw [solution_factor z w d hz hw,mul_pos_iff_of_pos_left hp,
    negProd hp,mul_eq_zero,or_iff_right hp.ne',
    div_lt_iff₀ hd',eq_div_iff hd'.ne',lt_div_iff₀ hd']
  unfold gate
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

theorem solution_balance (g h a b c d k x : ℝ) :
    (g-a)+(a-k*b)+k*(b-c)+k*(c-d)+(h-x)=g+h-k*d-x := by ring

theorem solution_auc (v cl a p U : ℝ) (h : v*p=U-cl*a) (hc : 0<cl) :
    a=(U-v*p)/cl := by
  rw [eq_div_iff hc.ne']
  linarith

theorem solution_strict (a b c d e : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0≤d) (he : 1/100≤e) : ¬ a+b+c+d+e<1/100 := by linarith

end
end BioProblems.Proofs.CytotoxicScheduleCriterion
