import BioProblems.Statements.MarrowFeedbackCompetition

open BioProblems.Statements.MarrowFeedbackCompetition

/- Eqs. (1)–(6), Table 1, P1/P2 and Fig. 10
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5998901.1/PMC5998901.1.xml -/
namespace BioProblems.Proofs.MarrowFeedbackCompetition
noncomputable section

theorem solution_marrow (p z : ℝ) (hp : 0<p) :
    growth p z=0 ↔ z=2-1/p := by
  have h : (z=2-1/p) ↔ 2-z=1/p := by constructor <;> intro h <;> linarith
  rw [h,eq_div_iff hp.ne']
  unfold growth
  constructor <;> intro h <;> linarith

theorem solution_progenitors (d D p v A : ℝ) (hp : p<1) (hv : 0 < v) :
    2*(1-p)*v*A-d*D=0 ↔ A=prog d D p v := by
  have h := sub_pos.mpr hp
  unfold prog
  rw [eq_div_iff (by positivity : 2*(1-p)*v≠0)]
  constructor <;> intro g <;> linarith

theorem solution_error :
    prog 1 (1/2) (1/2) 1 ≠ (1:ℝ) ∧
    2*(1-(2:ℝ)/3)*(3/4)*(1/2)+growth (1/2) 1*(1/2)*1=0 ∧
    growth (2/3) (1/2)=0 ∧ 2*(1-(1:ℝ)/2)*(1/2)*1=1/2 := by norm_num [prog,growth]

theorem solution_competition (p q z : ℝ) (hq : 0<q) (hz : growth q z=0) :
    growth p z<0 ↔ p<q := by
  have hs := (solution_marrow q z hq).mp hz
  subst z
  have h : growth p (2-1/q)=p/q-1 := by unfold growth; field_simp; ring
  rw [h,sub_neg,div_lt_iff₀ hq,one_mul]

end
end BioProblems.Proofs.MarrowFeedbackCompetition
