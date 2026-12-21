import BioProblems.Statements.DormancyScale
open BioProblems.Statements.DormancyScale

namespace BioProblems.Proofs.DormancyScale

/- Results, Eqs. (1)–(18), passive, active, accumulating and reversible landscapes
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11873109.1/PMC11873109.1.xml -/

theorem solution_direction (r d n f : ℝ) (hd : 0 < d) (hn : 0 < n) :
    (0 < net r d n f ↔ f < r/d) ∧ (net r d n f < 0 ↔ r/d < f) := by
  unfold net
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  have eq : d*n*f = f*d*n := by ring
  rw [eq,sub_pos,sub_neg,mul_lt_mul_iff_left₀ hn,mul_lt_mul_iff_left₀ hn]
  simp

theorem solution_scale_step (l m z : ℝ) (hl : 0 < l) :
    l*(m/l*z)-m*z=0 ∧ l*((m*z-1)/l)-m*z = -1 := by
  constructor <;> field_simp <;> ring

theorem solution_wrong_time : (1:ℝ)/(1-1/10)^2 < 1/(1/2) := by norm_num

theorem solution_passive_bound (u v w : ℝ) (hw : 0 < w) (hu : 0 ≤ u)
    (h : w*(v-u)=1) : 1/w ≤ v := by
  rw [div_le_iff₀ hw]
  nlinarith

theorem solution_no_skipped_levels (p q : ℝ) (hp : 0 < p) (hq : q < 1) :
    p*q < p := by nlinarith

theorem solution_step_prob (p u y : ℝ) (d : 0 < 1-(1-u)*p) :
    (y=u+(1-u)*p*y ↔ y=u/(1-(1-u)*p)) := by
  rw [eq_div_iff d.ne']
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.DormancyScale
