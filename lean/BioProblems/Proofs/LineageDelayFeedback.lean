import BioProblems.Statements.LineageDelayFeedback
open BioProblems.Statements.LineageDelayFeedback

namespace BioProblems.Proofs.LineageDelayFeedback

/- Methods, modelling chimerism in seven lineages and coefficient of variation in linear and feedback compartments
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13278965.1/PMC13278965.1.xml -/

theorem solution_bias (u d e x E : ℝ) :
    downstream u d x E-downstream u e x E=(d-e)*E := by
  unfold downstream
  ring

theorem solution_equilibrium (a b u v w : ℝ) (ha : 0<a) (hb : 0<b)
    (h1 : a*(u-v)=0) (h2 : b*(v-w)=0) : u=w := by
  have m := (mul_eq_zero.mp h1).resolve_left ha.ne'
  have n := (mul_eq_zero.mp h2).resolve_left hb.ne'
  linarith

theorem solution_feedback (k g p : ℝ) (hk : 0<k) (hp : 0<p) (hi : 0<k*p-g) :
    0<sensitivity k g p ∧ sensitivity k g p<1 := by
  have h : 0<2*k*p-g := by linarith [mul_pos hk hp]
  unfold sensitivity
  exact ⟨div_pos hi h,(div_lt_one h).mpr (by linarith [mul_pos hk hp])⟩

end BioProblems.Proofs.LineageDelayFeedback
