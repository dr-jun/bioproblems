import BioProblems.Statements.PluripotencyLag

namespace BioProblems.Proofs.PluripotencyLag
open BioProblems.Statements.PluripotencyLag

theorem solution_rank (a b u v : ℝ) :
    lagMoment a b u v 0*lagMoment a b u v 2-(lagMoment a b u v 1)^2=a*b*(u-v)^2 := by
  unfold lagMoment
  ring

theorem solution_spectrum (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (h : u < v) :
    (lagMoment a b u v 0*lagMoment a b u v 3-lagMoment a b u v 1*lagMoment a b u v 2)/
      (a*b*(u-v)^2)=u+v ∧
    (lagMoment a b u v 1*lagMoment a b u v 3-(lagMoment a b u v 2)^2)/
      (a*b*(u-v)^2)=u*v := by
  have hn : a*b*(u-v)^2 ≠ 0 :=
    mul_ne_zero (mul_pos ha hb).ne' (pow_ne_zero _ (sub_ne_zero.mpr h.ne))
  rw [div_eq_iff hn,div_eq_iff hn]
  unfold lagMoment
  constructor <;> ring

theorem solution_ordered (u v w t : ℝ) (h : u < v) (j : w < t)
    (s : u+v=w+t) (p : u*v=w*t) : u=w ∧ v=t := by
  have d : (u-w)*(u-t)=0 := by linarith [congrArg (fun x => u*x) s]
  rcases mul_eq_zero.mp d with a|a
  · constructor <;> linarith
  · linarith

theorem solution_weights (a b u v : ℝ) (h : u < v) :
    (lagMoment a b u v 1-v*lagMoment a b u v 0)/(u-v)=a := by
  rw [div_eq_iff (sub_ne_zero.mpr h.ne)]
  unfold lagMoment
  ring

theorem solution_unresolved (a b d u : ℝ) (n : ℕ) :
    lagMoment (a+d) (b-d) u u n = lagMoment a b u u n := by unfold lagMoment;ring

end BioProblems.Proofs.PluripotencyLag
