import BioProblems.Statements.ConjugateClock
open BioProblems.Statements.ConjugateClock

namespace BioProblems.Proofs.ConjugateClock

/- Models (1a)–(4b), Table 1, Figs. 2–6, extinction and damping
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11698905.1/PMC11698905.1.xml -/

theorem solution_release_swap (a b c : ℝ) (hc : 0 < c) :
    release a b c = release b a c ↔ a=b := by
  simp [release,hc.ne',eq_comm]

theorem solution_table_counterexample :
    release 2 1 (27/2) ≠ release 1 2 (27/2) ∧
    release 2 1 (27/2) = (27,27/2) := by norm_num [release]

theorem solution_coexistence (a b r d g h : ℝ) (ha : 0<a) (hg : 0<g) (hh : 0<h) :
    let E := r*(a+b)/(a*g)
    let T := d*r*(a+b)/(g*h)
    let C := d*r^2*(a+b)/(a*g*h)
    ((h+r*b)/a)*T-g*E*T+a*C-d*E=0 ∧ r*T-g*E*T+b*C=0 ∧ g*E*T-(a+b)*C=0 := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end BioProblems.Proofs.ConjugateClock
