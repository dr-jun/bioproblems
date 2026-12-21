import BioProblems.Statements.ClonalClockShift
open BioProblems.Statements.ClonalClockShift

namespace BioProblems.Proofs.ClonalClockShift

/- STAR Methods, driver evolution, Eqs. (1)–(8), CRR and COR
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8109274.1/PMC8109274.1.xml -/

theorem solution_first_hit (H T R : ℝ) (hR : 0 < R) :
    H - arrival H T R = (1-1/R)*max (H-T) 0 := by
  unfold arrival
  split
  next h => rw [max_eq_right (by linarith : H-T ≤ 0)]; ring
  next h => rw [max_eq_left (by linarith : 0 ≤ H-T)]; field_simp; ring

theorem solution_after_hit : (60:ℝ)-arrival 60 80 2 ≠ (1-1/2)*(60-80) := by
  norm_num [arrival]

theorem solution_clock (b s z t : ℝ) :
    (2*b)*(s/2)*t+z = b*s*t+z := by ring

theorem solution_drift (x y b d : ℝ)
    (_hb : 0 < x+(1+b)*y) (hd : 0 < x+(1-d)*y) :
    x/(x+(1-d)*y)*((1+b)*y/(x+(1+b)*y)) -
    ((1-d)*y/(x+(1-d)*y))*(x/(x+(1+b)*y)) =
    (b+d)*x*y/((x+(1-d)*y)*(x+(1+b)*y)) := by
  field_simp
  ring

theorem solution_bayes (p q a : ℝ) (ha : 0 < a) (hq : q < 1)
    (hp : 0 < a*q+(1-a)*p) (hn : 0 < a*(1-q)+(1-a)*(1-p)) :
    (a*q/(a*q+(1-a)*p))/(a*(1-q)/(a*(1-q)+(1-a)*(1-p))) = risk p q a := by
  unfold risk
  have hr : 0 < 1-q := by linarith
  field_simp

theorem solution_wrong_prevalence :
    risk (1/4) (1/2) (1/2) ≠ (1:ℝ)/2/(1-1/2)*((1/2*(1-1/2)+1/2*(1-1/4))/(1/4*1/2+1/2*1/4)) := by
  norm_num [risk]

end BioProblems.Proofs.ClonalClockShift
