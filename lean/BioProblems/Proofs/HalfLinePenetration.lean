import BioProblems.Statements.HalfLinePenetration
open BioProblems.Statements.HalfLinePenetration

namespace BioProblems.Proofs.HalfLinePenetration

/- Stokeslets (1)–(4), Brownian motion (5), cell-free comparison (6)–(7), Figs. 5, 8–10
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5702122.1/PMC5702122.1.xml -/

theorem solution_printed_peak (D v t h : ℝ) (hd : 0 < D) (hv : 0 < v)
    (ht : 0 < t) (hh : 0 < h) :
    Statements.HalfLinePenetration.residual D v (-h/(2*t)) (-h/(2*D*t)) < 0 := by
  unfold Statements.HalfLinePenetration.residual
  field_simp
  nlinarith

theorem solution_translation (D v t h x : ℝ) (hd : 0 < D) (ht : 0 < t) :
    h*(-1/(2*t)+v*x/(2*D*t)+x^2/(4*D*t^2)) =
    D*(h*(x^2/(4*D^2*t^2)-1/(2*D*t)))-v*(-h*x/(2*D*t)) := by
  field_simp
  ring

theorem solution_size_order (a b k : ℝ) (ha : 0 < a) (hb : a < b) (hk : 0 < k) :
    k/b < k/a := by exact div_lt_div_of_pos_left hk ha hb

theorem solution_stokes_sign (X Y e A : ℝ) (hr : 0 < X^2+Y^2+e^2)
    (hp : A = X*(X^2+Y^2+2*e^2)/(2*(X^2+Y^2+e^2)^2)) :
    A * (2*(X^2+Y^2+e^2)^2) = X*(X^2+Y^2+2*e^2) := by
  rw [hp]
  field_simp

end BioProblems.Proofs.HalfLinePenetration
