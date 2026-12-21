import BioProblems.Statements.TumorFluidExchange
open BioProblems.Statements.TumorFluidExchange

namespace BioProblems.Proofs.TumorFluidExchange

/- PMC3694139, Eqs 1–3, 8–16, Fig. 6 and numerical method · https://doi.org/10.1371/journal.pone.0067025 -/
theorem solution_local (g h l b t w x y : ℝ)
    (hx : g*(b-x) = flux l x y w) (hy : h*(y-t) = flux l x y w) :
    (g*h+l*(g+h))*flux l x y w = g*h*l*(b-t-w) := by
  unfold flux at *
  linear_combination -h*l*hx-g*l*hy
theorem solution_coercive (g h l x y : ℝ) (hg : 0 < g) (hh : 0 < h) (hl : 0 ≤ l)
    (hx : g*x+l*(x-y)=0) (hy : h*y+l*(y-x)=0) : x=0 ∧ y=0 := by
  have he : g*x^2+h*y^2+l*(x-y)^2=0 := by linear_combination x*hx+y*hy
  have ha := mul_nonneg hl (sq_nonneg (x-y))
  have hb := mul_nonneg hg.le (sq_nonneg x)
  have hc := mul_nonneg hh.le (sq_nonneg y)
  constructor
  · by_contra hn
    linarith [mul_pos hg (sq_pos_of_ne_zero hn)]
  · by_contra hn
    linarith [mul_pos hh (sq_pos_of_ne_zero hn)]

end BioProblems.Proofs.TumorFluidExchange
