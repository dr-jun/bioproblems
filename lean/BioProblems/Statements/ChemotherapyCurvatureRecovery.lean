import Mathlib

namespace BioProblems.Statements.ChemotherapyCurvatureRecovery

noncomputable section

/- PMC6007023, Eqs. 2 and 3. j is the shared crowding-dependent return
flux. p,r are cycling cells, x,y arrested cells. a,b,d are effective
rates at the fixed concentration, l is λ and u is the recovery rate. -/
def total (l j a b d u p r x y : ℝ) :=
  (-l*p+j-a*p+u*x) + (2*l*p-j-b*r+u*y) +
    (a*p-d*x-u*x) + (b*r-d*y-u*y)
-- Second derivative at x=y=0 by differentiating the total slope.
def bend (l j a b d p r : ℝ) :=
  l*(-l*p+j-a*p)-d*(a*p+b*r)
def gap (l j a b d p r : ℝ) := bend l j 0 0 0 p r - bend l j a b d p r

theorem nonvacuous :
    total 2 1 3 2 1 4 1 3 0 0 = 2 ∧ gap 2 1 3 2 1 1 3 = 15 := by
  norm_num [total,gap,bend]

end

end BioProblems.Statements.ChemotherapyCurvatureRecovery
