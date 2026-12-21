import BioProblems.Statements.TumorPressureFlux
open BioProblems.Statements.TumorPressureFlux

namespace BioProblems.Proofs.TumorPressureFlux

/- PMC3734291, Eqs 12–13 and 20–23 · https://doi.org/10.1371/journal.pone.0070395 -/
theorem solution_balance (a b P L p : ℝ) (h : flux a P p + flux b L p = 0) :
    (a+b)*flux a P p = a*b*(P-L) := by
  unfold flux at *
  linear_combination a*h
theorem solution_counterexample :
    (1:ℝ)<3/2 ∧ flux 3 2 (3/2)>flux 1 2 1 ∧
    flux 1 2 (3/2)<flux 1 2 1 ∧ flux 3 2 (3/2)+flux 1 0 (3/2)=0 ∧
    flux 1 2 (3/2)+flux (1/3) 0 (3/2)=0 := by norm_num [flux]

end BioProblems.Proofs.TumorPressureFlux
