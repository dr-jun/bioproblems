import Mathlib

namespace BioProblems.Statements.EpidermalLayerBalance

/- PMC5843350 · Cell lineage model, Eqs. 1–3 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5843350/ -/
def balanced (p q a b c d : ℝ) : Prop :=
  (2*p-1)*a=0 ∧ 2*(1-p)*a+(2*q-1)*b=0 ∧ 2*(1-q)*b=c ∧ c=d
theorem nonvacuous : balanced (1/2) (1/4) 1 2 3 3 := by norm_num [balanced]

end BioProblems.Statements.EpidermalLayerBalance
