import Mathlib

namespace BioProblems.Statements.PembrolizumabProfileDesign

/- PMC10771435 · Results Figs. 5–8, protocol set P, sensitivity table, Methods profile likelihood and site-of-action model · https://pmc.ncbi.nlm.nih.gov/articles/PMC10771435/ -/
def window (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 = 4 ∧ 5 ≤ t.2.1 ∧ t.2.1 ≤ 10 ∧ 16 ≤ t.2.2 ∧ t.2.2 ≤ 30

theorem nonvacuous : window (4,5,16) ∧ window (4,10,30) := by norm_num [window]

end BioProblems.Statements.PembrolizumabProfileDesign
