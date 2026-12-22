import BioProblems.Statements.TumorSourceSeparation
open BioProblems.Statements.TumorSourceSeparation

namespace BioProblems.Proofs.TumorSourceSeparation

/- PMC2835777 · Eqs. (1)–(4), Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2835777/ -/
theorem solution_net (x y g d q : ℝ) :
    first x g q + second x y d q = g*x+d*y := by
  unfold first second
  ring

theorem solution_fraction (x y g d q : ℝ) :
    second x y d q*(x+y)-y*(g*x+d*y) = x*(q*(x+y)+(d-g)*y) := by
  unfold second
  ring

theorem solution_inverse (x y g d : ℝ) (hd : g ≠ d) :
    ((g*x+d*y)-d*(x+y))/(g-d) = x := by
  apply (div_eq_iff (sub_ne_zero.mpr hd)).2
  ring

theorem solution_identifiability (x y g d p q : ℝ) :
    curve x y g d p = curve x y g d q ↔ x = 0 ∨ d = g ∨ p = q := by
  have h : curve x y g d p - curve x y g d q = x*((d-g)*(p-q)) := by
    unfold curve first second
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, mul_eq_zero,sub_eq_zero,sub_eq_zero]

end BioProblems.Proofs.TumorSourceSeparation
