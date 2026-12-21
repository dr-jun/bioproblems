import BioProblems.Statements.ExposureEquivalence
open BioProblems.Statements.ExposureEquivalence

namespace BioProblems.Proofs.ExposureEquivalence

/- PMC9504927, Eqs 1–6b, Table 4 · https://doi.org/10.1002/cpt.2618 -/
theorem solution_medians :
    closer 52 60 41 40 ∧ closer 59 70 46 48 ∧ closer 71 86 50 56 ∧
    closer 27 30 21 21 ∧ closer 30 36 23 24 ∧ closer 36 44 27 28 := by
  norm_num [closer]
theorem solution_normalized (a b c x y : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hx : 0≤x) (hy : x<y) :
    c/(a+b*y) < c/(a+b*x) := by
  have hh : 0<y := by linarith
  exact div_lt_div_of_pos_left hc (by positivity) (by nlinarith)
theorem solution_equivalence (x y u v : ℝ) (hu : 0<u) (hv : 0<v) :
    x/u=y/v ↔ x*v=y*u := div_eq_div_iff hu.ne' hv.ne'

end BioProblems.Proofs.ExposureEquivalence
