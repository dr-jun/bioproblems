import BioProblems.Statements.StemLandscapePitchfork
open BioProblems.Statements.StemLandscapePitchfork

namespace BioProblems.Proofs.StemLandscapePitchfork

/- PMC4136825 · Eq. (1), Figs. 1D, 3A–B, 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4136825/ -/
theorem solution_eliminate (A B b x y : ℝ) (hb : b ≠ 0) (hx : rhs A b x y = 0) :
    rhs B b y x = 0 ↔ y = B+b+(A*B-b^2)*hill x/b-B*x/b := by
  unfold rhs at *
  have e : B+b+(A*B-b^2)*hill x/b-B*x/b = B*hill y+b*(1-hill x) := by
    field_simp
    linear_combination B*hx
  rw [e, sub_eq_zero, eq_comm]

theorem solution_modes (A b d z : ℝ) :
    (A*d-1-z)^2-(-b*d)^2 = ((A-b)*d-1-z)*((A+b)*d-1-z) := by ring

theorem solution_cubic (A b d e f u : ℝ) (hl : (A-b)*d-1 ≠ 0)
    (h : ((A-b)*d-1)*u+(A-b)*e/2 = 0) :
    (A+b)*(e*u+f/6) = (A+b)*(f/6-(A-b)*e^2/(2*((A-b)*d-1))) := by
  congr 1
  field_simp
  linear_combination 12*e*h

theorem solution_distinct (u v b p q : ℝ) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    0 < (u+v)^2-4*(u*v-b^2*p*q) := by
  nlinarith [sq_nonneg (u-v), show 0 < b^2*p*q by positivity]

end BioProblems.Proofs.StemLandscapePitchfork
