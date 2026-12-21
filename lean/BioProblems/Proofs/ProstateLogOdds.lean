import BioProblems.Statements.ProstateLogOdds
open BioProblems.Statements.ProstateLogOdds

namespace BioProblems.Proofs.ProstateLogOdds

/- PMC8070719, Supplement S1.1, Eqs. S1.1–S1.2, shared CTL killing term · https://doi.org/10.3390/cancers13081872 -/
theorem solution_composition (m n r s h : ℝ) (hm : 0 < m) (hn : 0 < n) :
    (m*(s-h)*(m+n)-m*(m*(s-h)+n*(r-h)))/(m+n)^2 =
    frac m n*(1-frac m n)*(s-r) := by
  unfold frac
  have hh := add_pos hm hn
  field_simp
  ring
theorem solution_log (r s h : ℝ) : (s-h)-(r-h) = s-r := by ring
theorem solution_threshold (m n a b y : ℝ) (hp : 0 < m*a+n*b) :
    y ≤ frac (m*a) (n*b) ↔ y*n*b ≤ (1-y)*m*a := by
  unfold frac
  rw [le_div_iff₀ hp]
  constructor <;> intro he <;> linarith
theorem solution_schedule (u t a b : ℝ) :
    (t-u)*a+u*b=t*a+u*(b-a) := by ring
theorem solution_order (x y a b t : ℝ) (hx : x ≤ y) (h : a ≤ b) :
    (t-x)*a+x*b ≤ (t-y)*a+y*b := by
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]

end BioProblems.Proofs.ProstateLogOdds
