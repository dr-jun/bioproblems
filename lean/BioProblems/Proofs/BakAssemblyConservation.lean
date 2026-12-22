import BioProblems.Statements.BakAssemblyConservation
open BioProblems.Statements.BakAssemblyConservation

namespace BioProblems.Proofs.BakAssemblyConservation

/- PMC5095668 · Fig. 2, Models I and II, Eqs. (1)–(17) and Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5095668/ -/
theorem solution_printed (a b c d u v : ℝ) :
    (-a+2*b-u+v)+2*(a-2*b-c+d)+4*(c-d)+(u-v) = errorTerm a b c d := by
  unfold errorTerm
  ring
theorem solution_positive_error : 0 < errorTerm 1 0 0 0 := by norm_num [errorTerm]
theorem solution_interface (n f g : ℝ) : n*(-2*(f-g))+(2*n)*(f-g)=0 := by ring
theorem solution_repaired (a b c d u v : ℝ) :
    (-2*(a-b)-u+v)+2*(a-b-2*(c-d))+4*(c-d)+(u-v) = 0 := by ring
theorem solution_release (m c a k h : ℝ) : (k*m*a-h*c)+(-k*m*a+h*c)=0 := by ring
theorem solution_threshold (m l d : ℝ) (hd : 0 < d) (hl : 0 < l) (hm : 0 < m) :
    m*Real.exp (-d*(Real.log (m/l)/d)) = l := by
  rw [neg_mul,mul_div_cancel₀ _ hd.ne',Real.exp_neg,Real.exp_log (div_pos hm hl)]
  field_simp
theorem solution_order (x y l d : ℝ) (hl : 0 < l) (hd : 0 < d)
    (hx : 0 < x) (h : x < y) : Real.log (x/l)/d < Real.log (y/l)/d := by
  exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos hx hl) (div_lt_div_of_pos_right h hl)) hd

end BioProblems.Proofs.BakAssemblyConservation
