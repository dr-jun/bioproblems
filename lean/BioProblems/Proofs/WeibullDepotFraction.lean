import BioProblems.Statements.WeibullDepotFraction
open BioProblems.Statements.WeibullDepotFraction

namespace BioProblems.Proofs.WeibullDepotFraction

/- PMC12607281 · Eqs. (1)–(7), Table 1 and Results on oral bioavailability · https://pmc.ncbi.nlm.nih.gov/articles/PMC12607281/ -/
theorem solution_mass (a g p q : ℝ) : (a-g-p+q)+(p-q)+(-a) = -g := by ring
theorem solution_whole (d c a : ℝ) (hc : 0 < c) (e : d-c*a=0) :
    a=d/c := by rw [eq_div_iff hc.ne']; nlinarith
theorem solution_repair (d c f a : ℝ) (hc : 0 < c) (e : f*d-c*a=0) :
    a=f*d/c := by rw [eq_div_iff hc.ne']; nlinarith
theorem solution_bias (d c f : ℝ) (hd : 0 < d) (hc : 0 < c) (hf : f < 1) :
    f*d/c < d/c := div_lt_div_of_pos_right (by nlinarith) hc
theorem solution_example : (1:ℝ) ≠ 28/100 ∧ 1-28/100=(18:ℝ)/25 := by norm_num
theorem solution_alias (f k z : ℝ) (hz : 0 < z) : f/z*(k*z)=f*k := by
  field_simp
theorem solution_repaired_balance (g u f : ℝ) :
    (f*u-g)-u+((1-f)*u)= -g := by ring
theorem solution_depot (d f t : ℝ) (hd : 0 < d) (hf : 0 ≤ f) (ht : 0 ≤ t) :
    0 < d*Real.exp (-f*t) ∧ d*Real.exp (-f*t) ≤ d := by
  constructor
  · positivity
  · exact mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.mpr (by nlinarith))

end BioProblems.Proofs.WeibullDepotFraction
