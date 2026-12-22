import BioProblems.Statements.QuartetDesign
open BioProblems.Statements.QuartetDesign

namespace BioProblems.Proofs.QuartetDesign

/- 2503.13925 · Partition counts preceding Fig quartet_prop and Empirical vs. Theoretical Results · https://arxiv.org/src/2503.13925 -/
theorem solution_partition (k : ℝ) :
    1+4*(k-1)+3*(k-1)+6*(k-1)*(k-2)+(k-1)*(k-2)*(k-3) = k^3 := by ring
theorem solution_max (k : ℕ) (h : 2 ≤ k) (ne : k ≠ 4) : known k < known 4 := by
  by_cases hk : k ≤ 4
  · interval_cases k <;> norm_num [known] at *
  have h5 : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
  let z : ℝ := k-5
  have hz : 0 ≤ z := sub_nonneg.mpr h5
  have gap : 0 < 45*z^3 + 291*z^2 + 495*z + 249 := by positivity
  rw [nonvacuous,known,div_lt_div_iff₀ (by positivity) (by norm_num)]
  dsimp [z] at gap
  linarith
theorem solution_without_replacement : known 4 < 1 ∧ known 4 > 0 := by
  norm_num [known]
theorem solution_iid (p q r s : ℝ) :
    6*p^2*q^2 + 12*p^2*q*r + 12*p^2*q*s =
    6*p^2*q*(q+2*r+2*s) := by ring
theorem solution_finite_two_each :
    ((6:ℝ)+4*3*4:ℝ)/70 > known 4 := by norm_num [known]

end BioProblems.Proofs.QuartetDesign
