import BioProblems.Statements.CarcinogenesisRank
open BioProblems.Statements.CarcinogenesisRank

namespace BioProblems.Proofs.CarcinogenesisRank

/- PMC2797326, Eqs 1–3, Tables 1–3 and Discussion · https://doi.org/10.1371/journal.pone.0008520 -/
theorem solution_rank_one (e : ℝ) (he : 0<e) :
    e*1+e*1 = (2*e)*1 ∧ Real.sqrt 2*e < 2*e := by
  have h : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨by ring,mul_lt_mul_of_pos_right h he⟩
theorem solution_row (n : ℕ) (x : Fin n → ℝ) (δ : ℝ) (h : ∀ i, |x i|≤δ) :
    |∑ i, x i| ≤ rowBound n δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [rowBound] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

end BioProblems.Proofs.CarcinogenesisRank
