import BioProblems.Statements.OrganoidRadial
open BioProblems.Statements.OrganoidRadial

namespace BioProblems.Proofs.OrganoidRadial

/- 2407.06295 · Balancing cell types and spatially uniform growth, division probability and CV loss · https://arxiv.org/src/2407.06295 -/
theorem solution_parity (r b N : ℕ) (h : r+b=N) :
    N%2 ≤ (r-b)+(b-r) := by omega
theorem solution_achievable (N : ℕ) :
    ∃ r b : ℕ, r+b=N ∧ (r-b)+(b-r)=N%2 := by
  exact ⟨N/2,N-N/2,by omega,by omega⟩
theorem solution_uniform (n : ℕ) (d : Fin n → ℝ) (m : ℝ) :
    spread n d m = 0 ↔ ∀ i, d i=m := by
  unfold spread
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]
theorem solution_radial (n : ℕ) (g r : Fin n → ℝ) (c m : ℝ)
    (hr : ∀ i, 0 < r i) (hc : 0 < c) :
    spread n (fun i => c*g i/(r i)^2) m = 0 ↔ ∀ i, g i = m*(r i)^2/c := by
  rw [solution_uniform]
  apply forall_congr'
  intro i
  rw [div_eq_iff (pow_pos (hr i) 2).ne',eq_div_iff hc.ne',mul_comm c]
theorem solution_cv (n : ℕ) (d : Fin n → ℝ) (m : ℝ) (hn : 0 < (n:ℝ)) (hm : 0 < m) :
    spread n d m/(n*m^2) =
      n*(∑ i, (d i/(n*m)-1/n)^2) := by
  unfold spread
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

end BioProblems.Proofs.OrganoidRadial
