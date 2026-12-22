import BioProblems.Statements.EmulsionQuality
open BioProblems.Statements.EmulsionQuality

namespace BioProblems.Proofs.EmulsionQuality

/- PMC6600169 · Eqs 1–3, Tables 10–11 and logistic regression methods · https://pmc-oa-opendata.s3.amazonaws.com/PMC6600169.1/PMC6600169.1.xml -/
theorem solution_scaled (b c h : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) :
    cumulantIndex (h*b) (h^2*c) = cumulantIndex b c := by
  unfold cumulantIndex; field_simp
theorem solution_spec (b c r : ℝ) (h : b ≠ 0) :
    cumulantIndex b c ≤ r ↔ 2*c ≤ r*b^2 := div_le_iff₀ (sq_pos_of_ne_zero h)
theorem solution_joint (n a b x : ℕ) :
    (∃ i j k : ℕ, x+i=a ∧ x+j=b ∧ x+i+j+k=n) ↔
      a+b ≤ n+x ∧ x ≤ a ∧ x ≤ b := by
  constructor
  · rintro ⟨i,j,k,h,g,d⟩; omega
  · intro h; exact ⟨a-x,b-x,n+x-a-b,by omega,by omega,by omega⟩
theorem solution_table :
    (12+8:ℝ)/21=20/21 ∧ (4+2:ℝ)/7=6/7 ∧
    (5+2:ℝ)/7=(4+3:ℝ)/7 ∧ (4:ℝ)/7 < 5/7 := by norm_num
theorem solution_validation (p : ℝ) (h : 0 < p) (g : p < 1) :
    0 < p^7 ∧ p^7 < 1 := ⟨pow_pos h _,pow_lt_one₀ h.le g (by decide)⟩
theorem solution_separator (m b t : ℝ) (hm : 0 < m) (ht : 0 < t) :
    Real.log (1+Real.exp (-(b+t)*m)) < Real.log (1+Real.exp (-b*m)) := by
  apply Real.log_lt_log (by positivity)
  rw [add_lt_add_iff_left,Real.exp_lt_exp]
  nlinarith [mul_pos hm ht]
theorem solution_no_min (n : ℕ) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (j : Fin n) :
    ¬∃ b : ℝ, ∀ c : ℝ,
    (∑ i, Real.log (1+Real.exp (-b*m i))) ≤ ∑ i, Real.log (1+Real.exp (-c*m i)) := by
  rintro ⟨b,h⟩
  apply (h (b+1)).not_gt
  exact Finset.sum_lt_sum_of_nonempty ⟨j,Finset.mem_univ _⟩
    (fun i _ => solution_separator _ b 1 (hm i) zero_lt_one)

end BioProblems.Proofs.EmulsionQuality
