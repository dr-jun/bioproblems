import BioProblems.Statements.GermlineTransportBias
open BioProblems.Statements.GermlineTransportBias

namespace BioProblems.Proofs.GermlineTransportBias

/- PMC11665215, Eqs. (1)–(8), Proposition 2, Theorems 3 and 5, PGCLC application · https://pmc.ncbi.nlm.nih.gov/articles/PMC11665215/ -/
theorem solution_counter (M ε : ℝ) (hm : 0<M) (he : 0<ε) :
    Real.exp (-M/ε) < errorMass (3/4) := by
  have h := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hm) he)
  rw [nonvacuous]
  linarith

theorem solution_margin (r : ℝ) (hr : 0<r) :
    1/(3*(1+2*r))+r/(3*(1+2*r))+r/(3*(1+2*r))=1/3 := by
  field_simp
  ring

theorem solution_corrected (r : ℝ) (hr : 0<r) : errorMass r ≤ 4*r := by
  unfold errorMass
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg r]

theorem solution_entropy_mass (t ε Δ N : ℝ) (ht : 0<t) (he : 0<ε)
    (h : Δ*t ≤ ε*(t*(N-Real.log t))) : t ≤ Real.exp (N-Δ/ε) := by
  rw [← Real.log_le_iff_le_exp ht,le_sub_comm,div_le_iff₀ he]
  apply le_of_mul_le_mul_right _ ht
  linarith

theorem solution_face (w y t : ℝ) (ht : 0≤t) :
    |(1-t)*w+t*y-w|=t*|y-w| := by
  rw [show (1-t)*w+t*y-w=t*(y-w) by ring,abs_mul,abs_of_nonneg ht]

end BioProblems.Proofs.GermlineTransportBias
