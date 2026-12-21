import BioProblems.Statements.LeukemiaHillContraction
open BioProblems.Statements.LeukemiaHillContraction

namespace BioProblems.Proofs.LeukemiaHillContraction

/- PMC11003984 · Network selection Eq. 1, regulatory kinetics Eqs. 2–3, perturbation score Eq. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11003984/ -/
theorem solution_sharp (t z : ℝ) :
    z*(1+t)^2 ≤ den t z ∧ (den t z=z*(1+t)^2 ↔ t*z=1) := by
  have h : den t z-z*(1+t)^2=(1-t*z)^2 := by unfold den; ring
  constructor
  · linarith [sq_nonneg (1-t*z)]
  · rw [← sub_eq_zero, h,sq_eq_zero_iff,sub_eq_zero,eq_comm]
theorem solution_bound (t z : ℝ) (ht : 0<t) (hz : 0<z) :
    z*|t^2-1|/den t z ≤ |t-1|/(1+t) := by
  rw [div_le_div_iff₀ (show 0<den t z by unfold den; positivity) (by positivity : 0<1+t),
    show t^2-1=(t-1)*(1+t) by ring,abs_mul,abs_of_pos (by positivity : 0<1+t)]
  nlinarith [mul_le_mul_of_nonneg_left (solution_sharp t z).1 (abs_nonneg (t-1))]
theorem solution_endpoint (N p : ℝ) : N+(N-N)*p=N := by ring

end BioProblems.Proofs.LeukemiaHillContraction
