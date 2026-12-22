import BioProblems.Statements.RadioembolizationVoxelBias
open BioProblems.Statements.RadioembolizationVoxelBias

namespace BioProblems.Proofs.RadioembolizationVoxelBias

/- PMC11489031 · Activity quantification and Dosimetry algorithms, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11489031/ -/
theorem solution_mass {ι : Type} (I : Finset ι) (x : ι → ℝ) (d : ℝ)
    (h : 0 < ∑ i ∈ I, x i) :
    ∑ i ∈ I, calibrate (x i) (∑ j ∈ I, x j) d = d := by
  unfold calibrate
  rw [← Finset.mul_sum,div_mul_cancel₀ _ h.ne']

theorem solution_exact (x y s t : ℝ) (ht : 0 < t) :
    calibrate y t s = x ↔ s*y=t*x := by
  rw [calibrate, div_mul_eq_mul_div,div_eq_iff ht.ne',mul_comm x t]

theorem solution_scale (x y u : ℝ) (h : 0 < x+y) (hu : 0 < u) :
    calibrate (u*x) (u*x+u*y) (x+y) = x := by
  rw [solution_exact _ _ _ _ (by rw [← mul_add]; positivity)]
  ring

theorem solution_blur (x y u : ℝ) :
    (1-u)*x+u*y + (u*x+(1-u)*y) = x+y ∧
    ((1-u)*x+u*y=x ↔ u=0 ∨ y=x) := by
  constructor
  · ring
  · rw [← sub_eq_zero,show (1-u)*x+u*y-x=u*(y-x) by ring,mul_eq_zero,sub_eq_zero]

theorem solution_hidden :
    calibrate 2 (2+2) 4 ≠ 1 ∧ calibrate 2 (2+2) 4 ≠ 3 ∧
    calibrate 2 (2+2) 4 + calibrate 2 (2+2) 4 = 1+3 := by norm_num [calibrate]

end BioProblems.Proofs.RadioembolizationVoxelBias
