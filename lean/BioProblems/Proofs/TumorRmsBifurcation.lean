import BioProblems.Statements.TumorRmsBifurcation
open BioProblems.Statements.TumorRmsBifurcation

namespace BioProblems.Proofs.TumorRmsBifurcation

/- PMC4022610 · Eq. 1, Fig. 1, Methods and expression grouping · https://pmc.ncbi.nlm.nih.gov/articles/PMC4022610/ -/
theorem solution_distance (x y : ℝ) : dispersion x y = (x-y)^2/4 := by
  unfold dispersion
  ring

theorem solution_group (x y a b : ℝ) :
    (dispersion x y + dispersion a b)/2 - dispersion ((x+a)/2) ((y+b)/2)
      = ((x-y)-(a-b))^2/16 := by
  simp only [solution_distance]
  ring

theorem solution_equality (x y a b : ℝ) :
    (dispersion x y + dispersion a b)/2 = dispersion ((x+a)/2) ((y+b)/2)
      ↔ x-y = a-b := by
  rw [← sub_eq_zero, solution_group]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]
    ring

theorem solution_ambiguity :
    dispersion 2 3 = dispersion 3 2 ∧ dispersion ((2+3)/2) ((3+2)/2) = 0 ∧
    dispersion ((2+2)/2) ((3+3)/2) = 1/4 := by norm_num [dispersion]

theorem solution_centered_sum {ι : Type} (t : Finset ι) (x : ι → ℝ) (m : ℝ)
    (h : ∑ i ∈ t, x i = t.card*m) :
    ∑ i ∈ t, (x i-m)^2 = ∑ i ∈ t, (x i)^2 - t.card*m^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,h]
  ring

end BioProblems.Proofs.TumorRmsBifurcation
