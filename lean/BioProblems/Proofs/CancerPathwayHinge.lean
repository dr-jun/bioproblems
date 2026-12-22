import BioProblems.Statements.CancerPathwayHinge
open BioProblems.Statements.CancerPathwayHinge

namespace BioProblems.Proofs.CancerPathwayHinge

/- PMC2242820 · Methods, regularized multitask learning, display equations e001–e002 and immediately following hinge definition · https://pmc.ncbi.nlm.nih.gov/articles/PMC2242820/ -/
theorem solution_margin_counter : raw 2 < 0 ∧ hinge 2 = 0 ∧ raw (-1) ≠ hinge (-1) := by
  norm_num [raw,hinge]

theorem solution_unbounded {ι : Type} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (y : ι → ℝ) (hy : y i * y i = 1) (B : ℝ) :
    ∃ b : ℝ, (∑ j ∈ s, raw (y j*b)) < B := by
  refine ⟨y i*(2-B),?_⟩
  rw [← Finset.add_sum_erase _ _ hi]
  have h : (∑ j ∈ s.erase i, raw (y j*(y i*(2-B)))) ≤ 0 :=
    Finset.sum_nonpos (fun _ _ => min_le_right _ _)
  have u : raw (y i*(y i*(2-B))) ≤ 1-y i*(y i*(2-B)) := min_le_left _ _
  rw [← mul_assoc,hy] at u ⊢
  linarith

theorem solution_repair (m : ℝ) :
    0 ≤ hinge m ∧ (hinge m = 0 ↔ 1 ≤ m) := by
  unfold hinge
  constructor
  · exact le_max_right _ _
  · constructor
    · intro h
      linarith [le_max_left (1-m) (0:ℝ)]
    · intro h
      exact max_eq_right (by linarith)

theorem solution_bias_interval (b : ℝ) (l : -1 ≤ b) (h : b ≤ 1) :
    hinge b + hinge (-b) = 2 := by
  unfold hinge
  rw [max_eq_left (by linarith : 0 ≤ 1-b),max_eq_left (by linarith : 0 ≤ 1- -b)]
  ring

theorem solution_profile (a b c u : ℝ) (ha : 0 < a) :
    cost a b c u-cost a b c (b/a) = a*(u-b/a)^2 := by
  unfold cost
  field_simp
  ring

theorem solution_shared_unique (a b c u : ℝ) (ha : 0 < a) (h : u ≠ b/a) :
    cost a b c (b/a) < cost a b c u := by
  apply sub_pos.mp
  rw [solution_profile _ _ _ _ ha]
  exact mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

end BioProblems.Proofs.CancerPathwayHinge
