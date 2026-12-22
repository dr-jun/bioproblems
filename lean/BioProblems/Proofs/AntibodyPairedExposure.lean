import BioProblems.Statements.AntibodyPairedExposure
open BioProblems.Statements.AntibodyPairedExposure

namespace BioProblems.Proofs.AntibodyPairedExposure

/- PMC11755617 · Tables 1 and 4, Fig. 3 and appendix · https://pmc.ncbi.nlm.nih.gov/articles/PMC11755617/ -/
theorem solution_printed_counter :
    (pairs.filter fun x => x.1 > x.2).length ≠ 8 := by decide

theorem solution_counts :
    (pairs.filter fun x => x.1 > x.2).length = 10 ∧
    (pairs.filter fun x => 2*x.1 > 3*x.2).length = 2 := by decide

theorem solution_regression (a b c z : ℝ) (ha : 0 < a) :
    loss a b c z - loss a b c (b/a) = a*(z-b/a)^2 := by
  unfold loss
  field_simp
  ring

theorem solution_unique (a b c z : ℝ) (ha : 0 < a) (hz : z ≠ b/a) :
    loss a b c (b/a) < loss a b c z := by
  apply sub_pos.mp
  rw [solution_regression a b c z ha]
  exact mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))

theorem solution_leave_out (x y r a b : ℝ) (h : a ≠ x^2)
    (hr : a*r=b) :
    y-x*((b-x*y)/(a-x^2)) = a*(y-x*r)/(a-x^2) := by
  rw [← hr]
  have hh := sub_ne_zero.mpr h
  field_simp
  ring

theorem solution_extension (f : ℕ → ℝ) (u : ℕ)
    (hu : u ∉ pairs.map Prod.fst) :
    ∃ g h : ℕ → ℝ, (∀ x ∈ pairs.map Prod.fst, g x = f x ∧ h x = f x) ∧
    g u = 0 ∧ h u = 1 := by
  refine ⟨fun x => if x = u then 0 else f x, fun x => if x = u then 1 else f x,?_,by simp,by simp⟩
  intro x hx
  have ne : x ≠ u := by rintro rfl; contradiction
  simp [ne]

end BioProblems.Proofs.AntibodyPairedExposure
