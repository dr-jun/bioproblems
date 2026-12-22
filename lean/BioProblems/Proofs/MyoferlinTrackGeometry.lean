import BioProblems.Statements.MyoferlinTrackGeometry
open BioProblems.Statements.MyoferlinTrackGeometry

namespace BioProblems.Proofs.MyoferlinTrackGeometry

/- PMC3935829 · Methods (1)–(7) and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3935829/ -/
theorem solution_direction {E : Type*} [MetricSpace E] (x y z : E) (h : 0<path x y z) :
    dist x z / path x y z ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg dist_nonneg h.le,(div_le_one h).mpr (dist_triangle x y z)⟩
theorem solution_detour {E : Type*} [MetricSpace E] (x y z : E) (h : x ≠ z)
    (ht : dist x z < path x y z) :
    1 < path x y z / dist x z ∧ dist x z / path x y z < 1 := by
  have hp : 0 < dist x z := dist_pos.mpr h
  exact ⟨(one_lt_div hp).mpr ht,(div_lt_one (hp.trans ht)).mpr ht⟩
theorem solution_trajectory {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u+v‖ ≤ ‖u‖+‖v‖ := norm_add_le _ _
theorem solution_persistence (v : ℝ) (h : v ≠ 0) :
    |v+(-v)| = 0 ∧ 0 < |v|+|-v| := by
  exact ⟨by simp, by simpa using add_pos (abs_pos.mpr h) (abs_pos.mpr h)⟩
theorem solution_adhesion (x y a : ℝ) (ha : 0<a) : x/a ≤ y/a ↔ x ≤ y :=
  div_le_div_iff_of_pos_right ha
theorem solution_frames : (24:ℕ)*60/10=144 ∧ (24:ℕ)*60/10+1=145 := by norm_num
theorem solution_indentation (L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    (Real.sqrt (L*d))^2=L*d ∧ (Real.sqrt L*Real.sqrt d)^2=L*d := by
  rw [← Real.sqrt_mul hL,Real.sq_sqrt (mul_nonneg hL hd)]
  exact ⟨rfl,rfl⟩
theorem solution_indent_counter : ((4:ℝ)*Real.sqrt 1)^2≠4*1 := by norm_num

end BioProblems.Proofs.MyoferlinTrackGeometry
