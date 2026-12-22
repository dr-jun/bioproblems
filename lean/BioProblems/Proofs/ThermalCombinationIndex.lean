import BioProblems.Statements.ThermalCombinationIndex
open BioProblems.Statements.ThermalCombinationIndex

namespace BioProblems.Proofs.ThermalCombinationIndex

/- PMC9138677 · Methods (1), CI and DRI classification, Figs. 6–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9138677/ -/
theorem solution_overlap (c : ℝ) : printed c ↔ 11/10 < c := by
  exact ⟨fun h => h.2,fun h => ⟨by linarith,h⟩⟩

theorem solution_partition (c : ℝ) :
    (c < 9/10 ∧ ¬ (9/10 ≤ c ∧ c ≤ 11/10) ∧ ¬ 11/10 < c) ∨
    (9/10 ≤ c ∧ c ≤ 11/10 ∧ ¬ c < 9/10 ∧ ¬ 11/10 < c) ∨
    (11/10 < c ∧ ¬ (9/10 ≤ c ∧ c ≤ 11/10) ∧ ¬ c < 9/10) := by
  rcases lt_or_ge c (9/10) with h|h
  · exact .inl ⟨h,fun d => by linarith [d.1],by linarith⟩
  rcases le_or_gt c (11/10) with v|v
  · exact .inr (.inl ⟨h,v,by linarith,by linarith⟩)
  · exact .inr (.inr ⟨v,fun d => by linarith [d.2],by linarith⟩)

theorem solution_synergy {h r : ℝ} (hr : 0 < r) :
    h+1/r < 9/10 ↔ h < 9/10 ∧ 1 < (9/10-h)*r := by
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hr]
  exact ⟨fun v => ⟨by nlinarith,v⟩,fun v => v.2⟩

theorem solution_affine {k t a b c : ℝ} (hk : 0 < k) (_h : b < c) :
    ((k*a+t)-(k*b+t))/((k*c+t)-(k*b+t)) = (a-b)/(c-b) := by
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub]
  field_simp

theorem solution_example :
    (1:ℝ)/5+1/2 < 9/10 ∧ (4:ℝ)/5+1/2 > 11/10 := by norm_num

end BioProblems.Proofs.ThermalCombinationIndex
