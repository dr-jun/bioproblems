import BioProblems.Statements.EndothelinCompartmentBalance
open BioProblems.Statements.EndothelinCompartmentBalance

namespace BioProblems.Proofs.EndothelinCompartmentBalance

/- PMC11632605 · Eqs. (2)–(12), (17)–(23) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11632605/ -/
theorem solution_occupancy (k j x y : ℝ) (hk : 0 < k) (hj : 0 < j)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    boundET k x < boundET j y ↔ j*x < k*y := by
  unfold boundET
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_unique (a b A B T : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ T) :
    ∃! x, x ∈ Set.Icc 0 T ∧ pool a b A B x = T := by
  have hc : ContinuousOn (pool a b A B) (Set.Icc 0 T) := by
    unfold pool boundET
    refine (continuousOn_id.add (continuousOn_const.mul
      (continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_))).add
      (continuousOn_const.mul (continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_))
    · exact fun x hx => (add_pos_of_pos_of_nonneg ha hx.1).ne'
    · exact fun x hx => (add_pos_of_pos_of_nonneg hb hx.1).ne'
  have hm : StrictMonoOn (pool a b A B) (Set.Icc 0 T) := by
    intro x hx y hy hxy
    have h (k : ℝ) (hk : 0 < k) : boundET k x < boundET k y :=
      (solution_occupancy k k x y hk hk hx.1 hy.1).mpr (mul_lt_mul_of_pos_left hxy hk)
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hxy
      (mul_le_mul_of_nonneg_left (h a ha).le hA)) (mul_le_mul_of_nonneg_left (h b hb).le hB)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ht hc
    (show T ∈ Set.Icc (pool a b A B 0) (pool a b A B T) from
      ⟨by simpa [pool,boundET] using ht, by
        unfold pool boundET
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)⟩)
  exact ⟨x,⟨hx,he⟩,fun y hy => hm.injOn hy.1 hx (hy.2.trans he.symm)⟩

theorem solution_eq12_counter :
    (2:ℝ)-1-2*boundET 1 1 = 0 ∧
    (2:ℝ)-2+1-(1/boundET 1 1)*boundET 1 2 = -1/3 := by norm_num [boundET]

theorem solution_eq12_repair (P h k t R : ℝ) (hh : 0 < h) (hk : 0 < k) (ht : 0 < t) :
    P-h*R*boundET k t = 0 ↔ R=P/(h*boundET k t) := by
  have hp : 0 < h*boundET k t := by unfold boundET; positivity
  rw [eq_div_iff hp.ne']
  constructor <;> intro H <;> linear_combination -H

theorem solution_zero_tissue (P h k R : ℝ) :
    P-h*R*boundET k 0 = 0 ↔ P = 0 := by simp [boundET]

end BioProblems.Proofs.EndothelinCompartmentBalance
