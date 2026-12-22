import BioProblems.Statements.DurationPathControl
open BioProblems.Statements.DurationPathControl

namespace BioProblems.Proofs.DurationPathControl

/- PMC3763581 · Problem 1, Example 4 and 8, Eqs. (10)–(12), (30)–(43) · https://pmc.ncbi.nlm.nih.gov/articles/PMC3763581/ -/
theorem solution_reduction_failure :
    rows 1 0 0 1 = true ∧ printed 1 0 0 1 = [1,1,0,0,1] ∧
    finalCost (printed 1 0 0 1) = 0 ∧ finalCost [1,1,0,0,0] = 1 ∧
    [1,1,0,0,0] ∈ schedules 5 ∧
    (schedules 5).all (fun w => decide (1 ≤ finalCost w)) = true := by decide
theorem solution_spurious : (1:ℕ)+0 ≤ 1 ∧ 0 ≤ 1 ∧ 0+1 ≤ 1 ∧
    [1,1,0,0,1] ∉ schedules 5 := by decide
theorem solution_missing : [0,0,1,1,0,0] ∈ schedules 6 ∧ ¬ (1:ℕ) ≤ 0 := by decide
theorem solution_counter :
    let u := [0,0,1,1,0]
    let v := [1,1,0,0,0]
    u ∈ schedules 5 ∧ v ∈ schedules 5 ∧ mass u u = 41472 ∧
    mass v v = 41472 ∧ 20000 ≤ mass u u ∧ bill start u = 2 ∧ bill start v = 4 := by
  decide
theorem solution_optimal (i j : ℕ) (rest : List ℕ) : 2 ≤ bill start (i::j::rest) := by
  by_cases h : i=0 <;> simp [bill,h,start,fw] <;> omega
theorem solution_all_horizons {α : Type} (s : Finset α) (J : α → ℝ)
    (p : α → ℝ) (ρ : ℝ) :
    (∀ x ∈ s, p x < ρ) ∨
    ∃ x ∈ s, ρ ≤ p x ∧ ∀ y ∈ s, ρ ≤ p y → J x ≤ J y := by
  classical
  by_cases h : (s.filter fun x => ρ ≤ p x).Nonempty
  · obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image _ J h
    exact Or.inr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,
      fun y hy hp => hmin y (Finset.mem_filter.mpr ⟨hy,hp⟩)⟩
  · exact Or.inl fun x hx => lt_of_not_ge fun hp => h ⟨x,Finset.mem_filter.mpr ⟨hx,hp⟩⟩
theorem solution_prefix (p q ρ : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (h : p < ρ) : p*q < ρ := (mul_le_of_le_one_right hp hq).trans_lt h

end BioProblems.Proofs.DurationPathControl
