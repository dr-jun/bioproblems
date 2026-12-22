import BioProblems.Statements.StellateInputMemory
open BioProblems.Statements.StellateInputMemory

namespace BioProblems.Proofs.StellateInputMemory

/- PMC3852214 · State transition rules for ordinary, inhibited and activation-only nodes · https://pmc.ncbi.nlm.nih.gov/articles/PMC3852214/ -/
theorem solution_range (x : ℕ) (d : ℤ) (h : x ≤ 2) : state x d ≤ 2 := by
  unfold state
  split_ifs <;> omega

theorem solution_reset (x y : ℕ) (d : ℤ) (h : d ≠ 0) : state x d = state y d := by
  simp [state,h]

theorem solution_memory (ds : List ℤ) (x y : ℕ) :
    run x ds ≠ run y ds ↔ x ≠ y ∧ ∀ d ∈ ds, d = 0 := by
  induction ds generalizing x y with
  | nil => simp [run]
  | cons d ds ih =>
    change run (state x d) ds ≠ run (state y d) ds ↔ _
    rw [ih]
    by_cases h : d = 0
    · simp [h,state]
    · simp [solution_reset x y d h,h]

theorem solution_last (ds zs : List ℤ) (x : ℕ) (d : ℤ)
    (hd : d ≠ 0) (hz : ∀ z ∈ zs, z = 0) :
    run x (ds ++ d::zs) = state 0 d := by
  unfold run
  rw [List.foldl_append,List.foldl_cons,solution_reset _ 0 d hd]
  induction zs with
  | nil => rfl
  | cons a zs ih =>
    have ha := hz a (by simp)
    rw [List.foldl_cons,ha, show state (state 0 d) 0 = state 0 d by simp [state]]
    exact ih fun z h => hz z (by simp [h])

theorem solution_special (a b x : ℕ) :
    (state x (a:ℤ) = min a 2 ↔ a ≠ 0 ∨ x = 0) ∧
    (inhibitory b x ↔ (b=0 ∧ (x=1 ∨ x=2)) ∨ (0<b ∧ x=0)) := by
  unfold state inhibitory
  split_ifs <;> omega

end BioProblems.Proofs.StellateInputMemory
