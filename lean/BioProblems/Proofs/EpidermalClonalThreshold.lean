import BioProblems.Statements.EpidermalClonalThreshold

noncomputable section
namespace BioProblems.Proofs.EpidermalClonalThreshold
open BioProblems.Statements.EpidermalClonalThreshold

theorem solution_overlap : holo 1 20 ∧ 20≤20*1 ∧ 20*1≤19*20 := by unfold holo; omega

theorem solution_ambiguity (n : ℕ) :
    (∃ a : ℕ, 20*a≤n ∧ n≤20*a ∧ 20*a≤19*n) ↔ 20∣n := by
  constructor
  · rintro ⟨a,h,g,_⟩; exact ⟨a,by omega⟩
  · rintro ⟨a,rfl⟩; exact ⟨a,by omega,by omega,by omega⟩

theorem solution_partition (a n : ℕ) :
    (holo a n ∧ ¬ mero a n ∧ ¬ para a n) ∨ (mero a n ∧ ¬ holo a n ∧ ¬ para a n) ∨
    (para a n ∧ ¬ holo a n ∧ ¬ mero a n) := by
  unfold holo mero para; omega

theorem solution_uncertain (a b n : ℕ) (hab : a≤b) :
    (∀ t, a≤t → t≤b → holo t n) ↔ holo b n := by
  unfold holo
  constructor
  · intro h; exact h b hab le_rfl
  · intro h t ht hu; omega

theorem solution_marker :
    (2:ℝ)*6=1*3+3*3 ∧ (1:ℝ)<2 ∧ ¬ (1:ℝ)<1 := by norm_num

end BioProblems.Proofs.EpidermalClonalThreshold
