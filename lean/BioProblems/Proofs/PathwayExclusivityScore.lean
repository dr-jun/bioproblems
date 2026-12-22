import BioProblems.Statements.PathwayExclusivityScore

noncomputable section
namespace BioProblems.Proofs.PathwayExclusivityScore
open BioProblems.Statements.PathwayExclusivityScore

theorem solution_optimal_coverage (h c : ℕ) (hc : c ≤ 1) (hf : c ≤ h) :
    row h c ≤ row h (hit h) ∧ (row h c = row h (hit h) ↔ c = hit h) := by
  unfold row hit
  split <;> omega

theorem solution_gene_bound_counterexample :
    (0:ℕ)+0 ≤ 1 ∧ ¬ ((1:ℕ)+1 ≤ 1) ∧ pairScore 1 1 = 2 := by
  norm_num [pairScore,row,hit]

theorem solution_disjoint_optimum (u v : ℕ) (hd : u+v ≤ 1) :
    pairScore u v ≤ pairScore 1 0 := by
  have h : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [pairScore,row,hit]

theorem solution_increment (h : ℕ) :
    row (h+1) (hit (h+1)) - row h (hit h) = if h=0 then 1 else -1 := by
  by_cases h0 : h = 0
  · subst h; norm_num [row,hit]
  · simp [row,hit,h0]

theorem solution_permutation_distance : min (4:ℕ) 0 = 0 ∧ (1:ℕ) ≠ min 4 0 := by decide

end BioProblems.Proofs.PathwayExclusivityScore
