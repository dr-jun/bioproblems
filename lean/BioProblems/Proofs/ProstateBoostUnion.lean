import BioProblems.Statements.ProstateBoostUnion
open BioProblems.Statements.ProstateBoostUnion

namespace BioProblems.Proofs.ProstateBoostUnion

/- PMC5930745 · Generation of contours, IMRT planning, Results Fig. 2, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC5930745/ -/
theorem solution_union {α : Type} (R : α → α → Prop) (s t : Set α) :
    grow R (s ∪ t) = grow R s ∪ grow R t := by
  ext x
  simp only [grow, Set.mem_ofPred_eq, Set.mem_union]
  aesop

theorem solution_partition (p m u both po mo outside : ℝ)
    (hp : both+po=p) (hm : both+mo=m) (hu : both+po+mo=u) (ht : outside+u=100) :
    both=p+m-u ∧ po=u-m ∧ mo=u-p ∧ outside=100-u := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem solution_label : (86 : ℝ) ≠ 74 ∧ (86+74-93 : ℝ) = 67 ∧
    (93-74 : ℝ) = 19 ∧ (93-86 : ℝ) = 7 := by norm_num

theorem solution_fraction : (80 : ℝ)*(80/38+3)/5 ≠ 80 ∧
    (80 : ℝ)*(80/38+3)/5 = 1552/19 ∧ (95 : ℝ)*(95/35+3)/5 = 760/7 := by norm_num

theorem solution_least {α : Type} (R : α → α → Prop) (s t u : Set α) :
    grow R (s ∪ t) ⊆ u ↔ grow R s ⊆ u ∧ grow R t ⊆ u := by
  rw [solution_union, Set.union_subset_iff]

end BioProblems.Proofs.ProstateBoostUnion
