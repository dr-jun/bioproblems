import BioProblems.Statements.SpatialCompetitionBudget
open BioProblems.Statements.SpatialCompetitionBudget

namespace BioProblems.Proofs.SpatialCompetitionBudget

/- PMC8906648 · Methods, VNHD and CT-MTD versus AT, Figs. 4–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8906648/ -/
theorem solution_rule (n m : ℕ) :
    (onNext true n m = false ↔ 2*n < m) ∧
    (onNext false n m = true ↔ m ≤ n) := by simp [onNext]

theorem solution_borders :
    onNext true 2499 5000 = false ∧ onNext false 5000 5000 = true := by decide

theorem solution_contact {r rr rs edge empty free : ℕ}
    (h : empty+2*rr+rs+edge=4*r)
    (h₁ : free ≤ empty) (h₂ : empty ≤ 4*free) :
    free+2*rr+rs+edge ≤ 4*r ∧ 4*r ≤ 4*free+2*rr+rs+edge ∧
    (free = 0 ↔ 2*rr+rs+edge=4*r) := by omega

theorem solution_competition {r e f a b c d u v : ℕ}
    (h : e+2*a+b+u=4*r) (k : f+2*c+d+v=4*r) :
    e < f ↔ 2*c+d+v < 2*a+b+u := by omega

theorem solution_square (n : ℕ) : 4*(n+1)^2=2*(2*n*(n+1))+4*(n+1) := by ring

theorem solution_gain (a b c d : ℤ) : (a-b)-(c-d)=(a-c)-(b-d) := by ring

theorem solution_examples :
    (1776:ℤ)-1662=114 ∧ (392:ℤ)-372=20 ∧ (362:ℤ)-345=17 ∧
    (1776:ℤ)-1662>392-372 ∧ (392:ℤ)-372>362-345 := by norm_num

end BioProblems.Proofs.SpatialCompetitionBudget
