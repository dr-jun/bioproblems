import BioProblems.Statements.TranscriptPeakTies
open BioProblems.Statements.TranscriptPeakTies

namespace BioProblems.Proofs.TranscriptPeakTies

/- PMC9762028 · Methods, circular three- and five-sample peak rules and ranking thresholds · https://pmc.ncbi.nlm.nih.gov/articles/PMC9762028/ -/
theorem solution_three_eight :
    windows [13,6,15,11,8,1,2,3] 3 = [34,32,34,20,11,6,18,22] ∧
    windows [7,4,8,6,5,1,2,3] 3 = [19,18,19,12,8,6,12,14] := by decide

theorem solution_three_ten :
    windows [13,6,15,11,8,1,2,3,4,5] 3 = [34,32,34,20,11,6,9,12,22,24] ∧
    windows [9,6,10,8,7,1,2,3,4,5] 3 = [25,24,25,16,10,6,9,12,18,20] := by decide

theorem solution_tie :
    ¬accept 6 34 19 18 ∧ accept 11 34 19 18 ∧
    ¬accept 6 34 25 24 ∧ accept 11 34 25 24 ∧
    ¬accept 3 10 25 24 ∧ ¬accept 8 10 24 24 := by norm_num [accept]

theorem solution_five :
    windows [13,6,15,11,8,1,2,3] 5 = [53,41,37,25,27,25,39,48] ∧
    windows [13,6,15,11,8,1,2,3,4,5] 5 = [53,41,37,25,18,15,27,31,43,50] ∧
    3*53 < 5*32 ∧ 3*32 < 10*15 := by decide

theorem solution_robust (n b : ℕ) (I : Finset ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ)
    (h : I.Nonempty) :
    (∀ i ∈ I, accept (f i) n (g i) b) ↔
    b < I.inf' h g ∧ 3*n < 10*I.inf' h f := by
  constructor
  · intro H
    obtain ⟨i,hi,ei⟩ := Finset.exists_mem_eq_inf' h g
    obtain ⟨j,hj,ej⟩ := Finset.exists_mem_eq_inf' h f
    rw [ei,ej]
    exact ⟨(H i hi).1,(H j hj).2⟩
  · rintro ⟨h1,h2⟩ i hi
    have h3 := Finset.inf'_le f hi
    exact ⟨lt_of_lt_of_le h1 (Finset.inf'_le g hi),by omega⟩

end BioProblems.Proofs.TranscriptPeakTies
