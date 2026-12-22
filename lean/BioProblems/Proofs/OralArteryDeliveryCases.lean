import BioProblems.Statements.OralArteryDeliveryCases
open BioProblems.Statements.OralArteryDeliveryCases

namespace BioProblems.Proofs.OralArteryDeliveryCases

/- PMC5433019 · Fig. 3, Tables 1–2, 6–7, Eqs. 1–8, Results and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC5433019/ -/
theorem solution_LA : posAt laA = [1,15] ∧ posAt laB = [0,1,2,15] := by decide
theorem solution_OA : posAt oaA = [2,7,9] ∧ posAt oaB = [3,8,9] := by decide
theorem solution_FA :
    (posAt faA).length+(posAt faB).length=27 ∧ 15 ∉ posAt faA ∧ 15 ∉ posAt faB := by decide
theorem solution_all :
    (∀ i ∈ posAt laA ++ posAt laB, i < 5 ∨ i = 15) ∧
    (∀ i ∈ posAt oaA ++ posAt oaB, i < 10) ∧
    (∀ i ∈ posAt faA ++ posAt faB, i < 15) := by decide
theorem solution_incomplete_list :
    9 ∈ posAt oaA ∧ 9 ∈ posAt oaB ∧
    9 ∉ ([2,7] : List ℕ) ∧ 9 ∉ ([3,8] : List ℕ) := by decide
theorem solution_direct :
    laA[15]?=some 132 ∧ laB[15]?=some 132 ∧ laA[0]?=some 0 := by decide

end BioProblems.Proofs.OralArteryDeliveryCases
