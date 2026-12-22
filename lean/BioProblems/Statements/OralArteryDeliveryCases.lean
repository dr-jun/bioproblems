import Mathlib

namespace BioProblems.Statements.OralArteryDeliveryCases

/- PMC5433019 · Fig. 3, Tables 1–2, 6–7, Eqs. 1–8, Results and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC5433019/ -/
/-- Values are in tenths of the unit of Tables 6 and 7, with direct delivery last. -/
def laA : List ℕ := [0,98,0,0,0,0,0,0,0,0,0,0,0,0,0,132]
def laB : List ℕ := [75,132,132,0,0,0,0,0,0,0,0,0,0,0,0,132]
def oaA : List ℕ := [0,0,46,0,0,0,0,104,0,1,0,0,0,0,0,0]
def oaB : List ℕ := [0,0,0,56,0,0,0,0,25,1,0,0,0,0,0,0]
def faA : List ℕ := [92,34,3,131,104,65,130,3,126,128,106,129,0,132,73,0]
def faB : List ℕ := [16,0,0,73,121,70,18,59,86,112,96,16,128,131,130,0]
def posAt (xs : List ℕ) := (List.range 16).filter (fun i => 0 < xs[i]?.getD 0)
theorem nonvacuous : laA[1]?=some 98 ∧ laB[0]?=some 75 ∧ oaA[9]?=some 1 := by decide

end BioProblems.Statements.OralArteryDeliveryCases
