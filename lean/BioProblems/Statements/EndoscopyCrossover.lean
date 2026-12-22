import Mathlib

namespace BioProblems.Statements.EndoscopyCrossover

/- PMC9575225 · Statistical analysis, Figs. 2–4 (independent crossover pairs), Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC9575225/ -/
def levelsL : List ℕ :=
  [15,16,15,16,15,16,17,16,15,14,15,16,17,18,17,16,17,18,19,18,17,16,17,18,17,16,15,16,17,16]
def levelsC : List ℕ :=
  [15,16,17,18,17,16,17,18,17,18,17,16,17,18,19,20,19,18,19,20,21,20,19,18,19,20,19,20,19]
def marksL : List Bool :=
  [true,false,true,false,true,true,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,false,false,false,true,true,false,true]
def marksC : List Bool :=
  [true,true,true,false,false,true,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,false,true,true,false,true,false,true]

def follows (v : List (ℕ × Bool)) : Bool :=
  (v.zip v.tail).all (fun z => if z.1.2 then z.1.1+1 == z.2.1 else z.2.1+1 == z.1.1)

def crosses (v : List (ℕ × Bool)) : List ℕ :=
  ((v.zip v.tail).filter (fun z => z.1.2 && !z.2.2)).map (fun z => 5*(z.1.1+z.2.1))

theorem nonvacuous : levelsL.length=30 ∧ marksL.length=30 ∧ levelsC.length=29 ∧
    marksC.length=29 := by decide

end BioProblems.Statements.EndoscopyCrossover
