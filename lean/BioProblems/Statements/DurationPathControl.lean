import Mathlib

namespace BioProblems.Statements.DurationPathControl

/- PMC3763581 · Problem 1, Example 4 and 8, Eqs. (10)–(12), (30)–(43) · https://pmc.ncbi.nlm.nih.gov/articles/PMC3763581/ -/
def schedules : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => ((schedules k).map fun l => ([0,0]++l).take (k+1)) ++
           ((schedules k).map fun l => ([1,1,0]++l).take (k+1))
def fw (x : List Bool) : List Bool := match x with
  | [_,b,c,d,_,f,g] => [!f,!b && (d || f),!g,d,b || !g,c || d,!b || g]
  | _ => []
def start := [true,false,true,false,true,false,false]
def bill (x : List Bool) : List ℕ → ℕ
  | [] => if x.headD false then 10 else 0
  | i::xs => (if x.headD false then 1 else 0) + bill (if i=0 then fw x else x) xs
def mass (u m : List ℕ) : ℕ :=
  ((u.zip m).map fun (a,b) => if a=0 then (if b=0 then 8 else 2)
        else (if b=0 then 1 else 9)).prod
def step (x : List ℕ) (u : ℕ) : List ℕ :=
  match x with
  | [a,b,c,d,_] => [1-u,1-a,b,1-c,d]
  | _ => []
def finalCost (w : List ℕ) := (w.foldl step [0,0,0,0,0]).sum
def printed (a b c d : ℕ) := [a,a,b,b+c,c+d]
def rows (a b c d : ℕ) : Bool :=
  decide (a+b ≤ 1 ∧ c ≤ a ∧ b+d ≤ 1 ∧ 0 ≤ c+d ∧ c+d ≤ 1)
theorem nonvacuous : [0,0,1,1,0] ∈ schedules 5 := by decide

end BioProblems.Statements.DurationPathControl
