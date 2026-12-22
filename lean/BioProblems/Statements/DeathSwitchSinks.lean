import Mathlib

namespace BioProblems.Statements.DeathSwitchSinks

/- PMC2832675 · Tables 1–2, Fig. 4, Methods (asynchronous dynamics) · https://pmc.ncbi.nlm.nih.gov/articles/PMC2832675/ -/
def rules (b : Bool) : List Bool → List Bool
  | [r,n,c,i,a,d,o,m,p] =>
    [!c && b, i && r && !d, (b || d) && !n, (n || i) && !m, !p,
     a && m && !n, !n && (r || p), p || (c && !n), o && !n]
  | _ => []

def wire (b n i d p : Bool) : List Bool :=
  let c := (b || d) && !n
  let r := !c && b
  [r,n,c,i,!p,d,!n && (r || p),p || (c && !n),p]

def modes (b n i d p : Bool) : Bool :=
  (!b && !n && !d && !p) || (b && n && i && !d && !p) ||
  (!n && !i && d && !p) || (!n && !i && !d && p)

def edge (x y : List Bool) : Bool :=
  (List.range 9).any fun j =>
    x != y && x.set j ((rules true x)[j]?.getD false) == y

def v (r n c : Bool) : List Bool := [r,n,c,true,false,false,false,false,true]

theorem nonvacuous : rules true (wire true true true false false) =
    wire true true true false false := by decide

end BioProblems.Statements.DeathSwitchSinks
