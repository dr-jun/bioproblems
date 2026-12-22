import BioProblems.Statements.DeathSwitchSinks
open BioProblems.Statements.DeathSwitchSinks

namespace BioProblems.Proofs.DeathSwitchSinks

/- PMC2832675 · Tables 1–2, Fig. 4, Methods (asynchronous dynamics) · https://pmc.ncbi.nlm.nih.gov/articles/PMC2832675/ -/
theorem solution_wiring (b r n c i a d o m p : Bool)
    (h : rules b [r,n,c,i,a,d,o,m,p] = [r,n,c,i,a,d,o,m,p]) :
    [r,n,c,i,a,d,o,m,p] = wire b n i d p := by
  simp only [rules, List.cons.injEq] at h
  rcases h with ⟨hr,_,hc,_,ha,_,ho,hm,_⟩
  simp only [wire, ← ho, ← hm, ← ha, ← hr, ← hc]

theorem solution_classify (b n i d p : Bool) :
    rules b (wire b n i d p) = wire b n i d p ↔ modes b n i d p = true := by
  cases b <;> cases n <;> cases i <;> cases d <;> cases p <;> decide

theorem solution_cycle :
    edge (v true false false) (v true false true) = true ∧
    edge (v true false true) (v true true true) = true ∧
    edge (v true true true) (v false true true) = true ∧
    edge (v false true true) (v false true false) = true ∧
    edge (v false true false) (v false false false) = true ∧
    edge (v false false false) (v true false false) = true := by decide

end BioProblems.Proofs.DeathSwitchSinks
