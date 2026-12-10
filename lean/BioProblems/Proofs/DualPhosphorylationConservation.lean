import BioProblems.Statements.DualPhosphorylationConservation

/-!
# BioProblems Proof: Dual Phosphorylation Stoichiometric Conservation (H1)
Problem ID: `dual-phosphorylation-monostationarity`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.DualPhosphorylationConservation

open BioProblems.Statements.DualPhosphorylationConservation

theorem solution_H1 : TargetH1 := by
  intro r x
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dS0 dS1 dS2 dES0 dES1 dFS2 dFS1
    ring
  · unfold dE dES0 dES1
    ring
  · unfold dF dFS2 dFS1
    ring
  · intro hpos hzero
    unfold dES0 at hzero
    have hne : r.k2 + r.k3 ≠ 0 := ne_of_gt hpos
    apply (eq_div_iff hne).2
    linarith

end BioProblems.Proofs.DualPhosphorylationConservation
