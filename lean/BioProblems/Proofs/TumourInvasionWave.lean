import BioProblems.Statements.TumourInvasionWave

/-!
# BioProblems Proof: Tumour Invasion Degenerate Flux & Speed Comparison Core (H1)
Problem ID: `tumour-invasion-minimal-wave-speed`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.TumourInvasionWave

open BioProblems.Statements.TumourInvasionWave

theorem solution_H1 : TargetH1 := by
  intro n m₁ m₂ κ h1 h2 hm hκ
  rcases h1 with ⟨hn, _, _, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold crossDiffusivity
    nlinarith
  · unfold netProliferation
    nlinarith
  · intro hm₁
    have h1' : 0 < κ * n := mul_pos hκ hn
    have h2' : 0 < κ * n * m₁ := mul_pos h1' hm₁
    linarith

end BioProblems.Proofs.TumourInvasionWave
