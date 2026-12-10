import BioProblems.Statements.SalmonScalingHomogeneity

/-!
# BioProblems Proof: 4-State DNA Phylogenetic Secant Locus Scaling Homogeneity (H1)
Problem ID: `salmon-conjecture-4state-phylogenetics`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.SalmonScalingHomogeneity

open BioProblems.Statements.SalmonScalingHomogeneity

theorem solution_H1 : TargetH1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro T lam ⟨u, v, w, hT⟩
    refine ⟨fun r i => lam * u r i, v, w, ?_⟩
    intro i j k
    dsimp only
    rw [hT i j k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  · rintro T a b c ⟨u, v, w, hT⟩
    refine ⟨fun r i => a i * u r i, fun r j => b j * v r j, fun r k => c k * w r k, ?_⟩
    intro i j k
    unfold diagScale
    dsimp only
    rw [hT i j k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  · intro p q s
    refine ⟨fun r i => if r.val = 0 then p i else 0,
            fun r j => if r.val = 0 then q j else 0,
            fun r k => if r.val = 0 then s k else 0, ?_⟩
    intro i j k
    simp

end BioProblems.Proofs.SalmonScalingHomogeneity
