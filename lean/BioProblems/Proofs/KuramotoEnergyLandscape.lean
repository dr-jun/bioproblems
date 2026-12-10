import BioProblems.Statements.KuramotoEnergyLandscape

/-!
# BioProblems Proof: Kuramoto Neural Oscillator Potential Energy Landscape (H1)
Problem ID: `kuramoto-critical-connectivity-threshold`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.KuramotoEnergyLandscape

open BioProblems.Statements.KuramotoEnergyLandscape

theorem solution_H1 : TargetH1 := by
  intro n A θ c hA
  have hterm : ∀ i j : Fin n, 0 ≤ A i j * (1 - Real.cos (θ j - θ i)) := by
    intro i j
    have hcos : Real.cos (θ j - θ i) ≤ 1 := Real.cos_le_one _
    exact mul_nonneg (hA i j) (sub_nonneg.mpr hcos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold kuramotoEnergy
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  · intro hsync
    unfold kuramotoEnergy
    have hzero : ∀ i j : Fin n, A i j * (1 - Real.cos (θ j - θ i)) = 0 := by
      intro i j
      rw [hsync j i, sub_self, Real.cos_zero, sub_self, mul_zero]
    simp [hzero]
  · unfold kuramotoEnergy
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hsub : θ j + c - (θ i + c) = θ j - θ i := by ring
    rw [hsub]
  · rintro ⟨i₀, j₀, hA0, hcos0⟩
    unfold kuramotoEnergy
    have hpos_term : 0 < A i₀ j₀ * (1 - Real.cos (θ j₀ - θ i₀)) :=
      mul_pos hA0 (sub_pos.mpr hcos0)
    have hinner : 0 < ∑ j : Fin n, A i₀ j * (1 - Real.cos (θ j - θ i₀)) :=
      lt_of_lt_of_le hpos_term
        (Finset.single_le_sum (fun j _ => hterm i₀ j) (Finset.mem_univ j₀))
    have houter : 0 < ∑ i : Fin n, ∑ j : Fin n, A i j * (1 - Real.cos (θ j - θ i)) :=
      lt_of_lt_of_le hinner
        (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i₀))
    linarith

end BioProblems.Proofs.KuramotoEnergyLandscape
