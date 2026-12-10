import BioProblems.Statements.GiererMeinhardtHomogeneous

/-!
# BioProblems Proof: Gierer-Meinhardt Morphogenesis Homogeneous Steady State (H1)
Problem ID: `stochastic-gierer-meinhardt-2d-uniqueness`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.GiererMeinhardtHomogeneous

open BioProblems.Statements.GiererMeinhardtHomogeneous

theorem solution_H1 : TargetH1 := by
  intro α β σ hα hβ hσ
  dsimp only
  set ustar : ℝ := (β + σ) / α
  set vstar : ℝ := (β + σ) ^ 2 / (α ^ 2 * β)
  have hβσ : 0 < β + σ := by linarith
  have hu_pos : 0 < ustar := div_pos hβσ hα
  have hv_pos : 0 < vstar := div_pos (sq_pos_of_pos hβσ) (mul_pos (sq_pos_of_pos hα) hβ)
  have hαne : α ≠ 0 := ne_of_gt hα
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hβσne : β + σ ≠ 0 := ne_of_gt hβσ
  have hss : IsPositiveSteadyState α β σ ustar vstar := by
    refine ⟨hu_pos, hv_pos, ?_, ?_⟩
    · unfold reactU
      dsimp [ustar, vstar]
      field_simp [hαne, hβne, hβσne]
      ring
    · unfold reactV
      dsimp [ustar, vstar]
      field_simp [hαne, hβne]
      ring
  have huniq : ∀ u v : ℝ, IsPositiveSteadyState α β σ u v → u = ustar ∧ v = vstar := by
    intro u v ⟨_, hv, hru, hrv⟩
    unfold reactU at hru
    unfold reactV at hrv
    have hvne : v ≠ 0 := ne_of_gt hv
    have hu2 : u ^ 2 = β * v := by linarith
    have hdiv : u ^ 2 / v = β := by
      rw [hu2]
      field_simp [hvne]
    have hu_eq : u = ustar := by
      dsimp [ustar]
      rw [hdiv] at hru
      apply (eq_div_iff hαne).2
      linarith
    have hv_eq : v = vstar := by
      rw [hu_eq] at hu2
      dsimp [ustar, vstar] at hu2 ⊢
      have hden : α ^ 2 * β ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_pos hα) hβ)
      apply (eq_div_iff hden).2
      have hsq : ((β + σ) / α) ^ 2 = (β + σ) ^ 2 / α ^ 2 := div_pow _ _ 2
      rw [hsq] at hu2
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hαne
      have hmul := congrArg (fun z => z * α ^ 2) hu2
      rw [div_mul_cancel₀ _ hα2] at hmul
      linarith
    exact ⟨hu_eq, hv_eq⟩
  have hdet : jacDet α β ustar vstar = α * β := by
    unfold jacDet
    dsimp [ustar, vstar]
    field_simp [hαne, hβne, hβσne]
    ring
  refine ⟨hss, huniq, hdet, ?_⟩
  intro hσ0 hlt
  refine ⟨?_, ?_⟩
  · unfold jacTrace
    dsimp [ustar, vstar]
    subst hσ0
    have htr : (-α + 2 * ((β + 0) / α) / ((β + 0) ^ 2 / (α ^ 2 * β))) - β = α - β := by
      field_simp [hαne, hβne]
      ring
    rw [htr]
    linarith
  · rw [hdet]
    exact mul_pos hα hβ

end BioProblems.Proofs.GiererMeinhardtHomogeneous
