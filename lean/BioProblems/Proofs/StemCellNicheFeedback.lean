import BioProblems.Statements.StemCellNicheFeedback

/-!
# BioProblems Proof: Stem-Cell Niche Integral Feedback Setpoint & Exact Adaptation (H1)
Problem ID: `stem-cell-niche-integral-feedback`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.StemCellNicheFeedback

open BioProblems.Statements.StemCellNicheFeedback

theorem solution_H1 : TargetH1 := by
  intro p lam₁ lam₂ α β γ Nstar hp1 hp2 hmono hpN
  rcases hp1 with ⟨hlam1, _, hβ, _, hNstar, hgap⟩
  rcases hp2 with ⟨hlam2, _, _, _, _, _⟩
  let Sstar : ℝ := (α - γ * Nstar) / (β * Nstar)
  have hβN : 0 < β * Nstar := mul_pos hβ hNstar
  have hSpos : 0 < Sstar := div_pos (by linarith) hβN
  have hbal : α - β * Sstar * Nstar - γ * Nstar = 0 := by
    dsimp [Sstar]
    have hne : β * Nstar ≠ 0 := ne_of_gt hβN
    field_simp [hne]
    ring
  have hEq1 : IsPositiveEquilibrium p lam₁ α β γ Sstar Nstar := by
    refine ⟨hSpos, hNstar, ?_, hbal⟩
    rw [hpN]
    ring
  have hEq2 : IsPositiveEquilibrium p lam₂ α β γ Sstar Nstar := by
    refine ⟨hSpos, hNstar, ?_, hbal⟩
    rw [hpN]
    ring
  have hUniq : ∀ S N : ℝ, IsPositiveEquilibrium p lam₁ α β γ S N → S = Sstar ∧ N = Nstar := by
    intro S N ⟨hS, _, hzero, hNbal⟩
    have hlamS : lam₁ * S ≠ 0 := ne_of_gt (mul_pos hlam1 hS)
    have hpzero : 2 * p N - 1 = 0 := by
      have hmul : (2 * p N - 1) * (lam₁ * S) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hlamS
    have hpEq : p N = p Nstar := by linarith
    have hN : N = Nstar := hmono.injective hpEq
    rw [hN] at hNbal
    have hS_eq : S = Sstar := by
      dsimp [Sstar]
      have hne : β * Nstar ≠ 0 := ne_of_gt hβN
      apply (eq_div_iff hne).2
      linarith
    exact ⟨hS_eq, hN⟩
  refine ⟨Sstar, ⟨hEq1, hEq2, hUniq⟩, ?_⟩
  intro S' hS'
  exact (hUniq S' Nstar hS'.1).1

end BioProblems.Proofs.StemCellNicheFeedback
