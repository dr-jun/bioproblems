import BioProblems.Statements.ClusterMomentJets
open BioProblems.Statements.ClusterMomentJets

namespace BioProblems.Proofs.ClusterMomentJets

/- eqn:generalode, eqn:IC, eqn:total_cells_final and Parameter estimation · https://arxiv.org/abs/2604.24673 -/
theorem solution_identify (n b p u B P v : ℝ) (hn : 0<n) (h : 0<b*n^2/2+p*n)
    (he : early n b p u=early n B P v) : b=B ∧ p=P ∧ u=v := by
  simp only [early, Prod.mk.injEq] at he
  obtain ⟨a,c,d⟩ := he
  have hb : b=B := by
    apply mul_right_cancel₀ (show n^2 ≠ 0 by positivity)
    linarith
  have hp : p=P := mul_right_cancel₀ hn.ne' c
  subst B
  subst P
  exact ⟨rfl,rfl,mul_right_cancel₀ h.ne' (add_left_cancel d)⟩
theorem solution_degenerate (n u v : ℝ) : early n 0 0 u=early n 0 0 v := by
  simp [early]
theorem solution_size_exponent (x y q r : ℝ) (hq : 0<q) (h1 : q=r) (h2 : q*x=r*y) :
    x=y := by
  subst r
  exact mul_left_cancel₀ hq.ne' h2

end BioProblems.Proofs.ClusterMomentJets
