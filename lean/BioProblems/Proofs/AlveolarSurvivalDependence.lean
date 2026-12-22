import BioProblems.Statements.AlveolarSurvivalDependence

noncomputable section
namespace BioProblems.Proofs.AlveolarSurvivalDependence
open BioProblems.Statements.AlveolarSurvivalDependence

theorem solution_increment (p : ℝ) (n : ℕ) :
    survives p (n+1)-survives p n=p*(1-p)^n := by unfold survives; ring
theorem solution_bounds (p : ℝ) (h : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    p ≤ survives p (n+1) ∧ survives p (n+1) ≤ 1 := by
  have hp := sub_nonneg.mpr hu
  have he : (1-p)^n ≤ 1 := pow_le_one₀ hp (by linarith)
  unfold survives
  rw [pow_succ]
  constructor <;> nlinarith [pow_nonneg hp n]
theorem solution_frechet (p q : ℝ) (hq : 0 ≤ q) (hl : 2*p-1 ≤ q) (hu : q ≤ p) :
    p ≤ 2*p-q ∧ 2*p-q ≤ min 1 (2*p) := by
  rw [le_min_iff]
  exact ⟨by linarith,by linarith,by linarith⟩
theorem solution_dependence : (1/2:ℝ)<survives (1/2) 2 ∧ survives (1/2) 2<1 := by norm_num [survives]
theorem solution_endpoints (n : ℕ) : survives 0 (n+1)=0 ∧ survives 1 (n+1)=1 := by simp [survives]

end BioProblems.Proofs.AlveolarSurvivalDependence
