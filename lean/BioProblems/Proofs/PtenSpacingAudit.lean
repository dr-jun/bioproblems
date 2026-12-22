import BioProblems.Statements.PtenSpacingAudit

noncomputable section
namespace BioProblems.Proofs.PtenSpacingAudit
open BioProblems.Statements.PtenSpacingAudit

theorem solution_corrected_variance {n : ℝ} (hn : 2 ≤ n) :
    (singleVar n+(n-2)*pairCov n)/(n-1) = correctedVar n := by
  have h : 0 < n-1 := by linarith
  have : 0 < n := by linarith
  unfold singleVar pairCov gapFactor correctedVar
  field_simp
  ring

theorem solution_wrong_center :
    meanY 4 ≠ (4-1)*meanY 4 ∧ correctedVar 4 ≠ singleVar 4/3 := by
  norm_num [meanY,correctedVar,singleVar,gapFactor]

theorem solution_markov {n p : ℝ} (hn : 2 ≤ n) (hp : p*((n-1)*meanY n) ≤ meanY n) :
    p ≤ 1/(n-1) := by
  have hg : 0 < n := by linarith
  have h : 0 < meanY n := by unfold meanY; positivity
  rw [le_div_iff₀ (by linarith : 0 < n-1)]
  exact le_of_mul_le_mul_right (by rw [mul_assoc,one_mul]; exact hp) h

theorem solution_asymptotic_gap {n : ℝ} (hn : 4 ≤ n) :
    (n-2)^2*meanY n^2 ≥ n/40*((n-1)*singleVar n) := by
  have h : 0 < n := by linarith
  unfold meanY singleVar gapFactor
  field_simp
  rw [← sub_nonneg]
  generalize hm : n = z
  have hz : 4 ≤ z := by linarith
  let w := z-4
  have hw : 0 ≤ w := by unfold w; linarith
  rw [show z=w+4 by unfold w; ring]
  ring_nf
  positivity

theorem solution_range (n a : ℕ) (h : a+2=n) (s : ℝ) :
    n*(1-s)*s^(n-1)+s^n = s^(a+1)*((a+2:ℝ)-(a+1:ℝ)*s) := by
  subst n
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [show a+2-1=a+1 by omega, pow_succ s (a+1)]
  ring

end BioProblems.Proofs.PtenSpacingAudit
