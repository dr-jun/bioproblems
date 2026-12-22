import BioProblems.Statements.DialysisProfile

namespace BioProblems.Proofs.DialysisProfile
open BioProblems.Statements.DialysisProfile

theorem solution_profile (A B C x : ℝ) (h : 0 < A) :
    profileLoss A B C x=C-B^2/A+A*(x-B/A)^2 := by
  unfold profileLoss
  field_simp
  ring

theorem solution_unique (A B C x : ℝ) (h : 0 < A) (hn : x ≠ B/A) :
    profileLoss A B C (B/A) < profileLoss A B C x := by
  rw [solution_profile A B C (B/A) h,solution_profile A B C x h,sub_self]
  linarith [mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem solution_degenerate (C x y : ℝ) : profileLoss 0 0 C x = profileLoss 0 0 C y := by
  simp [profileLoss]

theorem solution_rebound (u v p q : ℝ) :
    (p^2+q^2)*(u^2+v^2)-(p*u+q*v)^2=(p*v-q*u)^2 := by ring

theorem solution_iqr : ¬((16.05:ℝ) ≤ 21.78 ∧ (21.78:ℝ) ≤ 13.41) := by norm_num

theorem solution_quantile (l m u : ℝ) (hl : l ≤ m) (hu : m ≤ u) :
    0 ≤ u-l ∧ (l=16.05 → m=21.78 → 21.78 ≤ u) := by
  exact ⟨sub_nonneg.mpr (hl.trans hu),fun _ h => h ▸ hu⟩

end BioProblems.Proofs.DialysisProfile
