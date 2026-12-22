import BioProblems.Statements.FrontRoughnessForce

namespace BioProblems.Proofs.FrontRoughnessForce

/- PMC8065107 · Results (1)–(2), Fig. 4, Supplement §8 pp.11–12 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8065107/ -/
open BioProblems.Statements.FrontRoughnessForce

theorem solution_rescale (k r a g l t e : ℝ) (hk : 0 < k) (hr : 0 < r) :
    corrected k a (r^2) g l t e/(k*r^4) =
      (a/r^2-1)^2/2 + (g/(k*r^2))*(l/r)^2/2 - (-t/(k*r^3))*(e/r) := by
  unfold corrected
  field_simp
  ring

theorem solution_mismatch :
    (1:ℝ)*1 ≠ -(1*1) ∧ printed 1 1 1 2 4 1 1 = printed 1 1 1 2 6 1 1 ∧
    corrected 1 1 1 2 6 1 1 - corrected 1 1 1 2 4 1 1 = 20 := by
  norm_num [printed,corrected]

theorem solution_increment (k a b g l h t e : ℝ) :
    corrected k a b g (l+h) t e - corrected k a b g l t e = g*h*(l+h/2) := by
  unfold corrected
  ring

theorem solution_lags (u : ℕ → ℝ) (m : ℝ) (n r : ℕ) :
    (∑ i ∈ Finset.range n, ((2*m-u i)-(2*m-u (i+r)))^2) =
      ∑ i ∈ Finset.range n, (u i-u (i+r))^2 := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem solution_center (u : ℕ → ℝ) (m : ℝ) (n : ℕ)
    (h : (∑ i ∈ Finset.range n, u i)=n*m) :
    (∑ i ∈ Finset.range n, (2*m-u i)) = n*m := by
  rw [Finset.sum_sub_distrib,h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end BioProblems.Proofs.FrontRoughnessForce
