import BioProblems.Statements.BreastGeneDependency
open BioProblems.Statements.BreastGeneDependency

namespace BioProblems.Proofs.BreastGeneDependency

/- PMC8305788 · §§2.2–2.4, modified GeneRank Eq. (1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8305788/ -/
theorem solution_restart (l d m : ℝ) (hm : m ≠ 0) :
    (l-d)*m + d*m=m ↔ l=1 := by
  rw [show (l-d)*m+d*m=l*m by ring]
  exact mul_eq_right₀ hm

theorem solution_orientation :
    (1/1 + 1/1:ℝ) ≠ 1 ∧ (1/2:ℝ) ≠ 1 ∧ (1/2+1/2:ℝ)=1 ∧ (1/1:ℝ)=1 := by norm_num

theorem solution_mass {ι : Type} [Fintype ι] (W : ι → ι → ℝ) (d : ℝ) (f r : ι → ℝ)
    (hw : ∀ i, ∑ j, W i j = 1) :
    ∑ j, rankStep W d f r j = (1-d)*(∑ j, f j)+d*(∑ i, r i) := by
  simp only [rankStep,Finset.sum_add_distrib,← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hw,one_mul]

theorem solution_contraction {ι : Type} [Fintype ι] (W : ι → ι → ℝ) (d : ℝ) (f x y : ι → ℝ)
    (h : 0 ≤ d) (hw : ∀ i, ∑ j, W i j = 1) (hp : ∀ i j, 0 ≤ W i j) :
    distance (rankStep W d f x) (rankStep W d f y) ≤ d*distance x y := by
  have key (j : ι) :
      |rankStep W d f x j-rankStep W d f y j| ≤ d*∑ i, W i j * |x i-y i| := by
    unfold rankStep
    rw [add_sub_add_left_eq_sub,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg h]
    apply mul_le_mul_of_nonneg_left _ h
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub,abs_mul,abs_of_nonneg (hp i j)]
  refine le_trans (Finset.sum_le_sum fun j _ => key j) (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hw,one_mul]
  rfl

theorem solution_stopping {ι : Type} [Fintype ι] (W : ι → ι → ℝ) (d : ℝ) (f x r : ι → ℝ)
    (h : 0 ≤ d) (h1 : d < 1) (hw : ∀ i, ∑ j, W i j = 1) (hp : ∀ i j, 0 ≤ W i j)
    (hr : rankStep W d f r=r) :
    distance (rankStep W d f x) r ≤ d/(1-d)*distance x (rankStep W d f x) := by
  have hc := solution_contraction W d f x r h hw hp
  rw [hr] at hc
  have ht : distance x r ≤ distance x (rankStep W d f x) + distance (rankStep W d f x) r := by
    unfold distance
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h1)]
  linarith [mul_le_mul_of_nonneg_left ht h]

end BioProblems.Proofs.BreastGeneDependency
