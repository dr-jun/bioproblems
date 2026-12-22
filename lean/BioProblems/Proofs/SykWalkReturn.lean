import BioProblems.Statements.SykWalkReturn
open BioProblems.Statements.SykWalkReturn

namespace BioProblems.Proofs.SykWalkReturn

/- PMC5376343 · Random walk transition, stationary equation and reweighted distance · https://pmc.ncbi.nlm.nih.gov/articles/PMC5376343/ -/
theorem solution_regular (s : Finset ℕ) (w : ℕ → ℝ) (q : ℝ)
    (h : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, (1-q)*w i/(∑ j ∈ s, w j))+q=1 := by
  rw [← Finset.sum_div,← Finset.mul_sum,mul_div_cancel_right₀ _ h.ne']
  ring

theorem solution_terminal (q : ℝ) (h : q < 1) :
    q + (∑ _i ∈ (∅ : Finset ℕ), (1-q)) < 1 ∧ q + (1-q)=1 := by simp [h]

theorem solution_l1 {ι : Type} [Fintype ι] (P : ι → ι → ℝ)
    (q : ℝ) (v x y : ι → ℝ) (hq : q ≤ 1)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) :
    (∑ j, |jump P q v x j - jump P q v y j|) ≤ (1-q)*∑ i, |x i-y i| := by
  have localBound (j : ι) :
      |jump P q v x j-jump P q v y j| ≤ (1-q)*∑ i, |x i-y i| * P i j := by
    unfold jump
    rw [add_sub_add_left_eq_sub,← mul_sub,← Finset.sum_sub_distrib,
       abs_mul, abs_of_nonneg (sub_nonneg.mpr hq)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hq)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [← sub_mul, abs_mul, abs_of_nonneg (hp i j)]
  refine le_trans (Finset.sum_le_sum fun j _ => localBound j) (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hr,mul_one]

theorem solution_unique {ι : Type} [Fintype ι] (P : ι → ι → ℝ)
    (q : ℝ) (v x y : ι → ℝ) (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (h0 : 0 < q) (h1 : q ≤ 1) (hx : jump P q v x=x) (hy : jump P q v y=y) : x=y := by
  have h := solution_l1 P q v x y h1 hp hr
  rw [hx,hy] at h
  funext i
  by_contra he
  have ht : 0 < ∑ j, |x j-y j| := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr he))
    (Finset.single_le_sum (f:=fun j => |x j-y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  nlinarith [mul_pos h0 ht]

theorem solution_reweight (d p p₀ : ℝ) (hd : 0 < d) (hp : 0 < p) :
    d * p₀ / p < d ↔ p₀ < p := by rw [div_lt_iff₀ hp,mul_lt_mul_iff_right₀ hd]

end BioProblems.Proofs.SykWalkReturn
