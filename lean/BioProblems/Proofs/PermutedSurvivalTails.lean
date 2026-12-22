import BioProblems.Statements.PermutedSurvivalTails

namespace BioProblems.Proofs.PermutedSurvivalTails

/- PMC4423942 · Eq. (1), Exact and approximate log-rank distribution, TCGA cancer data, Fig. S6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4423942/ -/
open BioProblems.Statements.PermutedSurvivalTails

theorem solution_indicator (x z : ℝ) :
    hit x z = left x z + right x z - atom x z := by
  unfold hit left right atom
  rcases le_total 0 x with h|h <;> rcases le_total 0 z with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k]
    split_ifs <;> simp_all <;> grind
  · rw [abs_of_nonneg h,abs_of_nonpos k]
    split_ifs <;> simp_all <;> grind
  · rw [abs_of_nonpos h,abs_of_nonneg k]
    split_ifs <;> simp_all <;> grind
  · rw [abs_of_nonpos h,abs_of_nonpos k]
    split_ifs <;> simp_all <;> grind

theorem solution_distribution {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (z : ℝ) :
    (∑ i ∈ s, w i * hit (v i) z) =
    (∑ i ∈ s, w i * left (v i) z)+(∑ i ∈ s, w i * right (v i) z)-
    (∑ i ∈ s, w i * atom (v i) z) := by
  simp only [solution_indicator,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem solution_zero_counter :
    (left 0 0+left (1/2) 0+left (-1/2) 0+right 0 0+right (1/2) 0+right (-1/2) 0)/3
      = 4/3 ∧ (hit 0 0+hit (1/2) 0+hit (-1/2) 0)/3=1 := by
  norm_num [left,right,hit]

theorem solution_incoming (n m t r c v z : ℝ) :
    (step n m t r c v 0 ≤ z ↔ v ≤ z+c*((m-r)/(n-t))) ∧
    (step n m t (r-1) c v 1 ≤ z ↔ v ≤ z-c*(1-(m-r+1)/(n-t))) := by
  unfold step
  rw [show m-(r-1)=m-r+1 by ring]
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_grid_induction (a b x y X Y R d : ℝ) (t : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : d^t*X ≤ x ∧ x ≤ X) (hy : d^t*Y ≤ y ∧ y ≤ Y)
    (hr : d*R ≤ a*X+b*Y ∧ a*x+b*y ≤ R) :
    d^(t+1)*R ≤ a*x+b*y ∧ a*x+b*y ≤ R := by
  refine ⟨?_,hr.2⟩
  rw [pow_succ,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hr.1 (pow_nonneg hd t))
  rw [mul_add,mul_left_comm _ a,mul_left_comm _ b]
  exact add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)

theorem solution_total_error (e p q P Q : ℝ) (he : 0 ≤ e)
    (hp : p ≤ P ∧ P ≤ (1+e)*p) (hq : q ≤ Q ∧ Q ≤ (1+e)*q)
    (h : p+q ≤ 1) :
    p+q ≤ min 1 (P+Q) ∧ min 1 (P+Q) ≤ (1+e)*(p+q) ∧ 1 ≤ 1+e := by
  refine ⟨le_min h (add_le_add hp.1 hq.1),?_,by linarith⟩
  rw [mul_add]
  exact le_trans (min_le_right _ _) (add_le_add hp.2 hq.2)

theorem solution_rational_grid (n : ℕ) (hn : 0 < (n : ℝ)) (e : ℝ) (he : 0 ≤ e)
    (he' : e ≤ 1) : 1 ≤ (1+e)*(1-e/(2*n))^n := by
  have h : e/(2*n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have a : 0 < n := by exact_mod_cast hn
    have b : (1:ℝ) ≤ n := by exact_mod_cast a
    linarith
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(e/(2*n)) by linarith) n
  rw [← sub_eq_add_neg, mul_neg, show (n:ℝ)*(e/(2*n))=e/2 by field_simp, ← sub_eq_add_neg] at hb
  exact le_trans (by nlinarith : 1 ≤ (1+e)*(1-e/2)) (mul_le_mul_of_nonneg_left hb (by positivity))

theorem solution_sparse_score (n : ℝ) (h : 1 < n) :
    (1-1/n)^2 / ((1/n)*(1-1/n)) = n-1 := by
  have hn : 0 < n := by linarith
  have hp : 0 < 1-1/n := by rw [sub_pos,div_lt_iff₀ hn]; linarith
  field_simp

theorem solution_gaussian_gap :
    2*Real.exp (-(9/2)) < 1/20 ∧ (1:ℝ)/20 < 1/10 := by
  have he : (8:ℝ)/3 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have a := pow_lt_pow_left₀ he (by norm_num) (show 4 ≠ 0 by norm_num)
  rw [← Real.exp_nat_mul] at a
  have h : 40 < Real.exp (9/2) := by
    apply lt_trans _ (Real.exp_lt_exp.mpr (by norm_num : (4:ℕ)*(1:ℝ) < 9/2))
    exact lt_trans (by norm_num) a
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem solution_tail_superuniform {ι : Type*} (s : Finset ι) (w V : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (α : ℝ) (hα : 0 ≤ α) :
    (∑ i ∈ s.filter (fun i => (∑ j ∈ s.filter (fun j => |V i| ≤ |V j|), w j) ≤ α), w i) ≤ α := by
  let A := s.filter (fun i => (∑ j ∈ s.filter (fun j => |V i| ≤ |V j|), w j) ≤ α)
  change (∑ i ∈ A, w i) ≤ α
  by_cases h : A.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image A (fun j => |V j|) h
    apply le_trans _ (Finset.mem_filter.mp hi).2
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hm j hj⟩
    · intro j hj _
      exact hw j (Finset.mem_filter.mp hj).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    exact hα

end BioProblems.Proofs.PermutedSurvivalTails
