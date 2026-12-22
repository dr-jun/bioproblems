import BioProblems.Statements.ThresholdNoiseResponse
open BioProblems.Statements.ThresholdNoiseResponse

namespace BioProblems.Proofs.ThresholdNoiseResponse

/- PMC4982223 · Eqs. (2)–(7), (15)–(25), Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4982223/ -/
theorem solution_crossing (m d : ℝ) (hd : 0 ≤ d) :
    spread m d = if m+d ≤ 0.8 then 0 else if 0.8 < m-d then 1 else 1/2 := by
  unfold spread response
  split_ifs <;> linarith
theorem solution_opposite_effects :
    spread 0.7 0 < spread 0.7 0.2 ∧ spread 0.9 0.2 < spread 0.9 0 := by
  norm_num [spread,response]
theorem solution_quadratic_majorant (m x a : ℝ) (hm : m < 0.8) (ha : 0 ≤ a) :
    response x * (0.8-m+a)^2 ≤ (x-m+a)^2 := by
  unfold response
  split_ifs with h
  · rw [one_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [zero_mul]; exact sq_nonneg _
theorem solution_moment_bound {n : ℕ} (p x : Fin n → ℝ) (m v a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : m < 0.8) (ha : 0 ≤ a)
    (hmass : ∑ i, p i = 1) (hcenter : ∑ i, p i*(x i - m) = 0)
    (hvar : ∑ i, p i*(x i - m)^2 = v) :
    (∑ i, p i*response (x i)) * (0.8-m+a)^2 ≤ v+a^2 := by
  calc
    _ ≤ ∑ i, p i*(x i - m + a)^2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (solution_quadratic_majorant m (x i) a hm ha) (hp i)
    _ = ∑ i, (p i*(x i-m)^2 + p i*(x i-m)*(2*a) + p i*a^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = v+a^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hmass,hcenter,hvar]
      ring
theorem solution_cantelli (p v c : ℝ) (hc : 0 < c) (hv : 0 ≤ v)
    (h : p*(c+v/c)^2 ≤ v+(v/c)^2) : p ≤ v/(v+c^2) := by
  rw [le_div_iff₀ (by positivity)]
  have hc2 : 0 < c^2 := by positivity
  have id : (p*(c+v/c)^2 - (v+(v/c)^2))*c^2 =
      (p*(v+c^2)-v)*(v+c^2) := by field_simp; ring
  have hx : (p*(v+c^2)-v)*(v+c^2) ≤ 0 := by
    rw [← id]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hc2.le
  exact le_of_not_gt fun hgt => (not_lt_of_ge hx) (mul_pos (sub_pos.mpr hgt) (by positivity))
theorem solution_noise_positive (d σ t : ℝ) (hd : 0 < d) (hs : 0 < σ) (ht : 0 < t) :
    0 < varianceAt d σ t := by
  have h : Real.exp (-2*d*t) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hd) ht
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h)) (by positivity)
theorem solution_boundary_lipschitz_fails (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L) :
    ∃ y : ℝ, 0 < y ∧ y < δ ∧ L*y < Real.sqrt y := by
  have hp : 0 < min δ (min 1 (1/(L+1))) := by positivity
  obtain ⟨t,ht,hu⟩ := exists_between hp
  rw [lt_min_iff,lt_min_iff] at hu
  have he : t*(L+1)<1 := (lt_div_iff₀ (by positivity : 0 < L+1)).mp hu.2.2
  refine ⟨t^2,by positivity,?_,?_⟩
  · nlinarith [hu.1,hu.2.1]
  · rw [Real.sqrt_sq ht.le]
    have ha : L*t < 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right ha ht]
theorem solution_correct_interior (x y b : ℝ) (hb : 0 < b) (hy : b^2 ≤ y) (hx : y ≤ x) :
    0 ≤ Real.sqrt x - Real.sqrt y ∧ Real.sqrt x - Real.sqrt y ≤ (x-y)/(2*b) := by
  have hy0 : 0 ≤ y := le_trans (sq_nonneg _) hy
  have hxy := Real.sqrt_le_sqrt hx
  have hby := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_sq hb.le] at hby
  refine ⟨sub_nonneg.mpr hxy,?_⟩
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hxy)
    _ = x-y := by nlinarith [Real.sq_sqrt hy0, Real.sq_sqrt (hy0.trans hx)]
theorem solution_additive_support (m s c : ℝ) (hs : 0 < s) :
    ∃ z : ℝ, m+s*z < -c := by
  refine ⟨(-c-m-1)/s, ?_⟩
  rw [mul_div_cancel₀ _ hs.ne']
  linarith

end BioProblems.Proofs.ThresholdNoiseResponse
