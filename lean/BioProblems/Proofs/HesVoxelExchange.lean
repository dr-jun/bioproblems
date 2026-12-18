import BioProblems.Statements.HesVoxelExchange

open BioProblems.Statements.HesVoxelExchange

namespace BioProblems.Proofs.HesVoxelExchange

noncomputable section

/- PMC3565746 · 10.1098/rsif.2012.0988
   §2, Eqs. (2.1)–(2.2), Fig. 2. -/
theorem solution_normalized (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n+1), mass n p k) = 1 := by
  unfold mass
  rw [← add_pow, show p+(1-p) = 1 by ring, one_pow]

theorem solution_positive (n k : ℕ) (hk : k ≤ n) (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    0 < mass n p k := by
  have hc := Nat.choose_pos hk
  have ht := sub_pos.mpr hu
  unfold mass
  positivity

theorem solution_detailed (n : ℕ) (a b p : ℝ) (h : (1-p)*a = p*b) :
    balanced n a b (mass n p) := by
  intro k hk
  have hc : (n.choose (k+1) : ℝ) * (k+1 : ℝ) =
      (n.choose k : ℝ) * ((n-k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold mass
  rw [show (1-p)^(n-k) = (1-p)^(n-(k+1))*(1-p) by rw [← pow_succ, show n-(k+1)+1 = n-k by omega], pow_succ p]
  -- Rearrange the combinatorial factor without any division by probabilities.
  linear_combination p^k*(1-p)^(n-(k+1))*(n.choose k : ℝ)*((n-k : ℕ) : ℝ)*h -
    p^k*(1-p)^(n-(k+1))*p*b*hc

theorem solution_rates (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    balanced n a b (mass n (a/(a+b))) := by
  apply solution_detailed
  field_simp
  ring

/-- Detailed balance fixes the shape, including the zero-total case. -/
theorem solution_proportional (n : ℕ) (a b : ℝ) (hb : 0 < b) (w v : ℕ → ℝ)
    (hw : balanced n a b w) (hv : balanced n a b v) (k : ℕ) (hk : k ≤ n) :
    w k * v 0 = v k * w 0 := by
  induction k with
  | zero => ring
  | succ k ih =>
    have h : k < n := hk
    apply mul_right_cancel₀ (show (k+1 : ℝ)*b ≠ 0 by positivity)
    linear_combination - v 0 * hw k h + w 0 * hv k h +
      ((n-k : ℕ) : ℝ)*a * ih (by omega)

theorem solution_unique (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (w : ℕ → ℝ)
    (hw : balanced n a b w) (hm : (∑ k ∈ Finset.range (n+1), w k) = 1)
    (k : ℕ) (hk : k ≤ n) : w k = mass n (a/(a+b)) k := by
  let v := mass n (a/(a+b))
  have hv : balanced n a b v := solution_rates n a b ha hb
  have nz : 0 < v 0 := solution_positive n 0 (Nat.zero_le _) _ (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))
  have he : (∑ j ∈ Finset.range (n+1), w j * v 0) =
      ∑ j ∈ Finset.range (n+1), v j * w 0 := by
    refine Finset.sum_congr rfl fun j hj => solution_proportional n a b hb w v hw hv j ?_
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hn : (∑ j ∈ Finset.range (n+1), v j) = 1 := solution_normalized n _
  rw [← Finset.sum_mul, ← Finset.sum_mul, hm, hn, one_mul, one_mul] at he
  have h := solution_proportional n a b hb w v hw hv k hk
  rw [← he] at h
  exact mul_right_cancel₀ nz.ne' h

end

end BioProblems.Proofs.HesVoxelExchange
