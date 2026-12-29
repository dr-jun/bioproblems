import BioProblems.Statements.WeaklyReversibleStochasticRecurrence

/-!
# Proofs for Weakly Reversible Stochastic Mass-Action Systems Are Positive Recurrent

Complete machine-checked Lean 4 proofs for Sibo Peng, Chen Deng, Yuntao Zou, and Ruixuan Li (2026),
arXiv:2611.36789.
-/

namespace BioProblems.WeaklyReversibleStochasticRecurrence

private lemma chain_cover_aux {m : ℕ} (hm : 0 < m) (q : Fin (m + 1) → ℝ)
    (hmono : ∀ j : Fin m, q j.castSucc < q j.succ) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : ℝ), q 0 ≤ x → x ≤ q ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ j : Fin m, q j.castSucc ≤ x ∧ x ≤ q j.succ := by
  intro k
  induction k with
  | zero =>
    intro hk x hlo hhi
    cases m with
    | zero => omega
    | succ m' =>
      refine ⟨0, hlo, ?_⟩
      have hlt : q 0 < q (0 : Fin (m' + 1)).succ := hmono 0
      have hhi0 : x ≤ q 0 := hhi
      linarith
  | succ k ih =>
    intro hk x hlo hhi
    by_cases hle : x ≤ q ⟨k, by omega⟩
    · exact ih (by omega) x hlo hle
    · refine ⟨⟨k, by omega⟩, le_of_not_ge hle, hhi⟩

theorem solution_chain_of_intervals_covering :
    StatementIntervalChainCovering := by
  constructor
  · intro m A B t q rho hm hq0 hqm hmono hsub hcut
    constructor
    · intro j hj
      exact lt_trans (hcut j hj).1 (hcut j hj).2
    · intro x hxA hxB
      have hlo : q 0 ≤ x := by rw [hq0]; exact hxA
      have hhi : x ≤ q ⟨m, Nat.lt_succ_self m⟩ := by rw [hqm]; exact hxB
      obtain ⟨j, hj1, hj2⟩ := chain_cover_aux hm q hmono m (le_refl m) x hlo hhi
      exact ⟨j, lt_of_lt_of_le (hsub j).1 hj1, lt_of_le_of_lt hj2 (hsub j).2⟩
  · intro A B r hAB hr
    obtain ⟨m, hm⟩ := exists_nat_gt ((B - A) / r)
    have hm_pos : 0 < m := by
      have hpos : 0 < (B - A) / r := div_pos (by linarith) hr
      have hm_real : (0 : ℝ) < (m : ℝ) := lt_trans hpos hm
      exact_mod_cast hm_real
    refine ⟨m, hm_pos, ?_⟩
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [div_lt_iff₀ hmR]
    have h1 := (div_lt_iff₀ hr).mp hm
    linarith

theorem solution_type_k_vs_type_0_face_dominance :
    StatementLocalFaceCoordinateBound := by
  intro d U r p t betaK h C hh htb _hC hr hsum i hi
  have hsingle : (r i - t) * h ^ (p i) ≤ ∑ j ∈ U, (r j - t) * h ^ (p j) := by
    apply Finset.single_le_sum (f := fun j => (r j - t) * h ^ (p j))
    · intro j hj
      have hrj : betaK ≤ r j := hr j hj
      exact mul_nonneg (by linarith) (le_of_lt (Real.rpow_pos_of_pos hh (p j)))
    · exact hi
  have hri : betaK ≤ r i := hr i hi
  have hpow_pos : 0 < h ^ (p i) := Real.rpow_pos_of_pos hh (p i)
  have hstep : (betaK - t) * h ^ (p i) ≤ (r i - t) * h ^ (p i) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpow_pos)
  have hbound : (betaK - t) * h ^ (p i) ≤ C * h ^ betaK :=
    le_trans hstep (le_trans hsingle hsum)
  rw [Real.rpow_sub hh (p i) betaK]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hh betaK) (by linarith)]
  linarith

private def cyclicShift {m : ℕ} (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun k := ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun k := ⟨(k.val + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    by_cases hlt : k.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
      have hsub : k.val + 1 + m - 1 = k.val + m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · have heq : k.val + 1 = m := by omega
      rw [heq, Nat.mod_self]
      have hsub : 0 + m - 1 = m - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv k := by
    apply Fin.ext
    dsimp only
    by_cases hk0 : k.val = 0
    · rw [hk0]
      have h1 : (0 + m - 1) % m = m - 1 := by
        rw [show 0 + m - 1 = m - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have h1 : (k.val + m - 1) % m = k.val - 1 := by
        rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show k.val - 1 + 1 = k.val by omega]
      exact Nat.mod_eq_of_lt k.isLt

theorem solution_weakly_reversible_cycle_flux_balance :
    StatementWeaklyReversibleCycleBalance := by
  intro d m hm y
  dsimp only
  have hzero : ∀ i : Fin d,
      (∑ k : Fin m, (y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k i)) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib]
    have hperm : (∑ k : Fin m, y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i) = ∑ k : Fin m, y k i := by
      exact Equiv.sum_comp (cyclicShift hm) (fun k => y k i)
    rw [hperm, sub_self]
  refine ⟨hzero, ?_⟩
  intro w ⟨k0, hk0⟩
  have hsum : (∑ k : Fin m,
      innerProd w (fun i => y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k i)) = 0 := by
    unfold innerProd
    rw [Finset.sum_comm]
    calc ∑ i : Fin d, ∑ k : Fin m, w i * (y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k i)
        = ∑ i : Fin d, w i * ∑ k : Fin m, (y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ i : Fin d, w i * 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hzero i]
      _ = 0 := by simp
  constructor
  · by_contra hno
    push Not at hno
    have hpos : 0 < innerProd w (fun i => y ⟨(k0.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k0 i) :=
      lt_of_le_of_ne (hno k0) (Ne.symm hk0)
    have hle : innerProd w (fun i => y ⟨(k0.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k0 i) ≤
        ∑ k : Fin m, innerProd w (fun i => y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k i) :=
      Finset.single_le_sum (fun k _ => hno k) (Finset.mem_univ k0)
    linarith
  · by_contra hno
    push Not at hno
    have hneg : innerProd w (fun i => y ⟨(k0.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k0 i) < 0 :=
      lt_of_le_of_ne (hno k0) hk0
    have hle : -(innerProd w (fun i => y ⟨(k0.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k0 i)) ≤
        ∑ k : Fin m, -(innerProd w (fun i => y ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ i - y k i)) :=
      Finset.single_le_sum (fun k _ => neg_nonneg.mpr (hno k)) (Finset.mem_univ k0)
    rw [Finset.sum_neg_distrib, hsum, neg_zero] at hle
    linarith

private lemma fallPow_pos {x y : ℕ} (h : y ≤ x) : 0 < fallPow x y := by
  induction y with
  | zero => simp [fallPow]
  | succ y ih =>
    unfold fallPow
    exact Nat.mul_pos (by omega) (ih (by omega))

private lemma fallPow_eq_zero {x y : ℕ} (h : x < y) : fallPow x y = 0 := by
  induction y with
  | zero => omega
  | succ y ih =>
    unfold fallPow
    by_cases hxy : x ≤ y
    · have hsub : x - y = 0 := by omega
      rw [hsub, zero_mul]
    · omega

private lemma fallPow_mono {x x' y : ℕ} (h : x ≤ x') : fallPow x y ≤ fallPow x' y := by
  induction y with
  | zero => simp [fallPow]
  | succ y ih =>
    unfold fallPow
    exact Nat.mul_le_mul (by omega) ih

theorem solution_poisson_factorial_rate_monotonicity :
    StatementMassActionPropensityProperties := by
  intro d kappa y x x' hkappa
  refine ⟨?_, ?_, ?_⟩
  · intro hge
    unfold massActionPropensity
    exact mul_pos hkappa (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (fallPow_pos (hge i)))
  · intro ⟨i0, hi0⟩
    unfold massActionPropensity
    have hprod : (∏ i : Fin d, (fallPow (x i) (y i) : ℝ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      rw [fallPow_eq_zero hi0]
      norm_num
    rw [hprod, mul_zero]
  · intro hle
    unfold massActionPropensity
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hkappa)
    apply Finset.prod_le_prod
    · intro i _
      exact Nat.cast_nonneg _
    · intro i _
      exact Nat.cast_le.mpr (fallPow_mono (hle i))

theorem solution_lyapunov_foster_drift_summability :
    StatementFosterLyapunovOccupationBound := by
  intro N V indK c b hN hb hV hdrift
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htel : (∑ n ∈ Finset.range N, (V (n + 1) - V n)) = V N - V 0 :=
    Finset.sum_range_sub V N
  have hsum_le : (∑ n ∈ Finset.range N, (V (n + 1) - V n)) ≤
      ∑ n ∈ Finset.range N, (-c + b * indK n) :=
    Finset.sum_le_sum fun n _ => hdrift n
  have hrhs : (∑ n ∈ Finset.range N, (-c + b * indK n)) =
      -(N : ℝ) * c + b * (∑ n ∈ Finset.range N, indK n) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    ring
  have h1 : (N : ℝ) * c - V 0 ≤ b * (∑ n ∈ Finset.range N, indK n) := by
    linarith [hV N]
  have h2 : ((N : ℝ) * c - V 0) / (b * (N : ℝ)) ≤
      (b * (∑ n ∈ Finset.range N, indK n)) / (b * (N : ℝ)) :=
    div_le_div_of_nonneg_right h1 (le_of_lt (mul_pos hb hNR))
  have hL : c / b - V 0 / (b * (N : ℝ)) = ((N : ℝ) * c - V 0) / (b * (N : ℝ)) := by
    field_simp [ne_of_gt hb, ne_of_gt hNR]
  have hR : (b * (∑ n ∈ Finset.range N, indK n)) / (b * (N : ℝ)) =
      (∑ n ∈ Finset.range N, indK n) / (N : ℝ) := by
    field_simp [ne_of_gt hb, ne_of_gt hNR]
  linarith

end BioProblems.WeaklyReversibleStochasticRecurrence
