import BioProblems.Statements.UnlimitedMultistabilityPhosphorylation

/-!
# Proofs for A Proof of Unlimited Multistability for Phosphorylation Cycles

Complete machine-checked Lean 4 proofs for Elisenda Feliu, Alan D. Rendall,
and Carsten Wiuf (2020), Nonlinearity 33(11):5629-5658, arXiv:1904.02983.
-/

namespace BioProblems.UnlimitedMultistabilityPhosphorylation

/-! ### Reusable Summation and Combinatorial Helpers -/

private lemma sum_split_lt {n : ℕ} (f : (i : Fin (n + 1)) → i.val < n → ℝ) :
    (∑ i : Fin (n + 1), if h : i.val < n then f i h else 0) =
      ∑ j : Fin n, f j.castSucc j.isLt := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last n).val < n) := by simp
  rw [dif_neg hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.castSucc.val < n := j.isLt
  exact dif_pos hj

private lemma sum_split_pos {n : ℕ} (g : (i : Fin (n + 1)) → 0 < i.val → ℝ) :
    (∑ i : Fin (n + 1), if h : 0 < i.val then g i h else 0) =
      ∑ j : Fin n, g j.succ (Nat.succ_pos j.val) := by
  rw [Fin.sum_univ_succ]
  have hzero : ¬(0 < (0 : Fin (n + 1)).val) := by simp
  rw [dif_neg hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 0 < j.succ.val := Nat.succ_pos j.val
  exact dif_pos hj

private lemma sum_endpointDiff_mul (n : ℕ) (hn : 2 ≤ n) (y : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), endpointDiff n j * y j = y 0 - y (Fin.last n) := by
  rw [Fin.sum_univ_succ]
  have h0 : endpointDiff n 0 = 1 := by unfold endpointDiff; simp
  have hlast : endpointDiff n (Fin.last n) = -1 := by
    unfold endpointDiff
    have hne : n ≠ 0 := by omega
    simp [hne]
  have hrest : ∑ k : Fin n, endpointDiff n k.succ * y k.succ = -y (Fin.last n) := by
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · have heq : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by ext; simp; omega
      rw [heq, hlast]
      ring
    · intro k _ hk
      have hkne : k.val ≠ n - 1 := fun h => hk (Fin.ext h)
      have h1 : k.succ.val ≠ 0 := by simp
      have h2 : k.succ.val ≠ n := by simp; omega
      unfold endpointDiff
      rw [if_neg h1, if_neg h2, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h0, one_mul, hrest]
  ring

private lemma alt_sum_choose (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) = 0 := by
  have hpow := add_pow (-1 : ℝ) (1 : ℝ) m
  have hzero : ((-1 : ℝ) + 1) ^ m = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  rw [hzero] at hpow
  symm
  convert hpow using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma alt_sum_mul_choose (m : ℕ) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (j : ℝ) * (Nat.choose m j : ℝ) = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hstep :
      ∑ j ∈ Finset.range (m' + 1),
          (-1 : ℝ) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) * (Nat.choose (m' + 1) (j + 1) : ℝ) =
      -((m' + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (m' + 1), (-1 : ℝ) ^ j * (Nat.choose m' j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : (j + 1) * Nat.choose (m' + 1) (j + 1) = (m' + 1) * Nat.choose m' j := by
      have h := Nat.add_one_mul_choose_eq m' j
      linarith
    have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m' + 1) (j + 1) : ℝ) =
        ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) := by exact_mod_cast hch
    rw [pow_succ]
    calc (-1 : ℝ) ^ j * (-1) * ((j + 1 : ℕ) : ℝ) * (Nat.choose (m' + 1) (j + 1) : ℝ)
        = -((-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * (Nat.choose (m' + 1) (j + 1) : ℝ))) := by ring
      _ = -((-1 : ℝ) ^ j * (((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ))) := by rw [hchR]
      _ = -((m' + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ j * (Nat.choose m' j : ℝ)) := by ring
  rw [hstep, alt_sum_choose m' (by omega), mul_zero]

private lemma descFactorial_mul_choose_shift (n k j : ℕ) :
    Nat.descFactorial (k + j) k * Nat.choose n (k + j) =
      Nat.descFactorial n k * Nat.choose (n - k) j := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hcm : Nat.choose n (k + j) * Nat.choose (k + j) k =
      Nat.choose n k * Nat.choose (n - k) j := by
    have h := Nat.choose_mul (n := n) (k := k + j) (s := k) (Nat.le_add_right k j)
    simpa [Nat.add_sub_cancel_left] using h
  calc Nat.factorial k * Nat.choose (k + j) k * Nat.choose n (k + j)
      = Nat.factorial k * (Nat.choose n (k + j) * Nat.choose (k + j) k) := by ring
    _ = Nat.factorial k * (Nat.choose n k * Nat.choose (n - k) j) := by rw [hcm]
    _ = Nat.factorial k * Nat.choose n k * Nat.choose (n - k) j := by ring

private lemma descFactorial_dot_gammaN_formula (n k : ℕ) (hk : k ≤ n) :
    (∑ l : Fin (n + 1), (Nat.descFactorial l.val k : ℝ) * gammaN n l.val) =
      (-1 : ℝ) ^ (k + 1) * (Nat.descFactorial n k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) *
        ∑ j ∈ Finset.range (n - k + 1),
          (-1 : ℝ) ^ j * polyP n (k + j) * (Nat.choose (n - k) j : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (Nat.descFactorial l k : ℝ) * gammaN n l)]
  have hsplit :
      ∑ l ∈ Finset.range (n + 1), (Nat.descFactorial l k : ℝ) * gammaN n l =
      ∑ j ∈ Finset.range (n - k + 1),
        (Nat.descFactorial (k + j) k : ℝ) * gammaN n (k + j) := by
    have heq : n + 1 = k + (n - k + 1) := by omega
    rw [heq, Finset.sum_range_add]
    have hlow : ∑ l ∈ Finset.range k, (Nat.descFactorial l k : ℝ) * gammaN n l = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hl]
      simp
    rw [hlow, zero_add]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold gammaN
  have hchR : (Nat.descFactorial (k + j) k : ℝ) * (Nat.choose n (k + j) : ℝ) =
      (Nat.descFactorial n k : ℝ) * (Nat.choose (n - k) j : ℝ) := by
    exact_mod_cast descFactorial_mul_choose_shift n k j
  have hpow : (-1 : ℝ) ^ (k + j + 1) = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ j := by
    rw [show k + j + 1 = (k + 1) + j by omega, pow_add]
  rw [hpow]
  calc (Nat.descFactorial (k + j) k : ℝ) *
        ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ j * polyP n (k + j) / ((n : ℝ) * ((n : ℝ) + 1)) *
          (Nat.choose n (k + j) : ℝ))
      = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ j * polyP n (k + j) / ((n : ℝ) * ((n : ℝ) + 1)) *
          ((Nat.descFactorial (k + j) k : ℝ) * (Nat.choose n (k + j) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ j * polyP n (k + j) / ((n : ℝ) * ((n : ℝ) + 1)) *
          ((Nat.descFactorial n k : ℝ) * (Nat.choose (n - k) j : ℝ)) := by rw [hchR]
    _ = (-1 : ℝ) ^ (k + 1) * (Nat.descFactorial n k : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) *
          ((-1 : ℝ) ^ j * polyP n (k + j) * (Nat.choose (n - k) j : ℝ)) := by ring

private lemma lemma_useful_proved (n : ℕ) (hn : 2 ≤ n) :
    (Even n →
      (∀ k : ℕ, k < n →
        ∑ l : Fin (n + 1), (Nat.descFactorial l.val k : ℝ) * gammaN n l.val = 0) ∧
      ∑ l : Fin (n + 1), (Nat.descFactorial l.val n : ℝ) * gammaN n l.val =
        -((Nat.factorial n : ℝ) / ((n : ℝ) + 1))) ∧
    (Odd n →
      (∀ k : ℕ, k < n - 1 →
        ∑ l : Fin (n + 1), (Nat.descFactorial l.val k : ℝ) * gammaN n l.val = 0) ∧
      ∑ l : Fin (n + 1), (Nat.descFactorial l.val (n - 1) : ℝ) * gammaN n l.val =
        -(2 * (Nat.factorial (n - 1) : ℝ) / ((n : ℝ) + 1))) := by
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  have hn1_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · intro hev
    constructor
    · intro k hk
      rw [descFactorial_dot_gammaN_formula n k (by omega)]
      have hsum :
          ∑ j ∈ Finset.range (n - k + 1),
            (-1 : ℝ) ^ j * polyP n (k + j) * (Nat.choose (n - k) j : ℝ) = 0 := by
        calc ∑ j ∈ Finset.range (n - k + 1),
              (-1 : ℝ) ^ j * polyP n (k + j) * (Nat.choose (n - k) j : ℝ)
            = (n : ℝ) * ∑ j ∈ Finset.range (n - k + 1),
                (-1 : ℝ) ^ j * (Nat.choose (n - k) j : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [polyP, if_pos hev]
              ring
          _ = 0 := by rw [alt_sum_choose (n - k) (by omega), mul_zero]
      rw [hsum, mul_zero]
    · rw [descFactorial_dot_gammaN_formula n n le_rfl]
      simp only [Nat.sub_self, zero_add, Finset.sum_range_one, pow_zero, one_mul,
        Nat.choose_zero_right, Nat.cast_one, mul_one, polyP, if_pos hev,
        Nat.descFactorial_self]
      have hneg : (-1 : ℝ) ^ (n + 1) = -1 := by
        rw [pow_succ, hev.neg_one_pow]; ring
      rw [hneg]
      field_simp [hn_pos, hn1_pos]
  · intro hodd
    have hnotEv : ¬Even n := Nat.not_even_iff_odd.mpr hodd
    constructor
    · intro k hk
      rw [descFactorial_dot_gammaN_formula n k (by omega)]
      have hsum :
          ∑ j ∈ Finset.range (n - k + 1),
            (-1 : ℝ) ^ j * polyP n (k + j) * (Nat.choose (n - k) j : ℝ) = 0 := by
        have hlin :
            ∑ j ∈ Finset.range (n - k + 1),
              (-1 : ℝ) ^ j * polyP n (k + j) * (Nat.choose (n - k) j : ℝ) =
            ((n : ℝ) - 2 * (k : ℝ)) *
              (∑ j ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ j * (Nat.choose (n - k) j : ℝ)) -
            2 * (∑ j ∈ Finset.range (n - k + 1),
              (-1 : ℝ) ^ j * (j : ℝ) * (Nat.choose (n - k) j : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [polyP, if_neg hnotEv, Nat.cast_add]
          ring
        rw [hlin, alt_sum_choose (n - k) (by omega), alt_sum_mul_choose (n - k) (by omega)]
        ring
      rw [hsum, mul_zero]
    · rw [descFactorial_dot_gammaN_formula n (n - 1) (by omega)]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, one_mul,
        polyP, if_neg hnotEv]
      have hpow : (-1 : ℝ) ^ (n - 1 + 1) = -1 := by
        rw [show n - 1 + 1 = n by omega, hodd.neg_one_pow]
      have hdf : Nat.descFactorial n (n - 1) = Nat.factorial n := by
        have h := Nat.descFactorial_eq_div (n := n) (k := n - 1) (by omega)
        rw [hsub, Nat.factorial_one, Nat.div_one] at h
        exact h
      have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
        have h := Nat.mul_factorial_pred (show n ≠ 0 by omega)
        exact_mod_cast h.symm
      have hcast1 : ((n - 1 + 0 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [add_zero, Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
        rw [show n - 1 + 1 = n by omega]
      rw [hpow, hdf, hfac, hcast1, hcast2]
      field_simp [hn_pos, hn1_pos]
      ring

private lemma gammaN_zero (n : ℕ) (hn : 2 ≤ n) :
    gammaN n 0 = -(1 / ((n : ℝ) + 1)) := by
  unfold gammaN polyP
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  split_ifs <;> simp <;> field_simp [hn0, hn1]

private lemma gammaN_self (n : ℕ) (hn : 2 ≤ n) :
    gammaN n n = -(1 / ((n : ℝ) + 1)) := by
  unfold gammaN polyP
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  split_ifs with hev
  · have hneg : (-1 : ℝ) ^ (n + 1) = -1 := by rw [pow_succ, hev.neg_one_pow]; ring
    rw [hneg, Nat.choose_self, Nat.cast_one, mul_one]
    field_simp [hn0, hn1]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    have hneg : (-1 : ℝ) ^ (n + 1) = 1 := by rw [pow_succ, hodd.neg_one_pow]; ring
    rw [hneg, Nat.choose_self, Nat.cast_one, mul_one]
    field_simp [hn0, hn1]
    ring

private lemma sum_gammaN_all_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ l : Fin (n + 1), gammaN n l.val = 0 := by
  have h := lemma_useful_proved n hn
  rcases Nat.even_or_odd n with hev | hodd
  · simpa [Nat.descFactorial_zero] using (h.1 hev).1 0 (by omega)
  · simpa [Nat.descFactorial_zero] using (h.2 hodd).1 0 (by omega)

private lemma sum_mul_gammaN_all_zero (n : ℕ) (hn : 2 ≤ n) :
    ∑ l : Fin (n + 1), (l.val : ℝ) * gammaN n l.val = 0 := by
  have h := lemma_useful_proved n hn
  rcases Nat.even_or_odd n with hev | hodd
  · simpa [Nat.descFactorial_one] using (h.1 hev).1 1 (by omega)
  · have hn3 : 3 ≤ n := by
      rcases hodd with ⟨m, rfl⟩
      omega
    simpa [Nat.descFactorial_one] using (h.2 hodd).1 1 (by omega)

private lemma sum_gammaN_interior (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i = 2 / ((n : ℝ) + 1) := by
  have hall := sum_gammaN_all_zero n hn
  rw [Fin.sum_univ_eq_sum_range (fun l => gammaN n l)] at hall
  have hsplit :
      ∑ l ∈ Finset.range (n + 1), gammaN n l =
      gammaN n 0 + (∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i) + gammaN n n := by
    rw [Finset.sum_range_succ]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hIcc : ∑ x ∈ Finset.range (n - 1), gammaN n (x + 1) =
        ∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i := by
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    have hrn : ∑ x ∈ Finset.range n, gammaN n x =
        gammaN n 0 + ∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i := by
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by rw [← hn_eq]
      rw [hrange, Finset.sum_range_succ', hIcc]
      ring
    rw [hrn]
  rw [hsplit, gammaN_zero n hn, gammaN_self n hn] at hall
  have h2 : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  linarith

private lemma alphaParam_eq_gamma (n : ℕ) (hn : 2 ≤ n) (a1 : ℝ) (i : Fin n) :
    alphaParam n a1 i = a1 - gammaN n i.val - 1 / ((n : ℝ) + 1) := by
  unfold alphaParam
  split_ifs with h0
  · rw [h0, gammaN_zero n hn]
    ring
  · unfold betaParam
    have heq : i.val - 1 + 1 = i.val := by omega
    rw [heq]

private lemma sum_betaParam_eq (n : ℕ) (hn : 2 ≤ n) (a1 : ℝ) :
    1 + ∑ i : Fin n, betaParam n a1 i = a1 * (n : ℝ) := by
  have hsum : ∑ i : Fin n, betaParam n a1 i =
      (n : ℝ) * a1 - (∑ i : Fin n, gammaN n (i.val + 1)) - (n : ℝ) / ((n : ℝ) + 1) := by
    unfold betaParam
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hgam : ∑ i : Fin n, gammaN n (i.val + 1) = 1 / ((n : ℝ) + 1) := by
    have hall := sum_gammaN_all_zero n hn
    rw [Fin.sum_univ_succ] at hall
    simp only [Fin.val_zero, Fin.val_succ] at hall
    rw [gammaN_zero n hn] at hall
    linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum, hgam]
  field_simp [hn1]
  ring

private lemma sum_alphaParam_eq (n : ℕ) (hn : 2 ≤ n) (a1 : ℝ) :
    1 + ∑ i : Fin n, alphaParam n a1 i = a1 * (n : ℝ) := by
  have hsum : ∑ i : Fin n, alphaParam n a1 i =
      (n : ℝ) * a1 - (∑ i : Fin n, gammaN n i.val) - (n : ℝ) / ((n : ℝ) + 1) := by
    have hrew : ∑ i : Fin n, alphaParam n a1 i =
        ∑ i : Fin n, (a1 - gammaN n i.val - 1 / ((n : ℝ) + 1)) :=
      Finset.sum_congr rfl fun i _ => alphaParam_eq_gamma n hn a1 i
    rw [hrew]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hgam : ∑ i : Fin n, gammaN n i.val = 1 / ((n : ℝ) + 1) := by
    have hall := sum_gammaN_all_zero n hn
    rw [Fin.sum_univ_castSucc] at hall
    simp only [Fin.val_castSucc, Fin.val_last] at hall
    rw [gammaN_self n hn] at hall
    linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum, hgam]
  field_simp [hn1]
  ring

/-! ### Proof of Statement 1 -/

theorem solution_conservation_qssa_and_transverse_spectrum :
    StatementConservationQSSAAndTransverseSpectrum := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r x y1 y2 xE xF
    refine ⟨?_, ?_, ?_⟩
    · unfold fullDxE fullDy1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      ring
    · unfold fullDxF fullDy2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      ring
    · unfold fullDx fullDy1 fullDy2
      rw [Finset.sum_add_distrib, sum_split_lt, sum_split_pos]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      ring
  · intro n r Etot Ftot x hr hx
    have hK1_pos : ∀ j : Fin n, 0 < K1 r j := fun j =>
      div_pos (hr j).2.1 (hr j).1
    have hK2_pos : ∀ j : Fin n, 0 < K2 r j := fun j =>
      div_pos (hr j).2.2.2 (hr j).2.2.1
    have hdenE_pos : 0 < qssaDenE r x := by
      unfold qssaDenE
      have hnonneg : 0 ≤ ∑ l : Fin n, (K1 r l)⁻¹ * x l.castSucc :=
        Finset.sum_nonneg fun l _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (hK1_pos l))) (hx _)
      linarith
    have hdenF_pos : 0 < qssaDenF r x := by
      unfold qssaDenF
      have hnonneg : 0 ≤ ∑ l : Fin n, (K2 r l)⁻¹ * x l.succ :=
        Finset.sum_nonneg fun l _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (hK2_pos l))) (hx _)
      linarith
    have hdenE_ne : qssaDenE r x ≠ 0 := ne_of_gt hdenE_pos
    have hdenF_ne : qssaDenF r x ≠ 0 := ne_of_gt hdenF_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      unfold fullDy1 qssaY1 qssaXE K1
      have ha1 : r.a1 j ≠ 0 := ne_of_gt (hr j).1
      have hdk1 : r.d1 j + r.k1 j ≠ 0 := ne_of_gt (hr j).2.1
      field_simp [ha1, hdk1, hdenE_ne]
      ring
    · intro j
      unfold fullDy2 qssaY2 qssaXF K2
      have ha2 : r.a2 j ≠ 0 := ne_of_gt (hr j).2.2.1
      have hdk2 : r.d2 j + r.k2 j ≠ 0 := ne_of_gt (hr j).2.2.2
      field_simp [ha2, hdk2, hdenF_ne]
      ring
    · unfold qssaXE qssaY1
      have hsum : ∑ j : Fin n, (K1 r j)⁻¹ * Etot * x j.castSucc / qssaDenE r x =
          Etot * (∑ j : Fin n, (K1 r j)⁻¹ * x j.castSucc) / qssaDenE r x := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, ← add_div]
      have hnum : Etot + Etot * (∑ j : Fin n, (K1 r j)⁻¹ * x j.castSucc) =
          Etot * qssaDenE r x := by
        unfold qssaDenE
        ring
      rw [hnum, mul_div_cancel_right₀ _ hdenE_ne]
    · unfold qssaXF qssaY2
      have hsum : ∑ j : Fin n, (K2 r j)⁻¹ * Ftot * x j.succ / qssaDenF r x =
          Ftot * (∑ j : Fin n, (K2 r j)⁻¹ * x j.succ) / qssaDenF r x := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, ← add_div]
      have hnum : Ftot + Ftot * (∑ j : Fin n, (K2 r j)⁻¹ * x j.succ) =
          Ftot * qssaDenF r x := by
        unfold qssaDenF
        ring
      rw [hnum, mul_div_cancel_right₀ _ hdenF_ne]
    · intro i
      unfold fullDx mmGeneralRhs qssaY1 qssaY2 qssaXE qssaXF
      congr 1
      · split_ifs with h1
        · set j : Fin n := ⟨i.val, h1⟩
          have hj_cast : j.castSucc = i := by ext; rfl
          have ha1 : r.a1 j ≠ 0 := ne_of_gt (hr j).1
          have hdk1 : r.d1 j + r.k1 j ≠ 0 := ne_of_gt (hr j).2.1
          rw [hj_cast]
          unfold K1
          field_simp [ha1, hdk1, hdenE_ne, hdenF_ne]
          ring
        · rfl
      · split_ifs with h2
        · set j : Fin n := ⟨i.val - 1, by omega⟩
          have hj_succ : j.succ = i := by ext; dsimp [j]; omega
          have ha2 : r.a2 j ≠ 0 := ne_of_gt (hr j).2.2.1
          have hdk2 : r.d2 j + r.k2 j ≠ 0 := ne_of_gt (hr j).2.2.2
          rw [hj_succ]
          unfold K2
          field_simp [ha2, hdk2, hdenE_ne, hdenF_ne]
          ring
        · rfl
    · unfold mmGeneralRhs
      rw [Finset.sum_add_distrib, sum_split_lt, sum_split_pos, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      ring
  · intro n a b hab lam w ⟨i0, hi0⟩ heig
    set sb : Fin n → ℝ := fun i => Real.sqrt (b i)
    have hsb_pos : ∀ i : Fin n, 0 < sb i := fun i => Real.sqrt_pos.mpr (hab i).2
    have hsb_ne : ∀ i : Fin n, ((sb i : ℝ) : ℂ) ≠ 0 := fun i =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hsb_pos i))
    have hsb_sq : ∀ i : Fin n, (sb i) ^ 2 = b i := fun i => Real.sq_sqrt (le_of_lt (hab i).2)
    set z : Fin n → ℂ := fun i => w i / ((sb i : ℝ) : ℂ)
    have hz_eq : ∀ i : Fin n, w i = ((sb i : ℝ) : ℂ) * z i := fun i => by
      dsimp only [z]
      exact (mul_div_cancel₀ _ (hsb_ne i)).symm
    have hstar_mul : ∀ c : ℂ, star c * c = ((Complex.normSq c : ℝ) : ℂ) := fun c => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hrow : ∀ i : Fin n,
        ((a i : ℝ) : ℂ) * z i + ((sb i : ℝ) : ℂ) * (∑ j : Fin n, ((sb j : ℝ) : ℂ) * z j) =
          lam * z i := by
      intro i
      have hi := congrFun heig i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        transverseMatrix] at hi
      have hmul :
          ∑ j : Fin n, ((((if i = j then a i else 0) + b i : ℝ) : ℂ)) * w j =
            ((a i : ℝ) : ℂ) * w i + ((b i : ℝ) : ℂ) * (∑ j : Fin n, w j) := by
        simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [if_neg hji.symm]
          simp
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      rw [hmul] at hi
      have hb_eq : ((b i : ℝ) : ℂ) = ((sb i : ℝ) : ℂ) * ((sb i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hsb_sq i]
      have hsum_w : (∑ j : Fin n, w j) = ∑ j : Fin n, ((sb j : ℝ) : ℂ) * z j :=
        Finset.sum_congr rfl fun j _ => hz_eq j
      rw [hz_eq i, hb_eq, hsum_w] at hi
      have hfact :
          ((sb i : ℝ) : ℂ) * (((a i : ℝ) : ℂ) * z i +
            ((sb i : ℝ) : ℂ) * (∑ j : Fin n, ((sb j : ℝ) : ℂ) * z j)) =
          ((sb i : ℝ) : ℂ) * (lam * z i) := by
        linear_combination hi
      exact mul_left_cancel₀ (hsb_ne i) hfact
    set S : ℂ := ∑ j : Fin n, ((sb j : ℝ) : ℂ) * z j
    have hquad :
        (((∑ i : Fin n, a i * Complex.normSq (z i) + Complex.normSq S : ℝ) : ℂ)) =
          lam * (((∑ i : Fin n, Complex.normSq (z i) : ℝ) : ℂ)) := by
      have h1 :
          ∑ i : Fin n, star (z i) * (((a i : ℝ) : ℂ) * z i + ((sb i : ℝ) : ℂ) * S) =
          ∑ i : Fin n, star (z i) * (lam * z i) :=
        Finset.sum_congr rfl fun i _ => by rw [hrow i]
      have hlhs :
          ∑ i : Fin n, star (z i) * (((a i : ℝ) : ℂ) * z i + ((sb i : ℝ) : ℂ) * S) =
          (((∑ i : Fin n, a i * Complex.normSq (z i) + Complex.normSq S : ℝ) : ℂ)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        have ht1 :
            ∑ i : Fin n, star (z i) * (((a i : ℝ) : ℂ) * z i) =
              (((∑ i : Fin n, a i * Complex.normSq (z i) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.ofReal_mul, ← hstar_mul (z i)]
          ring
        have ht2 :
            ∑ i : Fin n, star (z i) * (((sb i : ℝ) : ℂ) * S) =
              ((Complex.normSq S : ℝ) : ℂ) := by
          rw [← hstar_mul S]
          have hstarS : star S = ∑ i : Fin n, star (z i) * ((sb i : ℝ) : ℂ) := by
            dsimp only [S]
            rw [Complex.star_def, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]
            ring
          rw [hstarS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [ht1, ht2, Complex.ofReal_add]
      have hrhs :
          ∑ i : Fin n, star (z i) * (lam * z i) =
            lam * (((∑ i : Fin n, Complex.normSq (z i) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hstar_mul (z i)]
        ring
      rw [hlhs, hrhs] at h1
      exact h1
    set N : ℝ := ∑ i : Fin n, Complex.normSq (z i)
    set Q : ℝ := ∑ i : Fin n, a i * Complex.normSq (z i) + Complex.normSq S
    have hzi0_ne : z i0 ≠ 0 := by
      dsimp only [z]
      exact div_ne_zero hi0 (hsb_ne i0)
    have hni0_pos : 0 < Complex.normSq (z i0) := Complex.normSq_pos.mpr hzi0_ne
    have hN_pos : 0 < N := by
      have hle : Complex.normSq (z i0) ≤ N :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (z i)) (Finset.mem_univ i0)
      linarith
    have hQ_pos : 0 < Q := by
      have ha_le : a i0 * Complex.normSq (z i0) ≤ ∑ i : Fin n, a i * Complex.normSq (z i) :=
        Finset.single_le_sum
          (fun i _ => mul_nonneg (le_of_lt (hab i).1) (Complex.normSq_nonneg (z i)))
          (Finset.mem_univ i0)
      have ha_pos : 0 < a i0 * Complex.normSq (z i0) := mul_pos (hab i0).1 hni0_pos
      have hS_nn : 0 ≤ Complex.normSq S := Complex.normSq_nonneg S
      dsimp only [Q]
      linarith
    have him := congrArg Complex.im hquad
    have hre := congrArg Complex.re hquad
    simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.mul_re,
      mul_zero, zero_add, sub_zero] at him hre
    constructor
    · exact (mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hN_pos)
    · nlinarith
  · intro b1 b2 b3 a2 a3
    have hdet : (auxMatB3 b1 b2 b3 a2 a3).det = b1 * a2 * a3 := by
      unfold auxMatB3
      simp [Matrix.det_fin_three]
      ring
    refine ⟨hdet, fun hb1 ha2 ha3 hEq => ?_⟩
    rw [hdet] at hEq
    have hfac : b1 * a2 * (a3 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hb1 h1
      · exact ha2 h2
    · exact ha3 (sub_eq_zero.mp h3)

/-! ### Proof of Statement 2 -/

private lemma neg_one_pow_eq_of_even_add (a b : ℕ) (h : Even (a + b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hprod : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, h.neg_one_pow]
  have hsq : ((-1 : ℝ) ^ b) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ a
      = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ b) ^ 2 := by rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * (-1 : ℝ) ^ b := by ring
    _ = (-1 : ℝ) ^ b := by rw [hprod, one_mul]

private lemma steadyStatePoly_nice_eval (n : ℕ) (a1 u : ℝ)
    (hdiff : ∀ i : Fin n,
      ((n : ℝ) + 1) * (alphaParam n a1 i - betaParam n a1 i) = niceAlphaRhs n (i.val + 1)) :
    steadyStatePoly (alphaParam n a1) (betaParam n a1) u =
      if Even n then (u - 1) ^ (n + 1) else (u - 1) ^ n * (u + 1) := by
  unfold steadyStatePoly
  have hsum_rew :
      ∑ i : Fin n, ((n : ℝ) + 1) * (alphaParam n a1 i - betaParam n a1 i) * u ^ (i.val + 1) =
      ∑ i : Fin n, niceAlphaRhs n (i.val + 1) * u ^ (i.val + 1) :=
    Finset.sum_congr rfl fun i _ => by rw [hdiff i]
  rw [hsum_rew]
  split_ifs with hev
  · have hbin := add_pow u (-1 : ℝ) (n + 1)
    rw [show u + (-1 : ℝ) = u - 1 by ring] at hbin
    rw [hbin, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self,
      Nat.choose_zero_right, one_mul, Nat.sub_zero]
    have hneg1 : (-1 : ℝ) ^ (n + 1) = -1 := by rw [pow_succ, hev.neg_one_pow]; ring
    rw [hneg1]
    have hmid :
        ∑ i : Fin n, niceAlphaRhs n (i.val + 1) * u ^ (i.val + 1) =
        ∑ k ∈ Finset.range n,
          u ^ (k + 1) * (-1 : ℝ) ^ (n + 1 - (k + 1)) * (Nat.choose (n + 1) (k + 1) : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => niceAlphaRhs n (k + 1) * u ^ (k + 1))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      unfold niceAlphaRhs
      rw [if_pos hev]
      have hsign : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ (n + 1 - (k + 1)) := by
        apply neg_one_pow_eq_of_even_add
        have heq : (k + 1 + 1) + (n + 1 - (k + 1)) = n + 2 := by omega
        rw [heq]
        exact hev.add (by decide)
      rw [hsign]
      ring
    rw [hmid]
    ring
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    have hbin := add_pow u (-1 : ℝ) n
    rw [show u + (-1 : ℝ) = u - 1 by ring] at hbin
    have hprod : (u - 1) ^ n * (u + 1) = u * (u - 1) ^ n + (u - 1) ^ n := by ring
    rw [hprod, hbin]
    have h1 :
        u * (∑ k ∈ Finset.range (n + 1), u ^ k * (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ)) =
        u ^ (n + 1) +
          ∑ i ∈ Finset.range n,
            u ^ (i + 1) * (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) := by
      rw [Finset.sum_range_succ, mul_add]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      rw [Finset.mul_sum]
      have hterm :
          ∑ i ∈ Finset.range n, u * (u ^ i * (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ)) =
          ∑ i ∈ Finset.range n, u ^ (i + 1) * (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        ring
      rw [hterm, pow_succ]
      ring
    have h2 :
        (∑ k ∈ Finset.range (n + 1), u ^ k * (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ)) =
        -1 + ∑ i ∈ Finset.range n,
          u ^ (i + 1) * (-1 : ℝ) ^ (n - (i + 1)) * (Nat.choose n (i + 1) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
      rw [hodd.neg_one_pow]
      ring
    rw [h1, h2]
    have hmid :
        ∑ i : Fin n, niceAlphaRhs n (i.val + 1) * u ^ (i.val + 1) =
        (∑ i ∈ Finset.range n, u ^ (i + 1) * (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ)) +
        (∑ i ∈ Finset.range n, u ^ (i + 1) * (-1 : ℝ) ^ (n - (i + 1)) * (Nat.choose n (i + 1) : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => niceAlphaRhs n (i + 1) * u ^ (i + 1)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      unfold niceAlphaRhs
      rw [if_neg hev, Nat.add_sub_cancel]
      have hs1 : (-1 : ℝ) ^ (n - (i + 1)) = (-1 : ℝ) ^ (i + 1 + 1) := by
        apply neg_one_pow_eq_of_even_add
        have heq : (n - (i + 1)) + (i + 1 + 1) = n + 1 := by omega
        rw [heq]
        exact hodd.add_odd odd_one
      have hs2 : (-1 : ℝ) ^ (n - i) = -((-1 : ℝ) ^ (i + 1 + 1)) := by
        have heq : n - i = (n - (i + 1)) + 1 := by omega
        rw [heq, pow_succ, hs1]
        ring
      rw [hs1, hs2]
      ring
    rw [hmid]
    ring

theorem solution_univariate_reduction_and_multiplicity_parameters :
    StatementUnivariateReductionAndMultiplicityParameters := by
  constructor
  · intro n alpha beta u hn hab hu
    set S : ℝ := ∑ j : Fin (n + 1), u ^ j.val
    have hS_pos : 0 < S := by
      have h0 : (0 : ℝ) < u ^ (0 : Fin (n + 1)).val := by simp
      have hle : u ^ (0 : Fin (n + 1)).val ≤ S :=
        Finset.single_le_sum (fun j _ => le_of_lt (pow_pos hu j.val))
          (Finset.mem_univ (0 : Fin (n + 1)))
      linarith
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hsum_prof : ∑ i : Fin (n + 1), geomProfile n u i = (n : ℝ) + 1 := by
      unfold geomProfile
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ ((n : ℝ) + 1) hS_ne
    have hprof_pos : ∀ i : Fin (n + 1), 0 < geomProfile n u i := fun i => by
      unfold geomProfile
      exact div_pos (mul_pos (by positivity) (pow_pos hu i.val)) hS_pos
    set x := geomProfile n u
    have hx_succ : ∀ j : Fin n, x j.succ = u * x j.castSucc := fun j => by
      dsimp only [x]
      unfold geomProfile
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    have hDA_pos : 0 < denomAlpha alpha x := by
      unfold denomAlpha
      have hnn : 0 ≤ ∑ l : Fin n, alpha l * x l.castSucc :=
        Finset.sum_nonneg fun l _ => mul_nonneg (le_of_lt (hab l).1) (le_of_lt (hprof_pos _))
      linarith
    have hDB_pos : 0 < denomBeta beta x := by
      unfold denomBeta
      have hnn : 0 ≤ ∑ l : Fin n, beta l * x l.succ :=
        Finset.sum_nonneg fun l _ => mul_nonneg (le_of_lt (hab l).2) (le_of_lt (hprof_pos _))
      linarith
    have hDA_ne : denomAlpha alpha x ≠ 0 := ne_of_gt hDA_pos
    have hDB_ne : denomBeta beta x ≠ 0 := ne_of_gt hDB_pos
    have hpoly_eq : S * (u * denomAlpha alpha x - denomBeta beta x) = steadyStatePoly alpha beta u := by
      unfold denomAlpha denomBeta steadyStatePoly
      have hA : S * (∑ l : Fin n, alpha l * x l.castSucc) =
          ∑ l : Fin n, ((n : ℝ) + 1) * alpha l * u ^ l.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [x]
        unfold geomProfile
        simp only [Fin.val_castSucc]
        have hS_def : (∑ j : Fin (n + 1), u ^ j.val) = S := rfl
        rw [hS_def]
        field_simp [hS_ne]
      have hB : S * (∑ l : Fin n, beta l * x l.succ) =
          ∑ l : Fin n, ((n : ℝ) + 1) * beta l * u ^ (l.val + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [x]
        unfold geomProfile
        simp only [Fin.val_succ]
        have hS_def : (∑ j : Fin (n + 1), u ^ j.val) = S := rfl
        rw [hS_def]
        field_simp [hS_ne]
      have hgeo : S * u - S = u ^ (n + 1) - 1 := by
        dsimp only [S]
        rw [Fin.sum_univ_eq_sum_range (fun j => u ^ j)]
        have h1 : (∑ j ∈ Finset.range (n + 1), u ^ j) * u =
            ∑ j ∈ Finset.range (n + 1), u ^ (j + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [pow_zero]
        ring
      have hAB :
          u * (∑ l : Fin n, ((n : ℝ) + 1) * alpha l * u ^ l.val) -
            (∑ l : Fin n, ((n : ℝ) + 1) * beta l * u ^ (l.val + 1)) =
          ∑ l : Fin n, ((n : ℝ) + 1) * (alpha l - beta l) * u ^ (l.val + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [pow_succ]
        ring
      calc S * (u * (1 + ∑ l : Fin n, alpha l * x l.castSucc) -
            (1 + ∑ l : Fin n, beta l * x l.succ))
          = (S * u - S) +
              (u * (S * ∑ l : Fin n, alpha l * x l.castSucc) -
                S * ∑ l : Fin n, beta l * x l.succ) := by ring
        _ = (u ^ (n + 1) - 1) +
              (∑ l : Fin n, ((n : ℝ) + 1) * (alpha l - beta l) * u ^ (l.val + 1)) := by
            rw [hgeo, hA, hB, hAB]
        _ = u ^ (n + 1) +
              (∑ l : Fin n, ((n : ℝ) + 1) * (alpha l - beta l) * u ^ (l.val + 1)) - 1 := by ring
    refine ⟨hsum_prof, hprof_pos, ?_⟩
    constructor
    · intro hss
      have h0 := hss 0
      unfold mmRhs at h0
      have hlt : (0 : Fin (n + 1)).val < n := by simp; omega
      have hnpos : ¬(0 < (0 : Fin (n + 1)).val) := by simp
      rw [dif_pos hlt, dif_neg hnpos, add_zero] at h0
      have hx1 : x (⟨(0 : Fin (n + 1)).val, hlt⟩ : Fin n).succ = u * x 0 := by
        have hcast : (⟨(0 : Fin (n + 1)).val, hlt⟩ : Fin n).castSucc = 0 := by ext; simp
        rw [hx_succ ⟨(0 : Fin (n + 1)).val, hlt⟩, hcast]
      rw [hx1] at h0
      have hnum : x 0 * (u * denomAlpha alpha x - denomBeta beta x) = 0 := by
        have hmul := congrArg (fun v => v * (denomAlpha alpha x * denomBeta beta x)) h0
        rw [zero_mul] at hmul
        have hrew :
            (-x 0 / denomAlpha alpha x + u * x 0 / denomBeta beta x) *
              (denomAlpha alpha x * denomBeta beta x) =
            x 0 * (u * denomAlpha alpha x - denomBeta beta x) := by
          field_simp [hDA_ne, hDB_ne]
          ring
        linarith
      have hzero : u * denomAlpha alpha x - denomBeta beta x = 0 :=
        (mul_eq_zero.mp hnum).resolve_left (ne_of_gt (hprof_pos 0))
      rw [← hpoly_eq, hzero, mul_zero]
    · intro hpoly i
      have hzero : u * denomAlpha alpha x - denomBeta beta x = 0 :=
        (mul_eq_zero.mp (hpoly_eq.trans hpoly)).resolve_left hS_ne
      unfold mmRhs
      have hpart1 :
          (if h1 : i.val < n then
            -x i / denomAlpha alpha x + x (⟨i.val, h1⟩ : Fin n).succ / denomBeta beta x
          else 0) = 0 := by
        split_ifs with h1
        · set j : Fin n := ⟨i.val, h1⟩
          have hjc : j.castSucc = i := by ext; rfl
          rw [hx_succ j, hjc]
          field_simp [hDA_ne, hDB_ne]
          linear_combination x i * hzero
        · rfl
      have hpart2 :
          (if h2 : 0 < i.val then
            x (⟨i.val - 1, by omega⟩ : Fin n).castSucc / denomAlpha alpha x - x i / denomBeta beta x
          else 0) = 0 := by
        split_ifs with h2
        · set j : Fin n := ⟨i.val - 1, by omega⟩
          have hjs : j.succ = i := by ext; dsimp [j]; omega
          rw [← hjs, hx_succ j]
          field_simp [hDA_ne, hDB_ne]
          linear_combination -x j.castSucc * hzero
        · rfl
      rw [hpart1, hpart2, add_zero]
  · intro n a1 hn
    have hg0 := gammaN_zero n hn
    have hgn := gammaN_self n hn
    have hbn : betaParam n a1 ⟨n - 1, by omega⟩ = a1 := by
      unfold betaParam
      rw [show n - 1 + 1 = n by omega, hgn]
      ring
    have hdiff : ∀ i : Fin n,
        ((n : ℝ) + 1) * (alphaParam n a1 i - betaParam n a1 i) = niceAlphaRhs n (i.val + 1) := by
      intro i
      rw [alphaParam_eq_gamma n hn a1 i]
      unfold betaParam
      have hsub :
          a1 - gammaN n i.val - 1 / ((n : ℝ) + 1) - (a1 - gammaN n (i.val + 1) - 1 / ((n : ℝ) + 1)) =
            gammaN n (i.val + 1) - gammaN n i.val := by ring
      rw [hsub]
      unfold gammaN polyP niceAlphaRhs
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      split_ifs with hev
      · have hpas : (Nat.choose (n + 1) (i.val + 1) : ℝ) =
            (Nat.choose n i.val : ℝ) + (Nat.choose n (i.val + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ n i.val
        rw [hpas, pow_succ (-1 : ℝ) (i.val + 1)]
        field_simp [hn0, hn1]
        ring
      · have h1 : ((n : ℝ) - 2 * ((i.val : ℝ) + 1)) * (Nat.choose n (i.val + 1) : ℝ) +
            ((n : ℝ) - 2 * (i.val : ℝ)) * (Nat.choose n i.val : ℝ) =
            (n : ℝ) * ((Nat.choose n (i.val + 1) : ℝ) - (Nat.choose n i.val : ℝ)) := by
          have hnat : (i.val + 1) * Nat.choose n (i.val + 1) = (n - i.val) * Nat.choose n i.val := by
            have h := Nat.choose_succ_right_eq n i.val
            linarith
          have hshift :
              (((i.val : ℝ) + 1)) * (Nat.choose n (i.val + 1) : ℝ) =
              ((n : ℝ) - (i.val : ℝ)) * (Nat.choose n i.val : ℝ) := by
            have hR : (((i.val + 1) * Nat.choose n (i.val + 1) : ℕ) : ℝ) =
                (((n - i.val) * Nat.choose n i.val : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
              Nat.cast_sub (le_of_lt i.isLt)] at hR
            exact hR
          linarith
        have hpow2 : (-1 : ℝ) ^ (i.val + 1 + 1) = -((-1 : ℝ) ^ (i.val + 1)) := by
          rw [pow_succ]; ring
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hpow2]
        field_simp [hn0, hn1]
        linarith [h1]
    have hpoly : ∀ u : ℝ,
        steadyStatePoly (alphaParam n a1) (betaParam n a1) u =
          if Even n then (u - 1) ^ (n + 1) else (u - 1) ^ n * (u + 1) :=
      fun u => steadyStatePoly_nice_eval n a1 u hdiff
    have huniq : ∀ u : ℝ, 0 < u →
        (steadyStatePoly (alphaParam n a1) (betaParam n a1) u = 0 ↔ u = 1) := by
      intro u hu
      rw [hpoly u]
      have hn_ne : n ≠ 0 := by omega
      split_ifs with hev
      · simp [sub_eq_zero]
      · have hu1 : u + 1 ≠ 0 := by linarith
        simp [mul_eq_zero, hu1, sub_eq_zero, hn_ne]
    have hsumA := sum_alphaParam_eq n hn a1
    have hsumB := sum_betaParam_eq n hn a1
    have hgam_int := sum_gammaN_interior n hn
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hlhs : ((n : ℝ) + 1) * (∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i) = 2 := by
      rw [hgam_int]
      exact mul_div_cancel₀ 2 hn1_ne
    have hne : ((n : ℝ) + 1) * (∑ i ∈ Finset.Icc 1 (n - 1), gammaN n i) ≠ 2 / ((n : ℝ) + 1) := by
      rw [hlhs]
      intro hEq
      have hmul := congrArg (fun v => v * ((n : ℝ) + 1)) hEq
      rw [div_mul_cancel₀ _ hn1_ne] at hmul
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact ⟨hg0, hgn, hbn, hdiff, hpoly, huniq, hsumA, hsumB, hgam_int, hlhs, hne⟩

/-! ### Proof of Statement 3 -/

private lemma sum_telescope_fin (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (x i.castSucc - x i.succ) = x 0 - x (Fin.last n) := by
  induction n with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have ih' := ih (fun k : Fin (m + 1) => x k.succ)
    have hcongr :
        ∑ i : Fin m, (x i.succ.castSucc - x i.succ.succ) =
          ∑ i : Fin m, (x i.castSucc.succ - x i.succ.succ) :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hcongr, ih']
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [hlast, hcast0]
    ring

private lemma scaledJacobian_mulVec_entry (n : ℕ) (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (scaledJacobian n).mulVec x i =
      (if h1 : i.val < n then x (⟨i.val, h1⟩ : Fin n).succ - x i else 0) +
      (if h2 : 0 < i.val then x (⟨i.val - 1, by omega⟩ : Fin n).castSucc - x i else 0) +
      (1 / (n : ℝ)) * endpointDiff n i * (x 0 - x (Fin.last n)) := by
  simp only [Matrix.mulVec, dotProduct, scaledJacobian, Matrix.of_apply]
  have hsplit :
      ∑ j : Fin (n + 1),
        ((if i = j then -(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)
          else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) +
          1 / (n : ℝ) * endpointDiff n i * endpointDiff n j) * x j =
      (∑ j : Fin (n + 1),
        (if i = j then -(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)
         else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * x j) +
      (1 / (n : ℝ)) * endpointDiff n i * (∑ j : Fin (n + 1), endpointDiff n j * x j) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, sum_endpointDiff_mul n hn x]
  congr 1
  have hterm : ∀ j : Fin (n + 1),
      (if i = j then -(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)
       else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * x j =
      (if j = i then (-(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)) * x j else 0) +
      (if i.val + 1 = j.val then x j else 0) +
      (if j.val + 1 = i.val then x j else 0) := fun j => by
    by_cases hij : i = j
    · subst hij
      have h1 : ¬(i.val + 1 = i.val) := by omega
      rw [if_pos rfl, if_pos rfl, if_neg h1]
      ring
    · have hji : j ≠ i := fun h => hij h.symm
      rw [if_neg hij, if_neg hji, zero_add]
      by_cases h1 : i.val + 1 = j.val
      · have h2 : ¬(j.val + 1 = i.val) := by omega
        simp [h1, h2]
      · by_cases h2 : j.val + 1 = i.val
        · simp [h1, h2]
        · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hd :
      ∑ j : Fin (n + 1),
        (if j = i then (-(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)) * x j else 0) =
      (-(if i.val < n then (1 : ℝ) else 0) - (if 0 < i.val then (1 : ℝ) else 0)) * x i := by
    simp
  have hr :
      ∑ j : Fin (n + 1), (if i.val + 1 = j.val then x j else 0) =
        if h1 : i.val < n then x (⟨i.val, h1⟩ : Fin n).succ else 0 := by
    split_ifs with h1
    · rw [Finset.sum_eq_single (⟨i.val, h1⟩ : Fin n).succ]
      · simp
      · intro j _ hj
        have hne : i.val + 1 ≠ j.val := fun h => hj (Fin.ext (by simp [h]))
        rw [if_neg hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val + 1 ≠ j.val := by omega
      rw [if_neg hne]
  have hl :
      ∑ j : Fin (n + 1), (if j.val + 1 = i.val then x j else 0) =
        if h2 : 0 < i.val then x (⟨i.val - 1, by omega⟩ : Fin n).castSucc else 0 := by
    split_ifs with h2
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n).castSucc]
      · have heq : (⟨i.val - 1, by omega⟩ : Fin n).castSucc.val + 1 = i.val := by simp; omega
        rw [if_pos heq]
      · intro j _ hj
        have hne : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by simp; omega))
        rw [if_neg hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.val + 1 ≠ i.val := by omega
      rw [if_neg hne]
  rw [hd, hr, hl]
  split_ifs <;> ring

private lemma scaledJacobian_quad_form (n : ℕ) (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) :
    -dotProduct x ((scaledJacobian n).mulVec x) =
      ∑ i : Fin n,
        ((x i.castSucc - x i.succ) - (x 0 - x (Fin.last n)) / (n : ℝ)) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hdot :
      dotProduct x ((scaledJacobian n).mulVec x) =
      -(∑ i : Fin n, (x i.castSucc - x i.succ) ^ 2) +
        (1 / (n : ℝ)) * (x 0 - x (Fin.last n)) ^ 2 := by
    unfold dotProduct
    simp_rw [scaledJacobian_mulVec_entry n hn x, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 :
        ∑ i : Fin (n + 1), x i * (if h1 : i.val < n then x (⟨i.val, h1⟩ : Fin n).succ - x i else 0) =
        ∑ j : Fin n, x j.castSucc * (x j.succ - x j.castSucc) := by
      have hrew :
          ∑ i : Fin (n + 1), x i * (if h1 : i.val < n then x (⟨i.val, h1⟩ : Fin n).succ - x i else 0) =
          ∑ i : Fin (n + 1), if h1 : i.val < n then x i * (x (⟨i.val, h1⟩ : Fin n).succ - x i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hrew, sum_split_lt]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc, Fin.eta]
    have h2 :
        ∑ i : Fin (n + 1), x i * (if h2 : 0 < i.val then x (⟨i.val - 1, by omega⟩ : Fin n).castSucc - x i else 0) =
        ∑ j : Fin n, x j.succ * (x j.castSucc - x j.succ) := by
      have hrew :
          ∑ i : Fin (n + 1), x i * (if h2 : 0 < i.val then x (⟨i.val - 1, by omega⟩ : Fin n).castSucc - x i else 0) =
          ∑ i : Fin (n + 1), if h2 : 0 < i.val then x i * (x (⟨i.val - 1, by omega⟩ : Fin n).castSucc - x i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hrew, sum_split_pos]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
    have h3 :
        ∑ i : Fin (n + 1), x i * (1 / (n : ℝ) * endpointDiff n i * (x 0 - x (Fin.last n))) =
        (1 / (n : ℝ)) * (x 0 - x (Fin.last n)) ^ 2 := by
      have hfact :
          ∑ i : Fin (n + 1), x i * (1 / (n : ℝ) * endpointDiff n i * (x 0 - x (Fin.last n))) =
          (1 / (n : ℝ)) * (x 0 - x (Fin.last n)) * (∑ i : Fin (n + 1), endpointDiff n i * x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfact, sum_endpointDiff_mul n hn x]
      ring
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    have hsq :
        ∑ j : Fin n,
          (x j.castSucc * (x j.succ - x j.castSucc) + x j.succ * (x j.castSucc - x j.succ)) =
        -(∑ j : Fin n, (x j.castSucc - x j.succ) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsq]
  have hvar :
      ∑ i : Fin n, ((x i.castSucc - x i.succ) - (x 0 - x (Fin.last n)) / (n : ℝ)) ^ 2 =
      (∑ i : Fin n, (x i.castSucc - x i.succ) ^ 2) -
        (1 / (n : ℝ)) * (x 0 - x (Fin.last n)) ^ 2 := by
    set d : ℝ := (x 0 - x (Fin.last n)) / (n : ℝ)
    have hexp :
        ∑ i : Fin n, ((x i.castSucc - x i.succ) - d) ^ 2 =
        (∑ i : Fin n, (x i.castSucc - x i.succ) ^ 2) -
          2 * d * (∑ i : Fin n, (x i.castSucc - x i.succ)) + (n : ℝ) * d ^ 2 := by
      calc ∑ i : Fin n, ((x i.castSucc - x i.succ) - d) ^ 2
          = ∑ i : Fin n, ((x i.castSucc - x i.succ) ^ 2 - 2 * d * (x i.castSucc - x i.succ) + d ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ i : Fin n, ((x i.castSucc - x i.succ) ^ 2 - 2 * d * (x i.castSucc - x i.succ))) +
              ∑ _i : Fin n, d ^ 2 := Finset.sum_add_distrib
        _ = (∑ i : Fin n, (x i.castSucc - x i.succ) ^ 2) -
              (∑ i : Fin n, 2 * d * (x i.castSucc - x i.succ)) + (n : ℝ) * d ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ i : Fin n, (x i.castSucc - x i.succ) ^ 2) -
              2 * d * (∑ i : Fin n, (x i.castSucc - x i.succ)) + (n : ℝ) * d ^ 2 := by
            rw [← Finset.mul_sum]
    rw [hexp, sum_telescope_fin]
    dsimp only [d]
    field_simp [hn_ne]
    ring
  rw [hdot, hvar]
  ring

private lemma scaledJacobian_mulVec_const (n : ℕ) (hn : 2 ≤ n) :
    (scaledJacobian n).mulVec (vecE n) = 0 := by
  ext i
  rw [scaledJacobian_mulVec_entry n hn (vecE n) i]
  unfold vecE
  simp

private lemma scaledJacobian_mulVec_vecV (n : ℕ) (hn : 2 ≤ n) :
    (scaledJacobian n).mulVec (vecV n) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  ext i
  rw [scaledJacobian_mulVec_entry n hn (vecV n) i]
  simp only [Pi.zero_apply]
  unfold vecV endpointDiff
  by_cases hi0 : i.val = 0
  · have hlt : i.val < n := by omega
    have hnpos : ¬(0 < i.val) := by omega
    rw [dif_pos hlt, dif_neg hnpos, if_pos hi0]
    simp only [Fin.val_succ, Fin.val_zero, Fin.val_last, hi0]
    field_simp [hn_ne]
    ring
  · by_cases hin : i.val = n
    · have hnlt : ¬(i.val < n) := by omega
      have hpos : 0 < i.val := by omega
      rw [dif_neg hnlt, dif_pos hpos, if_neg hi0, if_pos hin]
      simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last, hin,
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      field_simp [hn_ne]
      ring
    · have hlt : i.val < n := by omega
      have hpos : 0 < i.val := by omega
      rw [dif_pos hlt, dif_pos hpos, if_neg hi0, if_neg hin]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
        Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
      ring

private lemma sum_id_fin_succ (n : ℕ) :
    ∑ i : Fin (n + 1), (i.val : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ))]
  have hnat : 2 * ∑ k ∈ Finset.range (n + 1), k = (n + 1) * n := by
    have h := Finset.sum_range_id_mul_two (n + 1)
    simp only [Nat.add_sub_cancel] at h
    linarith
  have hR : ((2 * ∑ k ∈ Finset.range (n + 1), k : ℕ) : ℝ) = (((n + 1) * n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hR
  linarith

theorem solution_jacobian_quadratic_form_and_L564_erratum :
    StatementJacobianQuadraticFormAndL564Erratum := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hsymm : (scaledJacobian n).transpose = scaledJacobian n := by
      ext i j
      simp only [Matrix.transpose_apply, scaledJacobian, Matrix.of_apply]
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := fun h => hij h.symm
        rw [if_neg hij, if_neg hji]
        by_cases hadj : j.val + 1 = i.val ∨ i.val + 1 = j.val
        · have hadj' : i.val + 1 = j.val ∨ j.val + 1 = i.val := hadj.symm
          rw [if_pos hadj, if_pos hadj']
          ring
        · have hadj' : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun h => hadj h.symm
          rw [if_neg hadj, if_neg hadj']
          ring
    have horth : dotProduct (vecE n) (vecV n) = 0 := by
      unfold dotProduct vecE vecV
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_id_fin_succ]
      push_cast
      ring
    have hJe := scaledJacobian_mulVec_const n hn
    have hJv := scaledJacobian_mulVec_vecV n hn
    have hqf := scaledJacobian_quad_form n hn
    have hker : ∀ x : Fin (n + 1) → ℝ,
        (scaledJacobian n).mulVec x = 0 ↔
          ∃ c d : ℝ, ∀ i : Fin (n + 1), x i = c * vecE n i + d * vecV n i := by
      intro x
      constructor
      · intro hx0
        have hq0 := hqf x
        rw [hx0, dotProduct_zero, neg_zero] at hq0
        have hstep : ∀ i : Fin n,
            x i.castSucc - x i.succ = (x 0 - x (Fin.last n)) / (n : ℝ) := by
          intro i
          have hsq0 : ((x i.castSucc - x i.succ) - (x 0 - x (Fin.last n)) / (n : ℝ)) ^ 2 = 0 := by
            have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hq0.symm
            exact hall i (Finset.mem_univ i)
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        set step : ℝ := (x 0 - x (Fin.last n)) / (n : ℝ)
        have harith : ∀ k : ℕ, (hk : k < n + 1) → x ⟨k, hk⟩ = x 0 - (k : ℝ) * step := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hs := hstep ⟨m, by omega⟩
            have hm' := ihm (by omega)
            have h1 : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := rfl
            have h2 : (⟨m, by omega⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
            rw [h1, h2] at hs
            rw [Nat.cast_add, Nat.cast_one]
            linarith
        refine ⟨x 0 - (n : ℝ) * step / 2, step / 2, fun i => ?_⟩
        rw [harith i.val i.isLt]
        unfold vecE vecV
        ring
      · rintro ⟨c, d, hcd⟩
        have hx_eq : x = c • vecE n + d • vecV n := by
          ext i; simp [hcd i]
        rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hJe, hJv]
        simp
    have heig : ∀ (lam : ℝ) (x : Fin (n + 1) → ℝ),
        (∃ i : Fin (n + 1), x i ≠ 0) →
        (scaledJacobian n).mulVec x = lam • x →
        lam ≤ 0 ∧ (lam = 0 ↔ ∃ c d : ℝ, ∀ i : Fin (n + 1), x i = c * vecE n i + d * vecV n i) := by
      intro lam x ⟨i0, hi0⟩ hlam
      have hdot : dotProduct x ((scaledJacobian n).mulVec x) = lam * dotProduct x x := by
        rw [hlam, dotProduct_smul, smul_eq_mul]
      have hxx_pos : 0 < dotProduct x x := by
        unfold dotProduct
        have hi0_pos : 0 < x i0 * x i0 := mul_self_pos.mpr hi0
        have hle : x i0 * x i0 ≤ ∑ i : Fin (n + 1), x i * x i :=
          Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ i0)
        linarith
      have hnn : 0 ≤ -dotProduct x ((scaledJacobian n).mulVec x) := by
        rw [hqf x]
        exact Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [hdot] at hnn
      refine ⟨by nlinarith, ?_⟩
      constructor
      · intro h0
        rw [h0, zero_smul] at hlam
        exact (hker x).mp hlam
      · intro hspan
        have hx0 := (hker x).mpr hspan
        rw [hx0] at hlam
        have hi0' := congrFun hlam i0
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi0'
        exact (mul_eq_zero.mp hi0'.symm).resolve_right hi0
    exact ⟨hsymm, horth, hJe, hJv, hqf, hker, heig⟩
  · intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hdet3 : (minorJH3 n).det = -(((n : ℝ) - 3) / (n : ℝ)) := by
      unfold minorJH3
      simp [Matrix.det_fin_three]
      field_simp [hn_ne]
      ring
    have hcorr3 : correctedL564 n (-2) 1 = -(((n : ℝ) - 3) / (n : ℝ)) := by
      unfold correctedL564
      field_simp [hn_ne]
      ring
    have hdiff3 : (minorJH3 n).det - printedL564 n (-2) 1 = 2 - 1 / (n : ℝ) := by
      rw [hdet3]
      unfold printedL564
      field_simp [hn_ne]
      ring
    have hne3 : (minorJH3 n).det ≠ printedL564 n (-2) 1 := by
      intro hEq
      have h0 : 2 - 1 / (n : ℝ) = 0 := by linarith [hdiff3]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul := congrArg (fun v => v * (n : ℝ)) h0
      field_simp [hn_ne] at hmul
      linarith
    have hdet4 : (minorJH4 n).det = ((n : ℝ) - 4) / (n : ℝ) := by
      unfold minorJH4
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.submatrix, Matrix.det_fin_three, Fin.succAbove]
      field_simp [hn_ne]
      ring
    have hcorr4 : correctedL564 n 3 (-2) = ((n : ℝ) - 4) / (n : ℝ) := by
      unfold correctedL564
      field_simp [hn_ne]
      ring
    have hdiff4 : (minorJH4 n).det - printedL564 n 3 (-2) = -4 + 2 / (n : ℝ) := by
      rw [hdet4]
      unfold printedL564
      field_simp [hn_ne]
      ring
    have hne4 : (minorJH4 n).det ≠ printedL564 n 3 (-2) := by
      intro hEq
      have h0 : -4 + 2 / (n : ℝ) = 0 := by linarith [hdiff4]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul := congrArg (fun v => v * (n : ℝ)) h0
      field_simp [hn_ne] at hmul
      linarith
    exact ⟨hdet3.trans hcorr3.symm, hdet3, hdiff3, hne3,
      hdet4.trans hcorr4.symm, hdet4, hdiff4, hne4⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold minorJH3; simp [Matrix.det_fin_three]; norm_num
    · unfold printedL564; norm_num
    · unfold minorJH4
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.submatrix, Matrix.det_fin_three, Fin.succAbove]
      norm_num
    · unfold printedL564; norm_num

/-! ### Proof of Statement 4 -/

private lemma sum_sq_fin_succ (n : ℕ) :
    ∑ i : Fin (n + 1), ((i.val : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) ^ 2)]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem solution_centre_manifold_algebra_and_chi_identity :
    StatementCentreManifoldAlgebraAndChiIdentity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lemma_useful_proved
  · intro n a1 s h hn hh0 hhsum
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsum_beta_v : ∑ l : Fin n, betaParam n a1 l * vecV n l.succ = -a1 * (n : ℝ) := by
      have h1 :
          ∑ l : Fin n, betaParam n a1 l * vecV n l.succ =
          (n : ℝ) * (∑ l : Fin n, betaParam n a1 l) -
            2 * (∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ) * betaParam n a1 l) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold vecV
        simp only [Fin.val_succ]
        ring
      have hsumB := sum_betaParam_eq n hn a1
      have hsum_l : ∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        have h := sum_id_fin_succ n
        rw [Fin.sum_univ_succ] at h
        simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ] at h
        exact h
      have hsum_lg : ∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ) * gammaN n (l.val + 1) = 0 := by
        have h := sum_mul_gammaN_all_zero n hn
        rw [Fin.sum_univ_succ] at h
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ] at h
        exact h
      have h2 :
          ∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ) * betaParam n a1 l =
            (a1 - 1 / ((n : ℝ) + 1)) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
        unfold betaParam
        have hexp :
            ∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ) * (a1 - gammaN n (l.val + 1) - 1 / ((n : ℝ) + 1)) =
            (a1 - 1 / ((n : ℝ) + 1)) * (∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ)) -
              ∑ l : Fin n, ((l.val + 1 : ℕ) : ℝ) * gammaN n (l.val + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hexp, hsum_l, hsum_lg, sub_zero]
      rw [h1, h2]
      have hsb' : ∑ l : Fin n, betaParam n a1 l = a1 * (n : ℝ) - 1 := by linarith
      rw [hsb']
      field_simp [hn1]
      ring
    have hsum_beta_h : ∑ l : Fin n, betaParam n a1 l * h l.succ = -gammaProj h := by
      have hh_succ : ∑ l : Fin n, h l.succ = 0 := by
        rw [Fin.sum_univ_succ, hh0, zero_add] at hhsum
        exact hhsum
      have hgam_succ : ∑ l : Fin n, gammaN n (l.val + 1) * h l.succ = gammaProj h := by
        unfold gammaProj
        rw [Fin.sum_univ_succ, hh0, mul_zero, zero_add]
        rfl
      unfold betaParam
      have hexp :
          ∑ l : Fin n, (a1 - gammaN n (l.val + 1) - 1 / ((n : ℝ) + 1)) * h l.succ =
          (a1 - 1 / ((n : ℝ) + 1)) * (∑ l : Fin n, h l.succ) -
            ∑ l : Fin n, gammaN n (l.val + 1) * h l.succ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hexp, hh_succ, mul_zero, zero_sub, hgam_succ]
    have hdenB :
        denomBeta (betaParam n a1) (centreX s h) = a1 * (n : ℝ) - a1 * (n : ℝ) * s - gammaProj h := by
      unfold denomBeta centreX
      have hexp :
          1 + ∑ l : Fin n, betaParam n a1 l * (1 + vecV n l.succ * s + h l.succ) =
          (1 + ∑ l : Fin n, betaParam n a1 l) +
            (∑ l : Fin n, betaParam n a1 l * vecV n l.succ) * s +
            ∑ l : Fin n, betaParam n a1 l * h l.succ := by
        have hrew : ∀ l : Fin n,
            betaParam n a1 l * (1 + vecV n l.succ * s + h l.succ) =
              betaParam n a1 l + betaParam n a1 l * vecV n l.succ * s + betaParam n a1 l * h l.succ :=
          fun _ => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hexp, sum_betaParam_eq n hn a1, hsum_beta_v, hsum_beta_h]
      ring
    have hsum_alpha_v : ∑ l : Fin n, alphaParam n a1 l * vecV n l.castSucc = a1 * (n : ℝ) := by
      have h1 :
          ∑ l : Fin n, alphaParam n a1 l * vecV n l.castSucc =
            a1 * (n : ℝ) + ∑ l : Fin n, betaParam n a1 l * vecV n l.succ -
              betaParam n a1 ⟨n - 1, by omega⟩ * vecV n (Fin.last n) := by
        have hshift :
            (∑ l : Fin n, alphaParam n a1 l * vecV n l.castSucc) - a1 * (n : ℝ) =
            (∑ l : Fin n, betaParam n a1 l * vecV n l.succ) -
              betaParam n a1 ⟨n - 1, by omega⟩ * vecV n (Fin.last n) := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have h0 : alphaParam (m + 1) a1 0 = a1 := by unfold alphaParam; simp
          have hv0 : vecV (m + 1) (0 : Fin (m + 1)).castSucc = ((m + 1 : ℕ) : ℝ) := by
            unfold vecV; simp
          have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
          have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [h0, hv0, hlast_idx, hlast_succ]
          have hmid :
              ∑ i : Fin m, alphaParam (m + 1) a1 i.succ * vecV (m + 1) i.succ.castSucc =
              ∑ i : Fin m, betaParam (m + 1) a1 i.castSucc * vecV (m + 1) i.castSucc.succ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have ha_eq : alphaParam (m + 1) a1 i.succ = betaParam (m + 1) a1 i.castSucc := by
              unfold alphaParam
              have hne : i.succ.val ≠ 0 := by simp
              rw [dif_neg hne]
              congr 1
            rw [ha_eq]
            rfl
          rw [hmid]
          ring
        linarith
      have hbn : betaParam n a1 ⟨n - 1, by omega⟩ = a1 := by
        unfold betaParam
        rw [show n - 1 + 1 = n by omega, gammaN_self n hn]
        ring
      have hvn : vecV n (Fin.last n) = -(n : ℝ) := by
        unfold vecV; simp; ring
      rw [h1, hsum_beta_v, hbn, hvn]
      ring
    have hsum_alpha_h : ∑ l : Fin n, alphaParam n a1 l * h l.castSucc =
        -a1 * h (Fin.last n) - gammaProj h := by
      have hshift :
          ∑ l : Fin n, alphaParam n a1 l * h l.castSucc =
          (∑ l : Fin n, betaParam n a1 l * h l.succ) -
            betaParam n a1 ⟨n - 1, by omega⟩ * h (Fin.last n) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0c : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
        have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [h0c, hh0, mul_zero, zero_add, hlast_idx, hlast_succ]
        have hmid :
            ∑ i : Fin m, alphaParam (m + 1) a1 i.succ * h i.succ.castSucc =
            ∑ i : Fin m, betaParam (m + 1) a1 i.castSucc * h i.castSucc.succ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have ha_eq : alphaParam (m + 1) a1 i.succ = betaParam (m + 1) a1 i.castSucc := by
            unfold alphaParam
            have hne : i.succ.val ≠ 0 := by simp
            rw [dif_neg hne]
            congr 1
          rw [ha_eq]
          rfl
        rw [hmid]
        ring
      have hbn : betaParam n a1 ⟨n - 1, by omega⟩ = a1 := by
        unfold betaParam
        rw [show n - 1 + 1 = n by omega, gammaN_self n hn]
        ring
      rw [hshift, hsum_beta_h, hbn]
      ring
    have hdenA :
        denomAlpha (alphaParam n a1) (centreX s h) =
          a1 * (n : ℝ) + a1 * (n : ℝ) * s - a1 * h (Fin.last n) - gammaProj h := by
      unfold denomAlpha centreX
      have hexp :
          1 + ∑ l : Fin n, alphaParam n a1 l * (1 + vecV n l.castSucc * s + h l.castSucc) =
          (1 + ∑ l : Fin n, alphaParam n a1 l) +
            (∑ l : Fin n, alphaParam n a1 l * vecV n l.castSucc) * s +
            ∑ l : Fin n, alphaParam n a1 l * h l.castSucc := by
        have hrew : ∀ l : Fin n,
            alphaParam n a1 l * (1 + vecV n l.castSucc * s + h l.castSucc) =
              alphaParam n a1 l + alphaParam n a1 l * vecV n l.castSucc * s +
                alphaParam n a1 l * h l.castSucc := fun _ => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hexp, sum_alphaParam_eq n hn a1, hsum_alpha_v, hsum_alpha_h]
      ring
    set x := centreX s h
    set w := wVec (alphaParam n a1) (betaParam n a1) x
    have hw_sum : ∑ i : Fin (n + 1), w i = 0 := by
      dsimp only [w]
      unfold wVec
      rw [Finset.sum_add_distrib, sum_split_lt, sum_split_pos, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      ring
    have hchi_v : chiSum w = -(1 / 2 : ℝ) * dotProduct (vecV n) w := by
      unfold chiSum dotProduct vecV
      have hexp : ∑ j : Fin (n + 1), ((n : ℝ) - 2 * (j.val : ℝ)) * w j =
          (n : ℝ) * (∑ j : Fin (n + 1), w j) - 2 * (∑ j : Fin (n + 1), (j.val : ℝ) * w j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hw_sum]
      ring
    have hchi_exact : chiSum w = (h (Fin.last n) - 2 * (n : ℝ) * s) * gammaProj h := by
      have hchi_alg :
          chiSum w =
            (∑ j : Fin n, x j.castSucc) * denomBeta (betaParam n a1) x -
              (∑ j : Fin n, x j.succ) * denomAlpha (alphaParam n a1) x := by
        dsimp only [w]
        unfold chiSum wVec
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 :
            ∑ i : Fin (n + 1), (i.val : ℝ) *
              (if h1 : i.val < n then -x i * denomBeta (betaParam n a1) x +
                x (⟨i.val, h1⟩ : Fin n).succ * denomAlpha (alphaParam n a1) x else 0) =
            ∑ j : Fin n, (j.val : ℝ) *
              (-x j.castSucc * denomBeta (betaParam n a1) x +
                x j.succ * denomAlpha (alphaParam n a1) x) := by
          have hrew :
              ∑ i : Fin (n + 1), (i.val : ℝ) *
                (if h1 : i.val < n then -x i * denomBeta (betaParam n a1) x +
                  x (⟨i.val, h1⟩ : Fin n).succ * denomAlpha (alphaParam n a1) x else 0) =
              ∑ i : Fin (n + 1), if h1 : i.val < n then
                (i.val : ℝ) * (-x i * denomBeta (betaParam n a1) x +
                  x (⟨i.val, h1⟩ : Fin n).succ * denomAlpha (alphaParam n a1) x) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          rw [hrew, sum_split_lt]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc, Fin.eta]
        have h2 :
            ∑ i : Fin (n + 1), (i.val : ℝ) *
              (if h2 : 0 < i.val then x (⟨i.val - 1, by omega⟩ : Fin n).castSucc * denomBeta (betaParam n a1) x -
                x i * denomAlpha (alphaParam n a1) x else 0) =
            ∑ j : Fin n, ((j.val : ℝ) + 1) *
              (x j.castSucc * denomBeta (betaParam n a1) x -
                x j.succ * denomAlpha (alphaParam n a1) x) := by
          have hrew :
              ∑ i : Fin (n + 1), (i.val : ℝ) *
                (if h2 : 0 < i.val then x (⟨i.val - 1, by omega⟩ : Fin n).castSucc * denomBeta (betaParam n a1) x -
                  x i * denomAlpha (alphaParam n a1) x else 0) =
              ∑ i : Fin (n + 1), if h2 : 0 < i.val then
                (i.val : ℝ) * (x (⟨i.val - 1, by omega⟩ : Fin n).castSucc * denomBeta (betaParam n a1) x -
                  x i * denomAlpha (alphaParam n a1) x) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          rw [hrew, sum_split_pos]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta, Nat.cast_add, Nat.cast_one]
        rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsum_v : ∑ j : Fin (n + 1), vecV n j = 0 := by
        unfold vecV
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, sum_id_fin_succ]
        push_cast
        ring
      have hsum_x_all : ∑ j : Fin (n + 1), x j = (n : ℝ) + 1 := by
        dsimp only [x]
        unfold centreX
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          hsum_v, zero_mul, hhsum]
        simp
      have hsum_cast : ∑ j : Fin n, x j.castSucc = (n : ℝ) + (n : ℝ) * s - h (Fin.last n) := by
        rw [Fin.sum_univ_castSucc] at hsum_x_all
        have hxl : x (Fin.last n) = 1 - (n : ℝ) * s + h (Fin.last n) := by
          dsimp only [x]; unfold centreX vecV; simp; ring
        linarith
      have hsum_succ : ∑ j : Fin n, x j.succ = (n : ℝ) - (n : ℝ) * s := by
        rw [Fin.sum_univ_succ] at hsum_x_all
        have hx0 : x 0 = 1 + (n : ℝ) * s := by
          dsimp only [x]; unfold centreX vecV; simp [hh0]
        linarith
      rw [hchi_alg, hsum_cast, hsum_succ, hdenB, hdenA]
      ring
    exact ⟨hdenB, hdenA, hw_sum, hchi_v, hchi_exact⟩
  · intro n K
    unfold chiSum vecV
    have hexp :
        ∑ j : Fin (n + 1), (j.val : ℝ) * (K * ((n : ℝ) - 2 * (j.val : ℝ))) =
        K * ((n : ℝ) * (∑ j : Fin (n + 1), (j.val : ℝ)) -
          2 * (∑ j : Fin (n + 1), (j.val : ℝ) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, sum_id_fin_succ, sum_sq_fin_succ]
    ring
  · intro n hn r c
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    simp only [Matrix.mul_apply, lemma36MatB, lemma36MatA, Matrix.of_apply]
    by_cases hcn : c.val + 1 = n
    · rw [if_pos hcn]
      rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin (n - 1))]
      · have hk1 : (⟨n - 2, by omega⟩ : Fin (n - 1)).val + 1 = n - 1 := by simp; omega
        have hc2 : ¬(c.val + 2 = n) := by omega
        rw [if_pos hk1, if_pos hk1, if_neg hc2, if_pos hcn]
        field_simp [hn_ne]
      · intro k _ hk
        have hk_ne : k.val ≠ n - 2 := fun h => hk (Fin.ext h)
        have h1 : ¬(k.val + 1 = n - 1) := by omega
        rw [if_neg h1, if_neg h1]
        by_cases h2 : k.val + 2 = n - 1
        · rw [if_pos h2]
          have hc1 : ¬(c.val = k.val) := by omega
          have hc2 : ¬(c.val = k.val + 1) := by omega
          rw [if_neg hc1, if_neg hc2, mul_zero]
        · rw [if_neg h2]
          have hc1 : ¬(c.val = k.val) := by omega
          have hc2 : ¬(c.val = k.val + 1) := by omega
          have hc3 : ¬(c.val = k.val + 2) := by omega
          rw [if_neg hc1, if_neg hc2, if_neg hc3, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hcn, ↓reduceIte]
      by_cases hcn2 : c.val + 2 = n
      · have hfn : ∀ k : Fin (n - 1),
            (if k.val + 1 = n - 1 then -(((r.val : ℝ) + 2) / (n : ℝ))
             else if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) *
            (if k.val + 1 = n - 1 then
               if c.val + 2 = n then -1 else 0
             else if k.val + 2 = n - 1 then
               if c.val = k.val then 1 else if c.val = k.val + 1 then (1 - (n : ℝ)) / (n : ℝ) else 0
             else
               if c.val = k.val then 1 else if c.val = k.val + 1 then -2
               else if c.val = k.val + 2 then 1 else 0) =
            (if k.val = n - 2 then (((r.val : ℝ) + 2) / (n : ℝ)) else 0) +
            (if k.val = n - 3 then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) * ((1 - (n : ℝ)) / (n : ℝ)) else 0) +
            (if k.val + 3 = n - 1 then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) := by
          intro k
          by_cases hk1 : k.val = n - 2
          · have ha1 : k.val + 1 = n - 1 := by omega
            have hne2 : ¬(k.val = n - 3) := by omega
            have hne3 : ¬(k.val + 3 = n - 1) := by omega
            rw [if_pos ha1, if_pos ha1, if_pos hcn2, if_pos hk1, if_neg hne2, if_neg hne3]
            ring
          · by_cases hk2 : k.val = n - 3
            · have ha1 : ¬(k.val + 1 = n - 1) := by omega
              have ha2 : k.val + 2 = n - 1 := by omega
              have hc1 : ¬(c.val = k.val) := by omega
              have hc2 : c.val = k.val + 1 := by omega
              have hne3 : ¬(k.val + 3 = n - 1) := by omega
              rw [if_neg ha1, if_neg ha1, if_pos ha2, if_neg hc1, if_pos hc2,
                if_neg hk1, if_pos hk2, if_neg hne3]
              ring
            · by_cases hk3 : k.val + 3 = n - 1
              · have ha1 : ¬(k.val + 1 = n - 1) := by omega
                have ha2 : ¬(k.val + 2 = n - 1) := by omega
                have hc1 : ¬(c.val = k.val) := by omega
                have hc2 : ¬(c.val = k.val + 1) := by omega
                have hc3 : c.val = k.val + 2 := by omega
                rw [if_neg ha1, if_neg ha1, if_neg ha2, if_neg hc1, if_neg hc2, if_pos hc3,
                  if_neg hk1, if_neg hk2, if_pos hk3]
                ring
              · have ha1 : ¬(k.val + 1 = n - 1) := by omega
                have ha2 : ¬(k.val + 2 = n - 1) := by omega
                have hc1 : ¬(c.val = k.val) := by omega
                have hc2 : ¬(c.val = k.val + 1) := by omega
                have hc3 : ¬(c.val = k.val + 2) := by omega
                rw [if_neg ha1, if_neg ha1, if_neg ha2, if_neg hc1, if_neg hc2, if_neg hc3,
                  if_neg hk1, if_neg hk2, if_neg hk3]
                ring
        have hsum_fn :
            ∑ k : Fin (n - 1),
              (if k.val + 1 = n - 1 then -(((r.val : ℝ) + 2) / (n : ℝ))
               else if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) *
              (if k.val + 1 = n - 1 then
                 if c.val + 2 = n then -1 else 0
               else if k.val + 2 = n - 1 then
                 if c.val = k.val then 1 else if c.val = k.val + 1 then (1 - (n : ℝ)) / (n : ℝ) else 0
               else
                 if c.val = k.val then 1 else if c.val = k.val + 1 then -2
                 else if c.val = k.val + 2 then 1 else 0) =
            (∑ k : Fin (n - 1), (if k.val = n - 2 then (((r.val : ℝ) + 2) / (n : ℝ)) else 0)) +
            (∑ k : Fin (n - 1), (if k.val = n - 3 then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) * ((1 - (n : ℝ)) / (n : ℝ)) else 0)) +
            (∑ k : Fin (n - 1), (if k.val + 3 = n - 1 then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => hfn k
        rw [hsum_fn]
        have hs1 : ∑ k : Fin (n - 1), (if k.val = n - 2 then (((r.val : ℝ) + 2) / (n : ℝ)) else 0) =
            ((r.val : ℝ) + 2) / (n : ℝ) := by
          rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin (n - 1))]
          · simp
          · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h))]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hs2 : ∑ k : Fin (n - 1),
            (if k.val = n - 3 then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) * ((1 - (n : ℝ)) / (n : ℝ)) else 0) =
            (if r.val ≤ n - 3 then ((n - 3 - r.val + 1 : ℕ) : ℝ) else 0) * ((1 - (n : ℝ)) / (n : ℝ)) := by
          rw [Finset.sum_eq_single (⟨n - 3, by omega⟩ : Fin (n - 1))]
          · simp
          · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h))]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hs3 : ∑ k : Fin (n - 1),
            (if k.val + 3 = n - 1 then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) =
            if 4 ≤ n then (if r.val ≤ n - 4 then ((n - 4 - r.val + 1 : ℕ) : ℝ) else 0) else 0 := by
          by_cases hn4 : 4 ≤ n
          · rw [if_pos hn4, Finset.sum_eq_single (⟨n - 4, by omega⟩ : Fin (n - 1))]
            · have heq : (⟨n - 4, by omega⟩ : Fin (n - 1)).val + 3 = n - 1 := by simp; omega
              rw [if_pos heq]
            · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext (by simp; omega)))]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [if_neg hn4]
            refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
        rw [hs1, hs2, hs3]
        by_cases hrc : r.val = c.val
        · rw [if_pos hrc]
          have hr_eq : r.val = n - 2 := by omega
          have h1 : ¬(r.val ≤ n - 3) := by omega
          have h2 : ¬(r.val ≤ n - 4) := by omega
          rw [if_neg h1, if_neg h2, ite_self, hr_eq]
          have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
          rw [hcast]
          field_simp [hn_ne]
          ring
        · rw [if_neg hrc]
          have hr_le : r.val ≤ n - 3 := by omega
          rw [if_pos hr_le]
          by_cases hr3 : r.val = n - 3
          · have hs3_zero : (if 4 ≤ n then (if r.val ≤ n - 4 then ((n - 4 - r.val + 1 : ℕ) : ℝ) else 0) else 0) = 0 := by
              by_cases hn4 : 4 ≤ n
              · rw [if_pos hn4, if_neg (by omega : ¬(r.val ≤ n - 4))]
              · rw [if_neg hn4]
            rw [hs3_zero, hr3]
            have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub (by omega)
            simp only [Nat.sub_self, zero_add, Nat.cast_one]
            rw [hcast]
            field_simp [hn_ne]
            ring
          · have hn4 : 4 ≤ n := by omega
            have hr4 : r.val ≤ n - 4 := by omega
            rw [if_pos hn4, if_pos hr4]
            have hc1 : ((n - 3 - r.val + 1 : ℕ) : ℝ) = (n : ℝ) - 2 - (r.val : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
              norm_num; ring
            have hc2 : ((n - 4 - r.val + 1 : ℕ) : ℝ) = (n : ℝ) - 3 - (r.val : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
              norm_num; ring
            rw [hc1, hc2]
            field_simp [hn_ne]
            ring
      · have hc_le : c.val ≤ n - 3 := by omega
        have hfn : ∀ k : Fin (n - 1),
            (if k.val + 1 = n - 1 then -(((r.val : ℝ) + 2) / (n : ℝ))
             else if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) *
            (if k.val + 1 = n - 1 then
               if c.val + 2 = n then -1 else 0
             else if k.val + 2 = n - 1 then
               if c.val = k.val then 1 else if c.val = k.val + 1 then (1 - (n : ℝ)) / (n : ℝ) else 0
             else
               if c.val = k.val then 1 else if c.val = k.val + 1 then -2
               else if c.val = k.val + 2 then 1 else 0) =
            (if k.val = c.val then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) +
            (if k.val + 1 = c.val then -2 * (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) +
            (if k.val + 2 = c.val then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) := by
          intro k
          by_cases hk1 : k.val + 1 = n - 1
          · have h1 : ¬(k.val = c.val) := by omega
            have h2 : ¬(k.val + 1 = c.val) := by omega
            have h3 : ¬(k.val + 2 = c.val) := by omega
            rw [if_pos hk1, if_pos hk1, if_neg hcn2, if_neg h1, if_neg h2, if_neg h3]
            ring
          · rw [if_neg hk1, if_neg hk1]
            by_cases hk2 : k.val + 2 = n - 1
            · rw [if_pos hk2]
              have h2 : ¬(k.val + 1 = c.val) := by omega
              have h3 : ¬(k.val + 2 = c.val) := by omega
              by_cases hkc : k.val = c.val
              · rw [if_pos hkc.symm, if_pos hkc, if_neg h2, if_neg h3]; ring
              · have hck : ¬(c.val = k.val) := fun h => hkc h.symm
                have hck1 : ¬(c.val = k.val + 1) := by omega
                rw [if_neg hck, if_neg hck1, if_neg hkc, if_neg h2, if_neg h3]; ring
            · rw [if_neg hk2]
              by_cases hkc : k.val = c.val
              · have h2 : ¬(k.val + 1 = c.val) := by omega
                have h3 : ¬(k.val + 2 = c.val) := by omega
                rw [if_pos hkc.symm, if_pos hkc, if_neg h2, if_neg h3]; ring
              · have hck : ¬(c.val = k.val) := fun h => hkc h.symm
                rw [if_neg hck, if_neg hkc]
                by_cases h2 : k.val + 1 = c.val
                · have h3 : ¬(k.val + 2 = c.val) := by omega
                  rw [if_pos h2.symm, if_pos h2, if_neg h3]; ring
                · have hck1 : ¬(c.val = k.val + 1) := fun h => h2 h.symm
                  rw [if_neg hck1, if_neg h2]
                  by_cases h3 : k.val + 2 = c.val
                  · rw [if_pos h3.symm, if_pos h3]; ring
                  · have hck2 : ¬(c.val = k.val + 2) := fun h => h3 h.symm
                    rw [if_neg hck2, if_neg h3]; ring
        have hsum_fn :
            ∑ k : Fin (n - 1),
              (if k.val + 1 = n - 1 then -(((r.val : ℝ) + 2) / (n : ℝ))
               else if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) *
              (if k.val + 1 = n - 1 then
                 if c.val + 2 = n then -1 else 0
               else if k.val + 2 = n - 1 then
                 if c.val = k.val then 1 else if c.val = k.val + 1 then (1 - (n : ℝ)) / (n : ℝ) else 0
               else
                 if c.val = k.val then 1 else if c.val = k.val + 1 then -2
                 else if c.val = k.val + 2 then 1 else 0) =
            (∑ k : Fin (n - 1), (if k.val = c.val then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0)) +
            (∑ k : Fin (n - 1), (if k.val + 1 = c.val then -2 * (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0)) +
            (∑ k : Fin (n - 1), (if k.val + 2 = c.val then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => hfn k
        rw [hsum_fn]
        have hs0 : ∑ k : Fin (n - 1),
            (if k.val = c.val then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) =
            if r.val ≤ c.val then ((c.val - r.val + 1 : ℕ) : ℝ) else 0 := by
          rw [Finset.sum_eq_single (⟨c.val, by omega⟩ : Fin (n - 1))]
          · simp
          · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h))]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hs1 : ∑ k : Fin (n - 1),
            (if k.val + 1 = c.val then -2 * (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) =
            if 1 ≤ c.val then -2 * (if r.val ≤ c.val - 1 then ((c.val - 1 - r.val + 1 : ℕ) : ℝ) else 0) else 0 := by
          by_cases hc1 : 1 ≤ c.val
          · rw [if_pos hc1, Finset.sum_eq_single (⟨c.val - 1, by omega⟩ : Fin (n - 1))]
            · have heq : (⟨c.val - 1, by omega⟩ : Fin (n - 1)).val + 1 = c.val := by simp; omega
              rw [if_pos heq]
            · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext (by simp; omega)))]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [if_neg hc1]
            refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
        have hs2 : ∑ k : Fin (n - 1),
            (if k.val + 2 = c.val then (if r.val ≤ k.val then ((k.val - r.val + 1 : ℕ) : ℝ) else 0) else 0) =
            if 2 ≤ c.val then (if r.val ≤ c.val - 2 then ((c.val - 2 - r.val + 1 : ℕ) : ℝ) else 0) else 0 := by
          by_cases hc2 : 2 ≤ c.val
          · rw [if_pos hc2, Finset.sum_eq_single (⟨c.val - 2, by omega⟩ : Fin (n - 1))]
            · have heq : (⟨c.val - 2, by omega⟩ : Fin (n - 1)).val + 2 = c.val := by simp; omega
              rw [if_pos heq]
            · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext (by simp; omega)))]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [if_neg hc2]
            refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
        rw [hs0, hs1, hs2]
        by_cases hrc : r.val = c.val
        · rw [if_pos hrc, hrc, if_pos le_rfl]
          have h1 : (if 1 ≤ c.val then -2 * (if c.val ≤ c.val - 1 then ((c.val - 1 - c.val + 1 : ℕ) : ℝ) else 0) else 0) = 0 := by
            by_cases hc1 : 1 ≤ c.val
            · rw [if_pos hc1, if_neg (by omega : ¬(c.val ≤ c.val - 1)), mul_zero]
            · rw [if_neg hc1]
          have h2 : (if 2 ≤ c.val then (if c.val ≤ c.val - 2 then ((c.val - 2 - c.val + 1 : ℕ) : ℝ) else 0) else 0) = 0 := by
            by_cases hc2 : 2 ≤ c.val
            · rw [if_pos hc2, if_neg (by omega : ¬(c.val ≤ c.val - 2))]
            · rw [if_neg hc2]
          rw [h1, h2]
          simp
        · rw [if_neg hrc]
          by_cases hgt : c.val < r.val
          · have h0 : ¬(r.val ≤ c.val) := by omega
            have h1 : ¬(r.val ≤ c.val - 1) := by omega
            have h2 : ¬(r.val ≤ c.val - 2) := by omega
            rw [if_neg h0, if_neg h1, if_neg h2, mul_zero, ite_self, ite_self]
            ring
          · have hlt : r.val < c.val := by omega
            have hc1 : 1 ≤ c.val := by omega
            rw [if_pos (le_of_lt hlt), if_pos hc1, if_pos (by omega : r.val ≤ c.val - 1)]
            by_cases hr1 : r.val + 1 = c.val
            · have hs2_zero : (if 2 ≤ c.val then (if r.val ≤ c.val - 2 then ((c.val - 2 - r.val + 1 : ℕ) : ℝ) else 0) else 0) = 0 := by
                by_cases hc2 : 2 ≤ c.val
                · rw [if_pos hc2, if_neg (by omega : ¬(r.val ≤ c.val - 2))]
                · rw [if_neg hc2]
              rw [hs2_zero]
              have e0 : c.val - r.val + 1 = 2 := by omega
              have e1 : c.val - 1 - r.val + 1 = 1 := by omega
              rw [e0, e1]
              norm_num
            · have hc2 : 2 ≤ c.val := by omega
              rw [if_pos hc2, if_pos (by omega : r.val ≤ c.val - 2)]
              have e0 : ((c.val - r.val + 1 : ℕ) : ℝ) = (c.val : ℝ) - (r.val : ℝ) + 1 := by
                rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hlt)]
              have e1 : ((c.val - 1 - r.val + 1 : ℕ) : ℝ) = (c.val : ℝ) - (r.val : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub hc1,
                  Nat.cast_one]; ring
              have e2 : ((c.val - 2 - r.val + 1 : ℕ) : ℝ) = (c.val : ℝ) - (r.val : ℝ) - 1 := by
                rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub hc2]
                norm_num; ring
              rw [e0, e1, e2]
              ring

/-! ### Proof of Statement 5 -/

theorem solution_leading_taylor_coefficient_unfolding_and_L993_erratum :
    StatementLeadingTaylorCoefficientUnfoldingAndL993Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    induction i with
    | zero =>
      cases k with
      | zero => simp
      | succ k' => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : (Nat.descFactorial (m + 1) (k + 1) : ℝ) =
          (Nat.descFactorial m (k + 1) : ℝ) + ((k : ℝ) + 1) * (Nat.descFactorial m k : ℝ) := by
        have hnat : Nat.descFactorial (m + 1) (k + 1) =
            Nat.descFactorial m (k + 1) + (k + 1) * Nat.descFactorial m k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose,
            Nat.descFactorial_eq_factorial_mul_choose,
            Nat.descFactorial_eq_factorial_mul_choose,
            Nat.choose_succ_succ, Nat.factorial_succ]
          ring
        exact_mod_cast hnat
      rw [hstep]
      field_simp [hk1]
  · intro c hc2 hrec m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [hc2]
      unfold leadC
      norm_num [Nat.factorial]
    | succ k hk ih =>
      rw [hrec k hk, ih]
      unfold leadC
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [hfac, pow_succ (-1 : ℝ), pow_succ (2 : ℝ)]
      field_simp [hfk_ne, hk1_ne]
  · intro n hn
    dsimp only
    have hM_odd : Odd (multM n) := ⟨n / 2, rfl⟩
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := ne_of_gt hn2_pos
    have hKM :
        12 * leadC (multM n - 1) *
            (∑ l : Fin (n + 1), (Nat.descFactorial l.val (multM n - 1) : ℝ) * gammaN n l.val) /
            (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
          thm33KM n := by
      have huse := lemma_useful_proved n hn
      rcases Nat.even_or_odd n with hev | hodd
      · have hM1 : multM n - 1 = n := by
          unfold multM
          rcases hev with ⟨m, rfl⟩
          omega
        rw [hM1, (huse.1 hev).2]
        unfold leadC thm33KM
        have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
        rw [hev.neg_one_pow]
        have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
        rw [hpow]
        field_simp [hfn_ne, hn1_ne, hn2_ne]
        ring
      · have hM1 : multM n - 1 = n - 1 := by
          unfold multM
          rcases hodd with ⟨m, rfl⟩
          omega
        have hev1 : Even (n - 1) := by
          rcases hodd with ⟨m, rfl⟩
          exact ⟨m, by omega⟩
        rw [hM1, (huse.2 hodd).2]
        unfold leadC thm33KM
        have hfn_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by positivity
        rw [hev1.neg_one_pow]
        have hpow : (2 : ℝ) ^ (n + 2) = 8 * (2 : ℝ) ^ (n - 1) := by
          have heq : n + 2 = (n - 1) + 3 := by omega
          rw [heq, pow_add]
          ring
        rw [hpow]
        field_simp [hfn_ne, hn1_ne, hn2_ne]
        ring
    have hW0 : thm33KM n * (n : ℝ) = thm33W0Coeff n := by
      unfold thm33KM thm33W0Coeff
      ring
    have hneg : thm33W0Coeff n < 0 := by
      unfold thm33W0Coeff
      have hnum : 0 < 3 * (2 : ℝ) ^ (n + 2) * (n : ℝ) := by positivity
      have hden : 0 < ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) := by positivity
      rw [neg_div]
      exact neg_lt_zero.mpr (div_pos hnum hden)
    exact ⟨hM_odd, hKM, hW0, hneg⟩
  · intro a1 s
    have hth2 : thm33W0Coeff 2 = -(8 / 3 : ℝ) := by
      unfold thm33W0Coeff; norm_num
    have hb0 : betaParam 2 a1 0 = a1 - 1 := by
      unfold betaParam gammaN polyP; norm_num; ring
    have hb1 : betaParam 2 a1 1 = a1 := by
      unfold betaParam gammaN polyP; norm_num
    have ha0 : alphaParam 2 a1 0 = a1 := by
      unfold alphaParam; simp
    have ha1 : alphaParam 2 a1 1 = a1 - 1 := by
      unfold alphaParam; simp [hb0]
    refine ⟨?_, ?_, hth2⟩
    · rw [hth2]
      simp [wVec, denomAlpha, denomBeta, centreX, vecV, Fin.sum_univ_two, ha0, ha1, hb0, hb1]
      ring
    · simp [wVec, denomAlpha, denomBeta, centreX, vecV, Fin.sum_univ_two, ha0, ha1, hb0, hb1]
      ring
  · intro k mu hk hmu
    have hzeroE : unfoldPolyEven k mu 0 = -1 := by
      unfold unfoldPolyEven
      have hprod : ∏ l ∈ Finset.Icc 1 k, (0 - (1 + (l : ℝ) * mu)) * (0 - (1 + (l : ℝ) * mu)⁻¹) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        rw [Finset.mem_Icc] at hl
        have hpos : 0 < 1 + (l : ℝ) * mu := by positivity
        have hne : 1 + (l : ℝ) * mu ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
      rw [hprod]
      ring
    have hzeroO : unfoldPolyOdd k mu 0 = -1 := by
      unfold unfoldPolyOdd
      rw [hzeroE]
      ring
    have hmu0E : ∀ u : ℝ, unfoldPolyEven k 0 u = (u - 1) ^ (2 * k + 1) := by
      intro u
      unfold unfoldPolyEven
      have hprod :
          ∏ l ∈ Finset.Icc 1 k, (u - (1 + (l : ℝ) * 0)) * (u - (1 + (l : ℝ) * 0)⁻¹) =
            (u - 1) ^ (2 * k) := by
        have hrew : ∀ l ∈ Finset.Icc 1 k,
            (u - (1 + (l : ℝ) * 0)) * (u - (1 + (l : ℝ) * 0)⁻¹) = (u - 1) ^ 2 := fun _ _ => by
          norm_num; ring
        rw [Finset.prod_congr rfl hrew, Finset.prod_const, Nat.card_Icc]
        rw [show k + 1 - 1 = k by omega, ← pow_mul]
      rw [hprod, pow_succ]
      ring
    have hmu0O : ∀ u : ℝ, unfoldPolyOdd k 0 u = (u + 1) * (u - 1) ^ (2 * k + 1) := by
      intro u
      unfold unfoldPolyOdd
      rw [hmu0E u]
    let roots : Fin (2 * k + 1) → ℝ := fun i =>
      if i.val = 0 then 1
      else if i.val ≤ k then 1 + (i.val : ℝ) * mu
      else (1 + ((i.val - k : ℕ) : ℝ) * mu)⁻¹
    have hroot_pos : ∀ i : Fin (2 * k + 1), 0 < roots i := by
      intro i
      dsimp only [roots]
      split_ifs with h0 hle
      · norm_num
      · positivity
      · have hpos : 0 < 1 + ((i.val - k : ℕ) : ℝ) * mu := by positivity
        exact inv_pos.mpr hpos
    have hroot_inj : Function.Injective roots := by
      intro i j hij
      dsimp only [roots] at hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · rw [if_pos hi0, if_neg hj0] at hij
        by_cases hjl : j.val ≤ k
        · rw [if_pos hjl] at hij
          have hjp : (0 : ℝ) < (j.val : ℝ) * mu := mul_pos (Nat.cast_pos.mpr (by omega)) hmu
          linarith
        · rw [if_neg hjl] at hij
          have hgt : 1 < 1 + ((j.val - k : ℕ) : ℝ) * mu := by
            have hjp : (0 : ℝ) < ((j.val - k : ℕ) : ℝ) * mu :=
              mul_pos (Nat.cast_pos.mpr (by omega)) hmu
            linarith
          have hlt : (1 + ((j.val - k : ℕ) : ℝ) * mu)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
          linarith
      · rw [if_neg hi0, if_pos hj0] at hij
        by_cases hil : i.val ≤ k
        · rw [if_pos hil] at hij
          have hip : (0 : ℝ) < (i.val : ℝ) * mu := mul_pos (Nat.cast_pos.mpr (by omega)) hmu
          linarith
        · rw [if_neg hil] at hij
          have hgt : 1 < 1 + ((i.val - k : ℕ) : ℝ) * mu := by
            have hip : (0 : ℝ) < ((i.val - k : ℕ) : ℝ) * mu :=
              mul_pos (Nat.cast_pos.mpr (by omega)) hmu
            linarith
          have hlt : (1 + ((i.val - k : ℕ) : ℝ) * mu)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
          linarith
      · rw [if_neg hi0, if_neg hj0] at hij
        by_cases hil : i.val ≤ k <;> by_cases hjl : j.val ≤ k
        · rw [if_pos hil, if_pos hjl] at hij
          have heqR : (i.val : ℝ) = (j.val : ℝ) := by
            have hmul : (i.val : ℝ) * mu = (j.val : ℝ) * mu := by linarith
            exact mul_right_cancel₀ (ne_of_gt hmu) hmul
          exact Fin.ext (Nat.cast_injective heqR)
        · rw [if_pos hil, if_neg hjl] at hij
          have hgt1 : 1 < 1 + (i.val : ℝ) * mu := by
            have hip : (0 : ℝ) < (i.val : ℝ) * mu := mul_pos (Nat.cast_pos.mpr (by omega)) hmu
            linarith
          have hgt2 : 1 < 1 + ((j.val - k : ℕ) : ℝ) * mu := by
            have hjp : (0 : ℝ) < ((j.val - k : ℕ) : ℝ) * mu :=
              mul_pos (Nat.cast_pos.mpr (by omega)) hmu
            linarith
          have hlt2 : (1 + ((j.val - k : ℕ) : ℝ) * mu)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt2
          linarith
        · rw [if_neg hil, if_pos hjl] at hij
          have hgt1 : 1 < 1 + ((i.val - k : ℕ) : ℝ) * mu := by
            have hip : (0 : ℝ) < ((i.val - k : ℕ) : ℝ) * mu :=
              mul_pos (Nat.cast_pos.mpr (by omega)) hmu
            linarith
          have hlt1 : (1 + ((i.val - k : ℕ) : ℝ) * mu)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
          have hgt2 : 1 < 1 + (j.val : ℝ) * mu := by
            have hjp : (0 : ℝ) < (j.val : ℝ) * mu := mul_pos (Nat.cast_pos.mpr (by omega)) hmu
            linarith
          linarith
        · rw [if_neg hil, if_neg hjl] at hij
          have hinv := inv_injective hij
          have hmul : ((i.val - k : ℕ) : ℝ) * mu = ((j.val - k : ℕ) : ℝ) * mu := by linarith
          have hsub : i.val - k = j.val - k :=
            Nat.cast_injective (mul_right_cancel₀ (ne_of_gt hmu) hmul)
          exact Fin.ext (by omega)
    have hroot_zero : ∀ i : Fin (2 * k + 1),
        unfoldPolyEven k mu (roots i) = 0 ∧ unfoldPolyOdd k mu (roots i) = 0 := by
      intro i
      have hevZ : unfoldPolyEven k mu (roots i) = 0 := by
        unfold unfoldPolyEven
        dsimp only [roots]
        by_cases h0 : i.val = 0
        · rw [if_pos h0]; simp
        · rw [if_neg h0]
          by_cases hle : i.val ≤ k
          · rw [if_pos hle]
            have hmem : i.val ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hle⟩
            have hp0 :
                ∏ l ∈ Finset.Icc 1 k,
                  (1 + (i.val : ℝ) * mu - (1 + (l : ℝ) * mu)) *
                    (1 + (i.val : ℝ) * mu - (1 + (l : ℝ) * mu)⁻¹) = 0 :=
              Finset.prod_eq_zero hmem (by ring)
            rw [hp0, mul_zero]
          · rw [if_neg hle]
            have hmem : i.val - k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hp0 :
                ∏ l ∈ Finset.Icc 1 k,
                  ((1 + ((i.val - k : ℕ) : ℝ) * mu)⁻¹ - (1 + (l : ℝ) * mu)) *
                    ((1 + ((i.val - k : ℕ) : ℝ) * mu)⁻¹ - (1 + (l : ℝ) * mu)⁻¹) = 0 :=
              Finset.prod_eq_zero hmem (by ring)
            rw [hp0, mul_zero]
      exact ⟨hevZ, by unfold unfoldPolyOdd; rw [hevZ, mul_zero]⟩
    exact ⟨hzeroE, hzeroO, hmu0E, hmu0O, roots, hroot_inj,
      fun i => ⟨hroot_pos i, (hroot_zero i).1, (hroot_zero i).2⟩⟩
  · intro n a1 hn hbeta_pos
    have hrf : rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) = (a1 * (n : ℝ)) ^ 2 := by
      unfold rescaleFactor denomAlpha denomBeta vecE
      simp only [mul_one]
      rw [sum_alphaParam_eq n hn a1, sum_betaParam_eq n hn a1]
      ring
    have hb0 : 0 < betaParam n a1 ⟨0, by omega⟩ := hbeta_pos ⟨0, by omega⟩
    unfold betaParam gammaN polyP at hb0
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hgam1_even : Even n → a1 > 1 := by
      intro hev
      rw [if_pos hev] at hb0
      simp only [zero_add, Nat.choose_one_right] at hb0
      have hsimpl :
          a1 - (-1 : ℝ) ^ (1 + 1) * (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) * (n : ℝ) -
            1 / ((n : ℝ) + 1) = a1 - 1 := by
        field_simp [hn0, hn1]
        ring
      linarith
    have hgam1_odd : Odd n → a1 > ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
      intro hodd
      rw [if_neg (Nat.not_even_iff_odd.mpr hodd)] at hb0
      simp only [zero_add, Nat.choose_one_right, Nat.cast_one] at hb0
      have hsimpl :
          a1 - (-1 : ℝ) ^ (1 + 1) * ((n : ℝ) - 2 * 1) / ((n : ℝ) * ((n : ℝ) + 1)) * (n : ℝ) -
            1 / ((n : ℝ) + 1) = a1 - ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        field_simp [hn0, hn1]
        ring
      linarith
    have hev_gt : Even n → (n : ℝ) ^ 2 < rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) := by
      intro hev
      rw [hrf]
      have ha1 : 1 < a1 := hgam1_even hev
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have han : (n : ℝ) < a1 * (n : ℝ) := by nlinarith
      nlinarith
    have hgt94 : (9 / 4 : ℝ) < rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) := by
      rw [hrf]
      rcases Nat.even_or_odd n with hev | hodd
      · have ha1 : 1 < a1 := hgam1_even hev
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have han : (2 : ℝ) < a1 * (n : ℝ) := by nlinarith
        nlinarith
      · have ha1 : ((n : ℝ) - 1) / ((n : ℝ) + 1) < a1 := hgam1_odd hodd
        have hn3_nat : 3 ≤ n := by
          rcases hodd with ⟨m, rfl⟩
          omega
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3_nat
        have h32 : (3 / 2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have han : (3 / 2 : ℝ) < a1 * (n : ℝ) := by
          have hmul : ((n : ℝ) - 1) / ((n : ℝ) + 1) * (n : ℝ) < a1 * (n : ℝ) :=
            mul_lt_mul_of_pos_right ha1 (by positivity)
          have hcomm : ((n : ℝ) - 1) / ((n : ℝ) + 1) * (n : ℝ) =
              (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by ring
          linarith
        nlinarith
    have hne1 : rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) ≠ 1 := by linarith
    have hf0_neg : thm33W0Coeff n / rescaleFactor (alphaParam n a1) (betaParam n a1) (vecE n) < 0 := by
      have hw0_neg : thm33W0Coeff n < 0 := by
        unfold thm33W0Coeff
        have hnum : 0 < 3 * (2 : ℝ) ^ (n + 2) * (n : ℝ) := by positivity
        have hden : 0 < ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) := by positivity
        rw [neg_div]
        exact neg_lt_zero.mpr (div_pos hnum hden)
      exact div_neg_of_neg_of_pos hw0_neg (by linarith)
    exact ⟨hrf, hev_gt, hgt94, hne1, hf0_neg⟩

end BioProblems.UnlimitedMultistabilityPhosphorylation
