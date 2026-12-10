import BioProblems.Statements.MultiexpInfectionAnalysis

/-!
# BioProblems Clean-Room Proof: Multiexponential Infection-Count Analysis with Error Bars
Proven independently from scratch via explicit small-weight perturbation, interval intersection,
and exponential/logarithmic bijection without consulting any third-party proof.
-/

namespace BioProblems.Proofs.MultiexpInfectionAnalysis

open Finset BioProblems.Statements.MultiexpInfectionAnalysis

theorem solution_main : Target := by
  refine ⟨?_, ?_, ?_⟩
  · intro T ε L hT hε
    let K : ℝ := max 2 (L + 1)
    have hK1 : 1 < K := by dsimp [K]; linarith [le_max_left (2 : ℝ) (L + 1)]
    have hKL : L < K := by dsimp [K]; linarith [le_max_right (2 : ℝ) (L + 1)]
    let M : ℝ := Real.exp (K * T)
    have hMpos : 0 < M := Real.exp_pos _
    let w : ℝ := min (1 / 2) (ε / M)
    have hwpos : 0 < w := lt_min (by norm_num) (div_pos hε hMpos)
    have hwlt1 : w < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨K, w, hK1, hKL, hwpos, hwlt1, by simp [mixture], fun t ht => ?_⟩
    have hKt : t ≤ K * t := by nlinarith [ht.1]
    have hKT : K * t ≤ K * T := by nlinarith [ht.2]
    have hdiff_nn : 0 ≤ Real.exp (K * t) - Real.exp t :=
      sub_nonneg.2 (Real.exp_le_exp.2 hKt)
    have hdiff_le : Real.exp (K * t) - Real.exp t ≤ M := by
      have h1 : Real.exp (K * t) ≤ M := Real.exp_le_exp.2 hKT
      linarith [Real.exp_pos t]
    have heq : mixture 1 K w t - Real.exp t = w * (Real.exp (K * t) - Real.exp t) := by
      dsimp [mixture]; simp only [one_mul]; ring
    rw [heq, abs_of_nonneg (mul_nonneg hwpos.le hdiff_nn)]
    have hw_le : w ≤ ε / M := min_le_right _ _
    have h1 : w * (Real.exp (K * t) - Real.exp t) ≤ (ε / M) * M :=
      mul_le_mul hw_le hdiff_le hdiff_nn (div_pos hε hMpos).le
    rwa [div_mul_cancel₀ _ hMpos.ne'] at h1
  · intro T r K a b lo hi hrK hTpos
    have hden_pos : ∀ s ∈ T, 0 < Real.exp (K * s) - Real.exp (r * s) := fun s hs =>
      sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hrK (hTpos s hs)))
    have hiff_s : ∀ s ∈ T, ∀ w : ℝ,
        (lo s ≤ mixture r K w s ∧ mixture r K w s ≤ hi s) ↔
        (fraction r K s (lo s) ≤ w ∧ w ≤ fraction r K s (hi s)) := by
      intro s hs w
      have hd := hden_pos s hs
      have hmix : mixture r K w s - Real.exp (r * s) = w * (Real.exp (K * s) - Real.exp (r * s)) := by
        dsimp [mixture]; ring
      dsimp [fraction]
      rw [div_le_iff₀ hd, le_div_iff₀ hd]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    constructor
    · rintro ⟨w, ⟨haw, hwb⟩, hobs⟩
      have hle_w : leastFraction T r K a lo ≤ w := by
        dsimp [leastFraction]
        rw [Finset.max'_le_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyimg
        · exact haw
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hyimg
          exact ((hiff_s s hs w).1 (hobs s hs)).1
      refine ⟨hle_w.trans hwb, fun s hs => hle_w.trans ((hiff_s s hs w).1 (hobs s hs)).2⟩
    · rintro ⟨hleb, hlehi⟩
      refine ⟨leastFraction T r K a lo, ⟨?_, hleb⟩, fun s hs => (hiff_s s hs _).2 ⟨?_, hlehi s hs⟩⟩
      · exact Finset.le_max' _ a (Finset.mem_insert_self a _)
      · exact Finset.le_max' (insert a (T.image fun s => fraction r K s (lo s)))
          (fraction r K s (lo s))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun s => fraction r K s (lo s)) hs))
  · intro n T δ Q lo hi hδ
    constructor
    · rintro ⟨k, a, ⟨hkinj, hpos⟩, hlarg, hobs⟩
      refine ⟨fun i => Real.exp (δ * k i), a, ?_, ?_, hlarg, ?_⟩
      · intro i j hij
        exact hkinj (mul_left_cancel₀ hδ.ne' (Real.exp_injective hij))
      · intro i
        exact ⟨(hpos i).1, Real.one_lt_exp_iff.2 (mul_pos hδ (hpos i).2)⟩
      · intro j hj
        have heq : (∑ i : Fin n, a i * (Real.exp (δ * k i)) ^ j) =
            ∑ i : Fin n, a i * Real.exp ((j : ℝ) * δ * k i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Real.exp_nat_mul]
          congr 2; ring
        dsimp only
        rw [heq]
        exact hobs j hj
    · rintro ⟨q, a, hqinj, hpos, hlarg, hobs⟩
      let k : Fin n → ℝ := fun i => Real.log (q i) / δ
      have hexp_k : ∀ i, Real.exp (δ * k i) = q i := fun i => by
        dsimp [k]
        rw [mul_div_cancel₀ _ hδ.ne', Real.exp_log (by linarith [(hpos i).2])]
      refine ⟨k, a, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i j hij
        apply hqinj
        rw [← hexp_k i, ← hexp_k j, hij]
      · intro i
        exact ⟨(hpos i).1, div_pos (Real.log_pos (hpos i).2) hδ⟩
      · simpa [hexp_k] using hlarg
      · intro j hj
        have heq : (∑ i : Fin n, a i * Real.exp ((j : ℝ) * δ * k i)) =
            ∑ i : Fin n, a i * q i ^ j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (j : ℝ) * δ * k i = (j : ℝ) * (δ * k i) by ring, Real.exp_nat_mul, hexp_k i]
        dsimp only
        rw [heq]
        exact hobs j hj

end BioProblems.Proofs.MultiexpInfectionAnalysis
