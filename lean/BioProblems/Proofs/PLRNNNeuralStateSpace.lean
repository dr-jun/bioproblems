import BioProblems.Statements.PLRNNNeuralStateSpace

/-!
# Verified Proofs for Piecewise-Linear Recurrent Neural Networks (PLRNN)

Machine-checked Lean 4 proofs for Durstewitz (2017), *PLoS Computational Biology*:
1. Exact region-indexed fixed-point equation and per-region uniqueness
   (`solution_region_fixed_point_characterization`).
2. Global `ℓ_∞` contraction and fixed-point uniqueness (`solution_global_contraction_attractor`).
3. 2-neuron mutual-inhibition working-memory bistability and Jury stability
   (`solution_two_neuron_multistability_and_jury`).
-/

namespace BioProblems.Proofs.PLRNNNeuralStateSpace

open BioProblems.Statements.PLRNNNeuralStateSpace

theorem solution_region_fixed_point_characterization :
    TargetRegionFixedPointCharacterization := by
  have hChar :
      ∀ (M : ℕ) (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ : Fin M → ℝ)
        (Ω : Finset (Fin M)) (z : Fin M → ℝ),
      ConsistentMask θ Ω z →
      (plrnnStep A W θ z = z ↔
        (regionSystemMatrix A W Ω).mulVec z = (maskedMatrix W Ω).mulVec θ) := by
    intro M A W θ Ω z ⟨hIn, hOut⟩
    have hTerm : ∀ i j : Fin M,
        W i j * reluThresh θ z j =
        maskedMatrix W Ω i j * z j - maskedMatrix W Ω i j * θ j := by
      intro i j
      unfold reluThresh maskedMatrix
      by_cases hj : j ∈ Ω
      · simp only [hj, ↓reduceIte, zero_mul, sub_zero]
        have hle : z j - θ j ≤ 0 := by linarith [hIn j hj]
        rw [max_eq_left hle, mul_zero]
      · simp only [hj, ↓reduceIte]
        have hgt : 0 ≤ z j - θ j := by linarith [hOut j hj]
        rw [max_eq_right hgt]
        ring
    constructor
    · intro hfix
      ext i
      have hi := congrFun hfix i
      unfold plrnnStep at hi
      simp only [regionSystemMatrix, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
      have hsum :
          ∑ j : Fin M, ((if i = j then A i else 0) + maskedMatrix W Ω i j -
              if i = j then (1 : ℝ) else 0) * z j =
          A i * z i - z i + ∑ j : Fin M, maskedMatrix W Ω i j * z j := by
        have hsplit :
            ∀ j : Fin M,
              ((if i = j then A i else 0) + maskedMatrix W Ω i j -
                if i = j then (1 : ℝ) else 0) * z j =
              (if i = j then (A i - 1) * z j else 0) + maskedMatrix W Ω i j * z j := by
          intro j
          split_ifs <;> ring
        calc ∑ j : Fin M, ((if i = j then A i else 0) + maskedMatrix W Ω i j -
                if i = j then (1 : ℝ) else 0) * z j
            = ∑ j : Fin M, ((if i = j then (A i - 1) * z j else 0) +
                maskedMatrix W Ω i j * z j) := Finset.sum_congr rfl (fun j _ => hsplit j)
          _ = (∑ j : Fin M, if i = j then (A i - 1) * z j else 0) +
                ∑ j : Fin M, maskedMatrix W Ω i j * z j := Finset.sum_add_distrib
          _ = A i * z i - z i + ∑ j : Fin M, maskedMatrix W Ω i j * z j := by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hsum]
      have hrel :
          ∑ j : Fin M, W i j * reluThresh θ z j =
          (∑ j : Fin M, maskedMatrix W Ω i j * z j) -
          (∑ j : Fin M, maskedMatrix W Ω i j * θ j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => hTerm i j)
      rw [hrel] at hi
      linarith
    · intro heq
      ext i
      have hi := congrFun heq i
      simp only [regionSystemMatrix, Matrix.mulVec, dotProduct, Matrix.sub_apply,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply] at hi
      have hsum :
          ∑ j : Fin M, ((if i = j then A i else 0) + maskedMatrix W Ω i j -
              if i = j then (1 : ℝ) else 0) * z j =
          A i * z i - z i + ∑ j : Fin M, maskedMatrix W Ω i j * z j := by
        have hsplit :
            ∀ j : Fin M,
              ((if i = j then A i else 0) + maskedMatrix W Ω i j -
                if i = j then (1 : ℝ) else 0) * z j =
              (if i = j then (A i - 1) * z j else 0) + maskedMatrix W Ω i j * z j := by
          intro j
          split_ifs <;> ring
        calc ∑ j : Fin M, ((if i = j then A i else 0) + maskedMatrix W Ω i j -
                if i = j then (1 : ℝ) else 0) * z j
            = ∑ j : Fin M, ((if i = j then (A i - 1) * z j else 0) +
                maskedMatrix W Ω i j * z j) := Finset.sum_congr rfl (fun j _ => hsplit j)
          _ = (∑ j : Fin M, if i = j then (A i - 1) * z j else 0) +
                ∑ j : Fin M, maskedMatrix W Ω i j * z j := Finset.sum_add_distrib
          _ = A i * z i - z i + ∑ j : Fin M, maskedMatrix W Ω i j * z j := by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hsum] at hi
      unfold plrnnStep
      have hrel :
          ∑ j : Fin M, W i j * reluThresh θ z j =
          (∑ j : Fin M, maskedMatrix W Ω i j * z j) -
          (∑ j : Fin M, maskedMatrix W Ω i j * θ j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => hTerm i j)
      rw [hrel]
      linarith
  refine ⟨hChar, ?_⟩
  intro M A W θ Ω z1 z2 hunit hC1 hC2 hF1 hF2
  have heq1 := (hChar M A W θ Ω z1 hC1).mp hF1
  have heq2 := (hChar M A W θ Ω z2 hC2).mp hF2
  have heq : (regionSystemMatrix A W Ω).mulVec z1 = (regionSystemMatrix A W Ω).mulVec z2 :=
    heq1.trans heq2.symm
  have hinv := Matrix.nonsing_inv_mul _ hunit
  have h1 := congrArg (fun v => (regionSystemMatrix A W Ω)⁻¹.mulVec v) heq
  simpa [Matrix.mulVec_mulVec, hinv] using h1

theorem solution_global_contraction_attractor : TargetGlobalContractionAttractor := by
  have hReluLip : ∀ u v t : ℝ, |max 0 (u - t) - max 0 (v - t)| ≤ |u - v| := by
    intro u v t
    rcases le_total 0 (u - t) with hu | hu <;> rcases le_total 0 (v - t) with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
      have : (u - t) - (v - t) = u - v := by ring
      rw [this]
    · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
          abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
  have hStepLip :
      ∀ (M : ℕ) (A : Fin M → ℝ) (W : Matrix (Fin M) (Fin M) ℝ) (θ z1 z2 : Fin M → ℝ) (L D : ℝ),
        0 ≤ D →
        (∀ i, |A i| + ∑ j : Fin M, |W i j| ≤ L) →
        (∀ j, |z1 j - z2 j| ≤ D) →
        (∀ i, |plrnnStep A W θ z1 i - plrnnStep A W θ z2 i| ≤ L * D) := by
    intro M A W θ z1 z2 L D hD hL hdist i
    unfold plrnnStep
    have hrew :
        (A i * z1 i + ∑ j : Fin M, W i j * reluThresh θ z1 j) -
        (A i * z2 i + ∑ j : Fin M, W i j * reluThresh θ z2 j) =
        A i * (z1 i - z2 i) +
        ∑ j : Fin M, W i j * (reluThresh θ z1 j - reluThresh θ z2 j) := by
      have hsub :
          (∑ j : Fin M, W i j * reluThresh θ z1 j) -
          (∑ j : Fin M, W i j * reluThresh θ z2 j) =
          ∑ j : Fin M, W i j * (reluThresh θ z1 j - reluThresh θ z2 j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      linarith
    rw [hrew]
    have htri := abs_add_le (A i * (z1 i - z2 i))
      (∑ j : Fin M, W i j * (reluThresh θ z1 j - reluThresh θ z2 j))
    have h1 : |A i * (z1 i - z2 i)| ≤ |A i| * D := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdist i) (abs_nonneg _)
    have h2 : |∑ j : Fin M, W i j * (reluThresh θ z1 j - reluThresh θ z2 j)| ≤
        (∑ j : Fin M, |W i j|) * D := by
      calc |∑ j : Fin M, W i j * (reluThresh θ z1 j - reluThresh θ z2 j)|
          ≤ ∑ j : Fin M, |W i j * (reluThresh θ z1 j - reluThresh θ z2 j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin M, |W i j| * D := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (le_trans (hReluLip (z1 j) (z2 j) (θ j)) (hdist j)) (abs_nonneg _)
        _ = (∑ j : Fin M, |W i j|) * D := by rw [Finset.sum_mul]
    have hcomb : |A i| * D + (∑ j : Fin M, |W i j|) * D ≤ L * D := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hL i) hD
    linarith
  refine ⟨hReluLip, hStepLip, ?_⟩
  intro M A W θ z1 z2 L hLlt hL hF1 hF2
  rcases eq_or_ne M 0 with rfl | hM
  · ext i; exact Fin.elim0 i
  · have hne : (Finset.univ : Finset (Fin M)).Nonempty := by
      refine ⟨⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => |z1 j - z2 j|) hne
    set D := |z1 i0 - z2 i0|
    have hD_nonneg : 0 ≤ D := abs_nonneg _
    have hbound : ∀ j : Fin M, |z1 j - z2 j| ≤ D := fun j => hi0 j (Finset.mem_univ j)
    have hstep := hStepLip M A W θ z1 z2 L D hD_nonneg hL hbound i0
    rw [hF1, hF2] at hstep
    have hD_zero : D = 0 := by nlinarith
    ext j
    have hj : |z1 j - z2 j| ≤ 0 := by linarith [hbound j]
    have hj0 : |z1 j - z2 j| = 0 := le_antisymm hj (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hj0)

theorem solution_two_neuron_multistability_and_jury :
    TargetTwoNeuronMultistabilityAndJury := by
  refine ⟨?_, ?_⟩
  · intro tr det lam ⟨htr, hdet⟩ hroot
    rw [abs_lt] at htr ⊢
    have hP1 : 0 < 1 - tr + det := by linarith
    have hPm1 : 0 < 1 + tr + det := by linarith
    constructor
    · by_contra hle
      push Not at hle
      have hlam_sq : 1 ≤ lam ^ 2 := by nlinarith
      have hcomb : (lam + 1) * (lam - 1) + (1 + tr + det) =
          (lam ^ 2 - tr * lam + det) + tr * (lam + 1) := by ring
      nlinarith
    · by_contra hge
      push Not at hge
      have hcomb : (lam - 1) * (lam + 1) + (1 - tr + det) =
          (lam ^ 2 - tr * lam + det) + tr * (lam - 1) := by ring
      nlinarith
  · intro a1 a2 w12 w21 θ1 θ2 ha1 ha2 hθ1 hθ2 hw12 hw21 hc1 hc2
    dsimp only
    rw [abs_lt] at ha1 ha2
    have h1ma1 : 0 < 1 - a1 := by linarith
    have h1ma2 : 0 < 1 - a2 := by linarith
    have hw12θ2_pos : 0 < w12 * θ2 := mul_pos_of_neg_of_neg hw12 hθ2
    have hw21θ1_pos : 0 < w21 * θ1 := mul_pos_of_neg_of_neg hw21 hθ1
    have hΔ_neg : (1 - a1) * (1 - a2) - w12 * w21 < 0 := by
      have hmul : (1 - a1) * (-θ1) * ((1 - a2) * (-θ2)) < (w12 * θ2) * (w21 * θ1) :=
        mul_lt_mul'' hc2 hc1 (mul_pos h1ma1 (by linarith)).le (mul_pos h1ma2 (by linarith)).le
      have hθprod : 0 < θ1 * θ2 := mul_pos_of_neg_of_neg hθ1 hθ2
      have hrew : (1 - a1) * (1 - a2) * (θ1 * θ2) < (w12 * w21) * (θ1 * θ2) := by linarith
      nlinarith
    have hΔ_ne : (1 - a1) * (1 - a2) - w12 * w21 ≠ 0 := ne_of_lt hΔ_neg
    have hz10_2_le : -w21 * θ1 / (1 - a2) < θ2 := by
      rw [div_lt_iff₀ h1ma2]
      linarith
    have hz01_1_le : -w12 * θ2 / (1 - a1) < θ1 := by
      rw [div_lt_iff₀ h1ma1]
      linarith
    have hz11_1_gt : θ1 < (-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) /
        ((1 - a1) * (1 - a2) - w12 * w21) := by
      rw [lt_div_iff_of_neg hΔ_neg]
      have hident :
          θ1 * ((1 - a1) * (1 - a2) - w12 * w21) - (-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) =
          (1 - a2) * ((1 - a1) * θ1 + w12 * θ2) := by ring
      have hpos : 0 < (1 - a2) * ((1 - a1) * θ1 + w12 * θ2) := by
        apply mul_pos h1ma2
        linarith
      linarith
    have hz11_2_gt : θ2 < (-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) /
        ((1 - a1) * (1 - a2) - w12 * w21) := by
      rw [lt_div_iff_of_neg hΔ_neg]
      have hident :
          θ2 * ((1 - a1) * (1 - a2) - w12 * w21) - (-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) =
          (1 - a1) * ((1 - a2) * θ2 + w21 * θ1) := by ring
      have hpos : 0 < (1 - a1) * ((1 - a2) * θ2 + w21 * θ1) := by
        apply mul_pos h1ma1
        linarith
      linarith
    refine ⟨?_, ?_, ?_, ?_, hΔ_neg, hz11_1_gt, hz11_2_gt, ?_, ?_⟩
    · intro hEq
      have h1 : (0 : ℝ) = -w12 * θ2 / (1 - a1) := congrArg Prod.fst hEq
      have hneg : -w12 * θ2 / (1 - a1) < 0 := by linarith
      linarith
    · unfold plrnn2
      simp only [Prod.mk.injEq]
      rw [max_eq_left (by linarith : -w21 * θ1 / (1 - a2) - θ2 ≤ 0),
          max_eq_right (by linarith : 0 ≤ 0 - θ1)]
      constructor
      · ring
      · field_simp [ne_of_gt h1ma2]
        ring
    · unfold plrnn2
      simp only [Prod.mk.injEq]
      rw [max_eq_right (by linarith : 0 ≤ 0 - θ2),
          max_eq_left (by linarith : -w12 * θ2 / (1 - a1) - θ1 ≤ 0)]
      constructor
      · field_simp [ne_of_gt h1ma1]
        ring
      · ring
    · unfold IsJuryStable2
      rw [abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
    · unfold plrnn2
      simp only [Prod.mk.injEq]
      rw [max_eq_right (by linarith : 0 ≤ (-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) /
            ((1 - a1) * (1 - a2) - w12 * w21) - θ2),
          max_eq_right (by linarith : 0 ≤ (-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) /
            ((1 - a1) * (1 - a2) - w12 * w21) - θ1)]
      set Δ := (1 - a1) * (1 - a2) - w12 * w21
      constructor
      · apply mul_right_cancel₀ hΔ_ne
        have h1 : (a1 * ((-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) / Δ) +
            w12 * ((-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) / Δ - θ2)) * Δ =
            a1 * (-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) +
            w12 * ((-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) - θ2 * Δ) := by
          field_simp [hΔ_ne]
        rw [h1, div_mul_cancel₀ _ hΔ_ne]
        dsimp [Δ]
        ring
      · apply mul_right_cancel₀ hΔ_ne
        have h2 : (a2 * ((-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) / Δ) +
            w21 * ((-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) / Δ - θ1)) * Δ =
            a2 * (-w21 * (1 - a1) * θ1 - w12 * w21 * θ2) +
            w21 * ((-w12 * (1 - a2) * θ2 - w12 * w21 * θ1) - θ1 * Δ) := by
          field_simp [hΔ_ne]
        rw [h2, div_mul_cancel₀ _ hΔ_ne]
        dsimp [Δ]
        ring
    · intro ⟨htr, _⟩
      rw [abs_lt] at htr
      have h1 : a1 + a2 < 1 + (a1 * a2 - w12 * w21) := htr.2
      linarith

end BioProblems.Proofs.PLRNNNeuralStateSpace
