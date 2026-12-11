import BioProblems.Statements.INGNNDrugTarget

/-!
# Verified Proofs for iNGNN-DTI Drug-Target Interaction Architecture

Machine-checked Lean 4 proofs for Sun, Li, Leung & Hu (2024),
*Bioinformatics* 40(3):btae135 (`PMC10957515`):
1. Davis affinity log-transform `pK_d = -log₁₀(K_d / 10^9)` (`solution_affinity_transform`).
2. Laplace-smoothed PPM normalization, alphabet-size erratum (`R = 21` counterexample), and
   corrected general-alphabet formula (`solution_laplace_ppm_normalization_and_erratum`).
3. Nested GNN `k`-subgraph pooling permutation invariance, graph-isomorphism equivariance,
   Lipschitz message-passing stability, and Cross-AFT implicit attention
   (`solution_ngnn_pooling_lipschitz_and_cross_aft`).
-/

namespace BioProblems.Proofs.INGNNDrugTarget

open BioProblems.Statements.INGNNDrugTarget

private lemma pKd_eq_nine_sub_logb {Kd : ℝ} (hKd : 0 < Kd) :
    pKd Kd = 9 - Real.logb 10 Kd := by
  unfold pKd
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (9 : ℕ) := by positivity
  rw [Real.logb_div (ne_of_gt hKd) (ne_of_gt h10pos),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

theorem solution_affinity_transform : TargetAffinityTransform := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Kd hKd
    exact pKd_eq_nine_sub_logb hKd
  · intro K1 K2 hK1 hlt
    have hK2 : 0 < K2 := lt_trans hK1 hlt
    rw [pKd_eq_nine_sub_logb hK1, pKd_eq_nine_sub_logb hK2]
    have hlog : Real.logb 10 K1 < Real.logb 10 K2 :=
      Real.logb_lt_logb (by norm_num) hK1 hlt
    linarith
  · intro Kd hKd
    have h10Kd : 0 < 10 * Kd := by positivity
    rw [pKd_eq_nine_sub_logb h10Kd, pKd_eq_nine_sub_logb hKd,
        Real.logb_mul (by norm_num) (ne_of_gt hKd),
        Real.logb_self_eq_one (by norm_num)]
    ring
  · intro Kd m hKd
    have hpow : 0 < (10 : ℝ) ^ m := zpow_pos (by norm_num) m
    have hmul : 0 < (10 : ℝ) ^ m * Kd := mul_pos hpow hKd
    rw [pKd_eq_nine_sub_logb hmul, pKd_eq_nine_sub_logb hKd,
        Real.logb_mul (ne_of_gt hpow) (ne_of_gt hKd),
        ← Real.rpow_intCast (10 : ℝ) m,
        Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  · intro Kd c hKd hc
    have hmul : 0 < c * Kd := mul_pos hc hKd
    rw [pKd_eq_nine_sub_logb hmul, pKd_eq_nine_sub_logb hKd,
        Real.logb_mul (ne_of_gt hc) (ne_of_gt hKd)]
    ring
  · intro Kd hKd
    rw [pKd_eq_nine_sub_logb hKd]
    have h100 : Real.logb 10 100 = 2 := by
      have hsq : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    constructor
    · intro hge
      have hle : Real.logb 10 Kd ≤ Real.logb 10 100 := by linarith
      exact (Real.logb_le_logb (by norm_num) hKd (by norm_num)).mp hle
    · intro hle
      have hlog : Real.logb 10 Kd ≤ Real.logb 10 100 :=
        (Real.logb_le_logb (by norm_num) hKd (by norm_num)).mpr hle
      linarith
  · intro Kd hKd
    rw [pKd_eq_nine_sub_logb hKd]
    have hexp : 9 - (9 - Real.logb 10 Kd) = Real.logb 10 Kd := by ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hKd]
  · intro y
    have hpos : 0 < (10 : ℝ) ^ (9 - y) := Real.rpow_pos_of_pos (by norm_num) _
    rw [pKd_eq_nine_sub_logb hpos, Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  · intro Kd hKd
    have hlog10 : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hderiv_log : HasDerivAt Real.log Kd⁻¹ Kd := Real.hasDerivAt_log (ne_of_gt hKd)
    have hderiv_div : HasDerivAt (fun u : ℝ => Real.log u / Real.log 10) (Kd⁻¹ / Real.log 10) Kd :=
      hderiv_log.div_const (Real.log 10)
    have hderiv_sub : HasDerivAt (fun u : ℝ => 9 - Real.log u / Real.log 10)
        (0 - Kd⁻¹ / Real.log 10) Kd :=
      (hasDerivAt_const Kd (9 : ℝ)).sub hderiv_div
    have hval : 0 - Kd⁻¹ / Real.log 10 = -(1 / (Kd * Real.log 10)) := by
      field_simp [ne_of_gt hKd, hlog10]
      ring
    rw [hval] at hderiv_sub
    refine hderiv_sub.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hKd] with u hu
    rw [pKd_eq_nine_sub_logb hu, Real.logb]

theorem solution_laplace_ppm_normalization_and_erratum :
    TargetLaplacePPMNormalizationAndErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F p N hp hN hF hsum
    have hden : 0 < N + p := by linarith
    have hden_ne : N + p ≠ 0 := ne_of_gt hden
    constructor
    · unfold ppmPrinted
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hden_ne]
    · intro r
      unfold ppmPrinted
      have hFr_le : F r ≤ N := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => hF j) (Finset.mem_univ r)
      constructor
      · exact div_pos (by linarith [hF r]) hden
      · rw [div_lt_one hden]
        linarith
  · intro R F p N hp hN hsum
    have hden : 0 < N + p := by linarith
    have hden_ne : N + p ≠ 0 := ne_of_gt hden
    have hcol : ∑ r : Fin R, ppmPrinted (F r) p N = 1 + ((R : ℝ) - 4) * p / (4 * (N + p)) := by
      unfold ppmPrinted
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      field_simp [hden_ne]
      ring
    refine ⟨hcol, ?_⟩
    rw [hcol]
    constructor
    · intro heq
      have hzero : ((R : ℝ) - 4) * p / (4 * (N + p)) = 0 := by linarith
      have h4den : (4 : ℝ) * (N + p) ≠ 0 := by positivity
      have hmul0 : ((R : ℝ) - 4) * p = 0 := (div_eq_zero_iff.mp hzero).resolve_right h4den
      have hR4 : (R : ℝ) - 4 = 0 := (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hp)
      have hReq : (R : ℝ) = (4 : ℕ) := by norm_num; linarith
      exact Nat.cast_injective hReq
    · intro hR
      subst hR
      norm_num
  · refine ⟨fun r : Fin 21 => if r = 0 then (100 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
    · intro r
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr]
    · rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 21)]
      simp
    · unfold ppmPrinted
      rw [← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ (0 : Fin 21)]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                 nsmul_eq_mul, Nat.cast_ofNat]
      norm_num
    · unfold ppmPrinted
      rw [← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ (0 : Fin 21)]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                 nsmul_eq_mul, Nat.cast_ofNat]
      norm_num
  · intro R F p N hR hp hN hF hsum
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
    have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
    have hden : 0 < N + p := by linarith
    have hden_ne : N + p ≠ 0 := ne_of_gt hden
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ppmCorrected
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      field_simp [hRne, hden_ne]
    · intro r
      unfold ppmCorrected
      have hFr_le : F r ≤ N := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => hF j) (Finset.mem_univ r)
      have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hpR : p / (R : ℝ) ≤ p := div_le_self (le_of_lt hp) h1R
      constructor
      · exact div_pos (add_pos_of_nonneg_of_pos (hF r) (div_pos hp hRpos)) hden
      · rw [div_le_one hden]
        linarith
    · intro hR2 r
      unfold ppmCorrected
      have hFr_le : F r ≤ N := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => hF j) (Finset.mem_univ r)
      have h1R : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hR2)
      have hpR : p / (R : ℝ) < p := div_lt_self hp h1R
      rw [div_lt_one hden]
      linarith
    · intro hNpos r
      unfold ppmCorrected
      have hNne : N ≠ 0 := ne_of_gt hNpos
      field_simp [hNne, hRne, hden_ne]
  · intro f p N
    unfold ppmCorrected ppmPrinted
    norm_num

private lemma gcnLayer_equivariant {n d : ℕ}
    (nbr nbr' : Fin n → Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : Fin n → EuclideanSpace ℝ (Fin d))
    (hnbr : ∀ u, nbr' (π u) = (nbr u).map π.toEmbedding) (u : Fin n) :
    gcnLayer nbr' W σ (fun v => h (π.symm v)) (π u) = gcnLayer nbr W σ h u := by
  unfold gcnLayer
  rw [hnbr u, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

private lemma gcnLayer_lipschitz {n d : ℕ}
    (nbr : Fin n → Finset (Fin n))
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Lσ : ℝ) (hLσ : 0 ≤ Lσ)
    (hσ : ∀ x y, ‖σ x - σ y‖ ≤ Lσ * ‖x - y‖)
    (h1 h2 : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n) :
    ‖gcnLayer nbr W σ h1 u - gcnLayer nbr W σ h2 u‖ ≤
      Lσ * ‖W‖ * ∑ j ∈ nbr u, ‖h1 j - h2 j‖ := by
  unfold gcnLayer
  have h1s := hσ (∑ j ∈ nbr u, W (h1 j)) (∑ j ∈ nbr u, W (h2 j))
  have hsub : (∑ j ∈ nbr u, W (h1 j)) - (∑ j ∈ nbr u, W (h2 j)) =
      ∑ j ∈ nbr u, W (h1 j - h2 j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_sub]
  have hnorm_sum : ‖∑ j ∈ nbr u, W (h1 j - h2 j)‖ ≤ ∑ j ∈ nbr u, ‖W‖ * ‖h1 j - h2 j‖ := by
    calc ‖∑ j ∈ nbr u, W (h1 j - h2 j)‖
        ≤ ∑ j ∈ nbr u, ‖W (h1 j - h2 j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ nbr u, ‖W‖ * ‖h1 j - h2 j‖ :=
          Finset.sum_le_sum (fun j _ => W.le_opNorm (h1 j - h2 j))
  calc ‖σ (∑ j ∈ nbr u, W (h1 j)) - σ (∑ j ∈ nbr u, W (h2 j))‖
      ≤ Lσ * ‖(∑ j ∈ nbr u, W (h1 j)) - (∑ j ∈ nbr u, W (h2 j))‖ := h1s
    _ = Lσ * ‖∑ j ∈ nbr u, W (h1 j - h2 j)‖ := by rw [hsub]
    _ ≤ Lσ * ∑ j ∈ nbr u, ‖W‖ * ‖h1 j - h2 j‖ := mul_le_mul_of_nonneg_left hnorm_sum hLσ
    _ = Lσ * (‖W‖ * ∑ j ∈ nbr u, ‖h1 j - h2 j‖) := by rw [← Finset.mul_sum]
    _ = Lσ * ‖W‖ * ∑ j ∈ nbr u, ‖h1 j - h2 j‖ := by ring

theorem solution_ngnn_pooling_lipschitz_and_cross_aft :
    TargetNGNNPoolingLipschitzAndCrossAFT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d S π h hS
    refine Finset.sum_bij (fun v _ => π v) ?_ ?_ ?_ ?_
    · intro v hv
      exact (hS v).mpr hv
    · intro v1 _ v2 _ heq
      exact π.injective heq
    · intro w hw
      refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
      have hmem : π (π.symm w) ∈ S := by simpa using hw
      exact (hS (π.symm w)).mp hmem
    · intro v _
      rfl
  · intro n d nbr nbr' sub sub' π W W0 W1 σ vPrev h hnbr hsub
    dsimp only
    have hngnn : ∀ u, ngnnExtractor nbr' sub' W σ (fun v => h (π.symm v)) (π u) =
        ngnnExtractor nbr sub W σ h u := by
      intro u
      unfold ngnnExtractor subgraphPool
      rw [hsub u, Finset.sum_map]
      refine Finset.sum_congr rfl ?_
      intro v _
      exact gcnLayer_equivariant nbr nbr' π W σ h hnbr v
    have hvn : virtualNodeUpdate W0 W1 σ vPrev (fun v => h (π.symm v)) =
        virtualNodeUpdate W0 W1 σ vPrev h := by
      unfold virtualNodeUpdate
      congr 1
      congr 1
      exact Equiv.sum_comp π.symm (fun v => W1 (h v))
    refine ⟨hngnn, ?_, hvn, ?_⟩
    · calc ∑ u : Fin n, ngnnExtractor nbr' sub' W σ (fun v => h (π.symm v)) u
          = ∑ u : Fin n, ngnnExtractor nbr' sub' W σ (fun v => h (π.symm v)) (π u) :=
              (Equiv.sum_comp π (fun u => ngnnExtractor nbr' sub' W σ (fun v => h (π.symm v)) u)).symm
        _ = ∑ u : Fin n, ngnnExtractor nbr sub W σ h u :=
              Finset.sum_congr rfl (fun u _ => hngnn u)
    · intro u
      unfold virtualNodeBroadcast
      rw [hngnn u, hvn]
  · intro n d nbr sub W W0 W1 σ Lσ ε Δ v1 v2 h1 h2 hLσ hε hσ hpert hdeg
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact gcnLayer_lipschitz nbr W σ Lσ hLσ hσ h1 h2 u
    · intro u
      unfold ngnnExtractor subgraphPool
      rw [← Finset.sum_sub_distrib]
      have hstep : ∀ v ∈ sub u,
          ‖gcnLayer nbr W σ h1 v - gcnLayer nbr W σ h2 v‖ ≤
            (Δ : ℝ) * Lσ * ‖W‖ * ε := by
        intro v _
        have hg := gcnLayer_lipschitz nbr W σ Lσ hLσ hσ h1 h2 v
        have hsum_eps : ∑ j ∈ nbr v, ‖h1 j - h2 j‖ ≤ ((nbr v).card : ℝ) * ε := by
          calc ∑ j ∈ nbr v, ‖h1 j - h2 j‖
              ≤ ∑ _j ∈ nbr v, ε := Finset.sum_le_sum (fun j _ => hpert j)
            _ = ((nbr v).card : ℝ) * ε := by simp [nsmul_eq_mul]
        have hcard_le : ((nbr v).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
        have hLW : 0 ≤ Lσ * ‖W‖ := mul_nonneg hLσ (norm_nonneg W)
        have hcard_eps : ((nbr v).card : ℝ) * ε ≤ (Δ : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hcard_le hε
        calc ‖gcnLayer nbr W σ h1 v - gcnLayer nbr W σ h2 v‖
            ≤ Lσ * ‖W‖ * ∑ j ∈ nbr v, ‖h1 j - h2 j‖ := hg
          _ ≤ Lσ * ‖W‖ * (((nbr v).card : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum_eps hLW
          _ ≤ Lσ * ‖W‖ * ((Δ : ℝ) * ε) := mul_le_mul_of_nonneg_left hcard_eps hLW
          _ = (Δ : ℝ) * Lσ * ‖W‖ * ε := by ring
      calc ‖∑ v ∈ sub u, (gcnLayer nbr W σ h1 v - gcnLayer nbr W σ h2 v)‖
          ≤ ∑ v ∈ sub u, ‖gcnLayer nbr W σ h1 v - gcnLayer nbr W σ h2 v‖ := norm_sum_le _ _
        _ ≤ ∑ _v ∈ sub u, ((Δ : ℝ) * Lσ * ‖W‖ * ε) := Finset.sum_le_sum hstep
        _ = ((sub u).card : ℝ) * ((Δ : ℝ) * Lσ * ‖W‖ * ε) := by simp [nsmul_eq_mul]
        _ = ((sub u).card : ℝ) * (Δ : ℝ) * Lσ * ‖W‖ * ε := by ring
    · unfold virtualNodeUpdate
      have h1s := hσ (W0 v1 + ∑ i : Fin n, W1 (h1 i)) (W0 v2 + ∑ i : Fin n, W1 (h2 i))
      have hsub : (W0 v1 + ∑ i : Fin n, W1 (h1 i)) - (W0 v2 + ∑ i : Fin n, W1 (h2 i)) =
          W0 (v1 - v2) + ∑ i : Fin n, W1 (h1 i - h2 i) := by
        rw [add_sub_add_comm, ← map_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_sub]
      have hnorm_sum : ‖∑ i : Fin n, W1 (h1 i - h2 i)‖ ≤ ‖W1‖ * ∑ i : Fin n, ‖h1 i - h2 i‖ := by
        calc ‖∑ i : Fin n, W1 (h1 i - h2 i)‖
            ≤ ∑ i : Fin n, ‖W1 (h1 i - h2 i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin n, ‖W1‖ * ‖h1 i - h2 i‖ :=
              Finset.sum_le_sum (fun i _ => W1.le_opNorm (h1 i - h2 i))
          _ = ‖W1‖ * ∑ i : Fin n, ‖h1 i - h2 i‖ := by rw [← Finset.mul_sum]
      have hnorm_add : ‖W0 (v1 - v2) + ∑ i : Fin n, W1 (h1 i - h2 i)‖ ≤
          ‖W0‖ * ‖v1 - v2‖ + ‖W1‖ * ∑ i : Fin n, ‖h1 i - h2 i‖ := by
        calc ‖W0 (v1 - v2) + ∑ i : Fin n, W1 (h1 i - h2 i)‖
            ≤ ‖W0 (v1 - v2)‖ + ‖∑ i : Fin n, W1 (h1 i - h2 i)‖ := norm_add_le _ _
          _ ≤ ‖W0‖ * ‖v1 - v2‖ + ‖W1‖ * ∑ i : Fin n, ‖h1 i - h2 i‖ :=
              add_le_add (W0.le_opNorm (v1 - v2)) hnorm_sum
      calc ‖σ (W0 v1 + ∑ i : Fin n, W1 (h1 i)) - σ (W0 v2 + ∑ i : Fin n, W1 (h2 i))‖
          ≤ Lσ * ‖(W0 v1 + ∑ i : Fin n, W1 (h1 i)) - (W0 v2 + ∑ i : Fin n, W1 (h2 i))‖ := h1s
        _ = Lσ * ‖W0 (v1 - v2) + ∑ i : Fin n, W1 (h1 i - h2 i)‖ := by rw [hsub]
        _ ≤ Lσ * (‖W0‖ * ‖v1 - v2‖ + ‖W1‖ * ∑ i : Fin n, ‖h1 i - h2 i‖) :=
            mul_le_mul_of_nonneg_left hnorm_add hLσ
  · intro m q c M k w v π hm hM hv
    have hexp_pos : 0 < Real.exp (-q) := Real.exp_pos (-q)
    have hsig_pos : 0 < sigmoid q := by
      unfold sigmoid
      exact inv_pos.mpr (by linarith)
    have hsig_lt : sigmoid q < 1 := by
      unfold sigmoid
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩, Finset.mem_univ _⟩
    have hdenom_pos : 0 < ∑ j : Fin m, Real.exp (k j + w j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) hne
    have hdenom_ne : ∑ j : Fin m, Real.exp (k j + w j) ≠ 0 := ne_of_gt hdenom_pos
    have hwt_pos : ∀ j : Fin m, 0 < crossAftWeight q k w j := fun j =>
      div_pos (mul_pos hsig_pos (Real.exp_pos _)) hdenom_pos
    have hwt_sum : ∑ j : Fin m, crossAftWeight q k w j = sigmoid q := by
      unfold crossAftWeight
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hdenom_ne]
    have hdecomp : crossAftOutput q k w v = ∑ j : Fin m, crossAftWeight q k w j * v j := by
      unfold crossAftOutput crossAftWeight
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    refine ⟨hsig_pos, hsig_lt, hwt_pos, hwt_sum, hdecomp, ?_, ?_, ?_⟩
    · unfold crossAftOutput
      have hnum : ∑ j : Fin m, Real.exp (k j + c + w j) * v j =
          Real.exp c * ∑ j : Fin m, Real.exp (k j + w j) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        have hadd : k j + c + w j = c + (k j + w j) := by ring
        rw [hadd, Real.exp_add, mul_assoc]
      have hden : ∑ j : Fin m, Real.exp (k j + c + w j) =
          Real.exp c * ∑ j : Fin m, Real.exp (k j + w j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        have hadd : k j + c + w j = c + (k j + w j) := by ring
        rw [hadd, Real.exp_add]
      rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos c))]
    · unfold crossAftOutput
      have hnum : ∑ j : Fin m, Real.exp (k (π j) + w (π j)) * v (π j) =
          ∑ j : Fin m, Real.exp (k j + w j) * v j :=
        Equiv.sum_comp π (fun j => Real.exp (k j + w j) * v j)
      have hden : ∑ j : Fin m, Real.exp (k (π j) + w (π j)) =
          ∑ j : Fin m, Real.exp (k j + w j) :=
        Equiv.sum_comp π (fun j => Real.exp (k j + w j))
      rw [hnum, hden]
    · rw [hdecomp]
      calc |∑ j : Fin m, crossAftWeight q k w j * v j|
          ≤ ∑ j : Fin m, |crossAftWeight q k w j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, crossAftWeight q k w j * |v j| := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [abs_mul, abs_of_pos (hwt_pos j)]
        _ ≤ ∑ j : Fin m, crossAftWeight q k w j * M :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (le_of_lt (hwt_pos j)))
        _ = (∑ j : Fin m, crossAftWeight q k w j) * M := by rw [← Finset.sum_mul]
        _ = sigmoid q * M := by rw [hwt_sum]

end BioProblems.Proofs.INGNNDrugTarget
