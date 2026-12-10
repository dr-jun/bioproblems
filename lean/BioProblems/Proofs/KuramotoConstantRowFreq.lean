import BioProblems.Statements.KuramotoConstantRowFreq

/-!
# BioProblems Clean-Room Proof: Constant-Row Kuramoto Synchronization Frequency
Proven independently from scratch via antisymmetry of sine coupling, Cauchy-Schwarz AM-HM
inequality, and `Real.arcsin` phase-locking construction without consulting any third-party proof.
-/

namespace BioProblems.Proofs.KuramotoConstantRowFreq

open Filter Topology Finset BioProblems.Statements.KuramotoConstantRowFreq

private lemma sum_sin_sub_zero {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, Real.sin (x j - x i) = 0 := by
  have hswap : ∑ i : Fin n, ∑ j : Fin n, Real.sin (x j - x i) =
      ∑ i : Fin n, ∑ j : Fin n, Real.sin (x i - x j) := Finset.sum_comm
  have hneg : ∑ i : Fin n, ∑ j : Fin n, Real.sin (x i - x j) =
      -(∑ i : Fin n, ∑ j : Fin n, Real.sin (x j - x i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.sin_neg, neg_sub]
  linarith

private lemma am_hm_identity {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    2 * ((∑ i, c i) * (∑ i, (c i)⁻¹) - (n : ℝ) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) := by
  have hterm : ∀ i j : Fin n,
      (c i - c j) ^ 2 / (c i * c j) = c i * (c j)⁻¹ + c j * (c i)⁻¹ - 2 := by
    intro i j
    have hi : c i ≠ 0 := (hc i).ne'
    have hj : c j ≠ 0 := (hc j).ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, c i * (c j)⁻¹ = (∑ i, c i) * (∑ j, (c j)⁻¹) := by
    rw [Finset.sum_mul_sum]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, c j * (c i)⁻¹ = (∑ i, c i) * (∑ j, (c j)⁻¹) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have h3 : ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) = 2 * (n : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, h2, h3]
  ring

theorem solution_main : Target := by
  constructor
  · intro n c ω₀ K₀ Ω θ hne hsol htend
    have hbal_t : ∀ t : ℝ, ∑ i : Fin n, (c i)⁻¹ * deriv (θ i) t = (n : ℝ) * ω₀ := by
      intro t
      have hterm : ∀ i : Fin n, (c i)⁻¹ * deriv (θ i) t = ω₀ + K₀ * ∑ j, Real.sin (θ j t - θ i t) := by
        intro i
        rw [(hsol i t).deriv, ← mul_assoc, inv_mul_cancel₀ (hne i), one_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sin_sub_zero]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hlim : Tendsto (fun t => ∑ i : Fin n, (c i)⁻¹ * deriv (θ i) t) atTop
        (𝓝 (∑ i : Fin n, (c i)⁻¹ * Ω)) :=
      tendsto_finsetSum univ fun i _ => (htend i).const_mul (c i)⁻¹
    have hconst : Tendsto (fun t => ∑ i : Fin n, (c i)⁻¹ * deriv (θ i) t) atTop (𝓝 ((n : ℝ) * ω₀)) := by
      simp_rw [hbal_t]
      exact tendsto_const_nhds
    have hbal : Ω * ∑ i : Fin n, (c i)⁻¹ = (n : ℝ) * ω₀ := by
      have heq := tendsto_nhds_unique hlim hconst
      rw [← Finset.sum_mul, mul_comm] at heq
      exact heq
    refine ⟨hbal, fun hω hpos => ?_⟩
    have hsum_inv_pos : n = 0 ∨ 0 < ∑ i : Fin n, (c i)⁻¹ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl rfl
      · right
        have h0 : (⟨0, hn⟩ : Fin n) ∈ univ := mem_univ _
        exact Finset.sum_pos (fun i _ => inv_pos.2 (hpos i)) ⟨⟨0, hn⟩, h0⟩
    have hcs_nonneg : (n : ℝ) ^ 2 ≤ (∑ i, c i) * (∑ i, (c i)⁻¹) := by
      have hid := am_hm_identity c hpos
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j)).le
      linarith
    have hle : (n : ℝ) * Ω ≤ ∑ i, c i * ω₀ := by
      rcases hsum_inv_pos with rfl | hsp
      · simp
      · rw [← Finset.sum_mul]
        have hmul : (n : ℝ) * Ω * (∑ i, (c i)⁻¹) ≤ (∑ i, c i) * ω₀ * (∑ i, (c i)⁻¹) := by
          have : (n : ℝ) * Ω * (∑ i, (c i)⁻¹) = (n : ℝ) ^ 2 * ω₀ := by
            rw [mul_assoc, hbal]; ring
          rw [this]
          nlinarith
        exact le_of_mul_le_mul_right hmul hsp
    refine ⟨hle, fun ⟨i₀, j₀, hij⟩ => ?_⟩
    have hsp : 0 < ∑ i : Fin n, (c i)⁻¹ :=
      Finset.sum_pos (fun i _ => inv_pos.2 (hpos i)) ⟨i₀, mem_univ i₀⟩
    have hstrict : (n : ℝ) ^ 2 < (∑ i, c i) * (∑ i, (c i)⁻¹) := by
      have hid := am_hm_identity c hpos
      have hpos_term : 0 < (c i₀ - c j₀) ^ 2 / (c i₀ * c j₀) :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hij)) (mul_pos (hpos i₀) (hpos j₀))
      have hge_inner : (c i₀ - c j₀) ^ 2 / (c i₀ * c j₀) ≤
          ∑ j : Fin n, (c i₀ - c j) ^ 2 / (c i₀ * c j) :=
        Finset.single_le_sum (f := fun j => (c i₀ - c j) ^ 2 / (c i₀ * c j))
          (fun j _ => div_nonneg (sq_nonneg _) (mul_pos (hpos i₀) (hpos j)).le) (mem_univ j₀)
      have hge_outer : (∑ j : Fin n, (c i₀ - c j) ^ 2 / (c i₀ * c j)) ≤
          ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j) :=
        Finset.single_le_sum (f := fun i => ∑ j : Fin n, (c i - c j) ^ 2 / (c i * c j))
          (fun i _ => Finset.sum_nonneg fun j _ =>
            div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j)).le) (mem_univ i₀)
      linarith
    rw [← Finset.sum_mul]
    have hmul : (n : ℝ) * Ω * (∑ i, (c i)⁻¹) < (∑ i, c i) * ω₀ * (∑ i, (c i)⁻¹) := by
      have : (n : ℝ) * Ω * (∑ i, (c i)⁻¹) = (n : ℝ) ^ 2 * ω₀ := by
        rw [mul_assoc, hbal]; ring
      rw [this]
      nlinarith
    exact lt_of_mul_lt_mul_right hmul hsp.le
  · intro c₁ c₂ ω₀ K₀ hc₁ hc₂
    have hsum_pos : 0 < c₁ + c₂ := by linarith
    have hfreq : ∀ (θ : Fin 2 → ℝ → ℝ) (Ω : ℝ),
        IsKuramotoSol ![c₁, c₂] ω₀ K₀ θ → (∀ i t, HasDerivAt (θ i) Ω t) →
        Ω = 2 * c₁ * c₂ * ω₀ / (c₁ + c₂) := by
      intro θ Ω hsol hder
      have h0 : Ω = c₁ * (ω₀ + K₀ * Real.sin (θ 1 0 - θ 0 0)) := by
        have := (hsol 0 0).unique (hder 0 0)
        simpa [Fin.sum_univ_two] using this.symm
      have h1 : Ω = c₂ * (ω₀ + K₀ * Real.sin (θ 0 0 - θ 1 0)) := by
        have := (hsol 1 0).unique (hder 1 0)
        simpa [Fin.sum_univ_two] using this.symm
      have hsin : Real.sin (θ 0 0 - θ 1 0) = -Real.sin (θ 1 0 - θ 0 0) := by
        rw [← Real.sin_neg, neg_sub]
      rw [hsin] at h1
      have hcomb : Ω * (c₁ + c₂) = 2 * c₁ * c₂ * ω₀ := by nlinarith
      exact (eq_div_iff hsum_pos.ne').2 hcomb
    refine ⟨?_, hfreq⟩
    constructor
    · rintro ⟨θ, Ω, hsol, hder⟩
      have hΩ := hfreq θ Ω hsol hder
      have h0 : Ω = c₁ * (ω₀ + K₀ * Real.sin (θ 1 0 - θ 0 0)) := by
        have := (hsol 0 0).unique (hder 0 0)
        simpa [Fin.sum_univ_two] using this.symm
      have heq : c₁ * K₀ * (c₁ + c₂) * Real.sin (θ 1 0 - θ 0 0) = c₁ * (ω₀ * (c₂ - c₁)) := by
        have h1 : Ω * (c₁ + c₂) = 2 * c₁ * c₂ * ω₀ := (eq_div_iff hsum_pos.ne').1 hΩ
        nlinarith
      have heq2 : K₀ * (c₁ + c₂) * Real.sin (θ 1 0 - θ 0 0) = ω₀ * (c₂ - c₁) := by
        apply mul_left_cancel₀ hc₁.ne'
        linarith
      rw [← heq2, abs_mul, abs_mul, abs_of_pos hsum_pos]
      have hle1 : |Real.sin (θ 1 0 - θ 0 0)| ≤ 1 := Real.abs_sin_le_one _
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg K₀) hsum_pos.le) hle1
    · intro hbd
      let Ω : ℝ := 2 * c₁ * c₂ * ω₀ / (c₁ + c₂)
      by_cases hK : K₀ = 0
      · subst hK
        simp only [abs_zero, zero_mul, abs_nonpos_iff] at hbd
        refine ⟨fun _ t => Ω * t, Ω, fun i t => ?_, fun _ t => ?_⟩
        · have hdiff : ω₀ * (c₂ - c₁) = 0 := hbd
          have h1 : c₁ * ω₀ = Ω := by
            dsimp [Ω]; rw [eq_div_iff hsum_pos.ne']; nlinarith
          have h2 : c₂ * ω₀ = Ω := by
            dsimp [Ω]; rw [eq_div_iff hsum_pos.ne']; nlinarith
          fin_cases i
          · simpa [Fin.sum_univ_two, h1] using (hasDerivAt_id' t).const_mul Ω
          · simpa [Fin.sum_univ_two, h2] using (hasDerivAt_id' t).const_mul Ω
        · simpa using (hasDerivAt_id' t).const_mul Ω
      · let s : ℝ := ω₀ * (c₂ - c₁) / (K₀ * (c₁ + c₂))
        have hs_abs : |s| ≤ 1 := by
          dsimp [s]
          rw [abs_div, abs_mul K₀ (c₁ + c₂), abs_of_pos hsum_pos]
          exact (div_le_one (mul_pos (abs_pos.2 hK) hsum_pos)).2 hbd
        let φ : ℝ := Real.arcsin s
        have hsin_φ : Real.sin φ = s := Real.sin_arcsin (abs_le.1 hs_abs).1 (abs_le.1 hs_abs).2
        let θ : Fin 2 → ℝ → ℝ := ![fun t => Ω * t, fun t => Ω * t + φ]
        refine ⟨θ, Ω, fun i t => ?_, fun i t => ?_⟩
        · fin_cases i
          · have hval : c₁ * (ω₀ + K₀ * Real.sin φ) = Ω := by
              rw [hsin_φ]
              dsimp [Ω, s]
              field_simp [hK, hsum_pos.ne']
              ring
            have hderiv : HasDerivAt (θ 0) Ω t := by
              dsimp [θ]; simpa using (hasDerivAt_id' t).const_mul Ω
            simpa [θ, Fin.sum_univ_two, hval] using hderiv
          · have hval : c₂ * (ω₀ + -(K₀ * Real.sin φ)) = Ω := by
              rw [hsin_φ]
              dsimp [Ω, s]
              field_simp [hK, hsum_pos.ne']
              ring
            have hderiv : HasDerivAt (θ 1) Ω t := by
              dsimp [θ]; simpa using ((hasDerivAt_id' t).const_mul Ω).add_const φ
            have hsub : Ω * t - (Ω * t + φ) = -φ := by ring
            simpa [θ, Fin.sum_univ_two, hsub, Real.sin_neg, mul_neg, hval] using hderiv
        · fin_cases i
          · dsimp [θ]; simpa using (hasDerivAt_id' t).const_mul Ω
          · dsimp [θ]; simpa using ((hasDerivAt_id' t).const_mul Ω).add_const φ

end BioProblems.Proofs.KuramotoConstantRowFreq
