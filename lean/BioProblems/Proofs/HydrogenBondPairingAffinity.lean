import BioProblems.Statements.HydrogenBondPairingAffinity

/-!
# Verified Proofs: Regulation of Protein–Ligand Binding Affinity by Hydrogen-Bond Pairing

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.HydrogenBondPairingAffinity` for Chen et al. (2016),
*Science Advances* 2, e1501240 (`DOI: 10.1126/sciadv.1501240`).
-/

namespace BioProblems.Proofs.HydrogenBondPairingAffinity

open BioProblems.Statements.HydrogenBondPairingAffinity

theorem solution_hbond_pairing_thermodynamics :
    TargetHBondPairingThermodynamics := by
  intro k Hw hk hHw
  have hHw_ne : Hw ≠ 0 := ne_of_gt hHw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D1 D2 A1 A2
    unfold exchangeDeltaG bilinearEnergy
    constructor
    · ring
    · intro hD hA
      have h1 : 0 < D2 - D1 := sub_pos.mpr hD
      have h2 : 0 < A2 - A1 := sub_pos.mpr hA
      have hprod : 0 < k * (D2 - D1) * (A2 - A1) := mul_pos (mul_pos hk h1) h2
      linarith
  · intro Hp Hl
    unfold exchangeDeltaG bilinearEnergy deltaGHB
    ring
  · intro Hp Ha Hb Hc
    unfold deltaGHB deltaGComp
    exact ⟨by ring, by ring, by ring⟩
  · intro Ha Hb hne
    unfold deltaGComp
    have hdiff : Hb - Ha ≠ 0 := sub_ne_zero.mpr hne.symm
    constructor
    · intro h
      have h1 : k * Hw * (Hb - Ha) = 1 * (Hb - Ha) := by linarith
      have h2 : k * Hw = 1 := mul_right_cancel₀ hdiff h1
      field_simp [hHw_ne]
      linarith
    · intro hk_eq
      rw [hk_eq]
      field_simp [hHw_ne]
      ring
  · intro Hp Hl
    unfold deltaGHB
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hHw_ne]; ring
    · field_simp [hHw_ne]; ring
    · field_simp [hHw_ne]; ring
    · have hval : (1 / Hw) * (Hw - 0) * (0 - Hw) = -Hw := by
        field_simp [hHw_ne]; ring
      linarith
  · intro Hp Hl
    unfold deltaGHB
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have hneg : (Hw - Hp) * (Hl - Hw) < 0 := by nlinarith
        rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨by linarith, by linarith⟩
        · left; exact ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hprod : (Hw - Hp) * (Hl - Hw) < 0 :=
            mul_neg_of_neg_of_pos (by linarith) (by linarith)
          nlinarith
        · have hprod : (Hw - Hp) * (Hl - Hw) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          nlinarith
    · rw [mul_eq_zero, mul_eq_zero]
      constructor
      · rintro ((h | h) | h)
        · linarith
        · left; linarith
        · right; linarith
      · rintro (h | h)
        · left; right; linarith
        · right; linarith
    · constructor
      · intro h
        have hpos : 0 < (Hw - Hp) * (Hl - Hw) := by nlinarith
        rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨by linarith, by linarith⟩
        · left; exact ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hprod : 0 < (Hw - Hp) * (Hl - Hw) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          nlinarith
        · have hprod : 0 < (Hw - Hp) * (Hl - Hw) :=
            mul_pos (by linarith) (by linarith)
          nlinarith
  · intro Hp Hl
    unfold deltaGHB
    constructor
    · have hsub : HasDerivAt (fun x : ℝ => x - Hw) 1 Hl := (hasDerivAt_id Hl).sub_const Hw
      have hmul := hsub.const_mul (k * (Hw - Hp))
      simpa [mul_one] using hmul
    · ring
  · intro Hp Ha Hb hlt
    unfold deltaGComp
    have hba : 0 < Hb - Ha := sub_pos.mpr hlt
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; nlinarith [mul_pos hk hba]
      · intro h
        have h1 : k * (Hw - Hp) < 0 := mul_neg_of_pos_of_neg hk (by linarith)
        exact mul_neg_of_neg_of_pos h1 hba
    · rw [mul_eq_zero, mul_eq_zero]
      constructor
      · rintro ((h | h) | h) <;> linarith
      · intro h; left; right; linarith
    · constructor
      · intro h; nlinarith [mul_pos hk hba]
      · intro h
        have h1 : 0 < k * (Hw - Hp) := mul_pos hk (by linarith)
        exact mul_pos h1 hba
  · intro δ hδ
    unfold deltaGHB
    have hsq : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have hkδ : 0 < k * δ ^ 2 := mul_pos hk hsq
    refine ⟨by ring, ?_, by ring, ?_⟩ <;> nlinarith

private lemma monovary_of_monotone {n : ℕ} {D A : Fin n → ℝ}
    (hD : Monotone D) (hA : Monotone A) : Monovary D A := by
  intro i j hij
  have hle : i ≤ j := by
    by_contra hlt
    have hji : j ≤ i := le_of_not_ge hlt
    exact not_lt_of_ge (hA hji) hij
  exact hD hle

private lemma strictMono_fin_ge {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) :
    ∀ m : ℕ, ∀ j : Fin n, j.val = m → j.val ≤ (f j).val := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [hj]
    exact Nat.zero_le _
  | succ m ih =>
    intro j hj
    have hm_lt : m < n := by omega
    let prev : Fin n := ⟨m, hm_lt⟩
    have hprev_val : prev.val = m := rfl
    have hprev_lt : prev < j := by
      change prev.val < j.val
      omega
    have h1 : prev.val ≤ (f prev).val := ih prev rfl
    have h2 : (f prev).val < (f j).val := hf hprev_lt
    omega

private lemma strictMono_perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hmono : StrictMono σ) : σ = 1 := by
  have hsymm_mono : StrictMono σ.symm := by
    intro a b hab
    by_contra hba
    have hle_ab : σ.symm b ≤ σ.symm a := le_of_not_gt hba
    have h := hmono.monotone hle_ab
    simp only [Equiv.apply_symm_apply] at h
    exact not_lt_of_ge h hab
  ext i
  change (σ i).val = i.val
  have hge : i.val ≤ (σ i).val := strictMono_fin_ge σ hmono i.val i rfl
  have hle : (σ i).val ≤ i.val := by
    have h := strictMono_fin_ge σ.symm hsymm_mono (σ i).val (σ i) rfl
    simpa only [Equiv.symm_apply_apply] using h
  exact le_antisymm hle hge

theorem solution_multi_site_assortative_pairing :
    TargetMultiSiteAssortativePairing := by
  intro n k D A σ hk
  refine ⟨?_, ?_⟩
  · intro hD hA
    have hmv : Monovary D A := monovary_of_monotone hD hA
    have hrearr : ∑ i : Fin n, D i * A (σ i) ≤ ∑ i : Fin n, D i * A i :=
      hmv.sum_mul_comp_perm_le_sum_mul
    have hL : ∑ i : Fin n, bilinearEnergy k (D i) (A i) =
        -k * ∑ i : Fin n, D i * A i := by
      unfold bilinearEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i : Fin n, bilinearEnergy k (D i) (A (σ i)) =
        -k * ∑ i : Fin n, D i * A (σ i) := by
      unfold bilinearEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR]
    nlinarith
  · intro hD hA hne
    have hmv : Monovary D A := monovary_of_monotone hD.monotone hA.monotone
    have hnot : ¬ Monovary D (A ∘ σ) := by
      intro hmv'
      have hσ_mono : StrictMono σ := by
        intro i j hij
        by_contra hnot_lt
        have hle : σ j ≤ σ i := le_of_not_gt hnot_lt
        have hlt : σ j < σ i := lt_of_le_of_ne hle (fun heq => ne_of_lt hij (σ.injective heq).symm)
        have hAlt : (A ∘ σ) j < (A ∘ σ) i := hA hlt
        have hDle : D j ≤ D i := hmv' hAlt
        exact not_lt_of_ge hDle (hD hij)
      exact hne (strictMono_perm_eq_one σ hσ_mono)
    have hstrict : ∑ i : Fin n, D i * A (σ i) < ∑ i : Fin n, D i * A i :=
      hmv.sum_mul_comp_perm_lt_sum_mul_iff.mpr hnot
    have hL : ∑ i : Fin n, bilinearEnergy k (D i) (A i) =
        -k * ∑ i : Fin n, D i * A i := by
      unfold bilinearEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i : Fin n, bilinearEnergy k (D i) (A (σ i)) =
        -k * ∑ i : Fin n, D i * A (σ i) := by
      unfold bilinearEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR]
    nlinarith

theorem solution_partition_inversion_and_hammett_qsar :
    TargetPartitionInversionAndHammettQSAR := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s j E EM hj
    have hsplit : ∑ i ∈ s, E i = E j + ∑ i ∈ s.erase j, E i :=
      (Finset.add_sum_erase s E hj).symm
    constructor <;> intro h <;> linarith
  · intro E_O E_H f_O f_H E_OH E_OH_oct hfO hM8 hM7
    constructor
    · rw [hM8, hM7]
      field_simp [hfO]
      ring
    · intro hne
      have hdiff : f_O - f_H ≠ 0 := sub_ne_zero.mpr hne
      constructor
      · rw [hM8, hM7]
        field_simp [hdiff]
        ring
      · rw [hM8, hM7]
        field_simp [hdiff]
        ring
  · intro E_O E_H f t
    exact ⟨by ring, by ring⟩
  · intro k Hw Hp E0 rho sigma
    unfold deltaGHB hammettCap
    constructor
    · ring
    · have hlin : HasDerivAt (fun s : ℝ => E0 + rho * s - Hw) (rho * 1) sigma :=
        (((hasDerivAt_id sigma).const_mul rho).const_add E0).sub_const Hw
      have hmul := hlin.const_mul (k * (Hw - Hp))
      have hder : k * (Hw - Hp) * (rho * 1) = k * rho * (Hw - Hp) := by ring
      simpa only [hder] using hmul

theorem solution_experimental_benchmarks_validation :
    TargetExperimentalBenchmarksValidation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    unfold deltaGComp deltaGHB
    norm_num
  · intro k H_enz H_W2 H_GS H_TS hEnz _hW2
    unfold deltaGComp
    have hne : H_enz ≠ 0 := ne_of_gt hEnz
    field_simp [hne]
    ring
  · intro dG_enz hlt
    constructor
    · linarith
    · norm_num
  · norm_num

end BioProblems.Proofs.HydrogenBondPairingAffinity
