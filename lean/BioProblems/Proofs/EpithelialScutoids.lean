import BioProblems.Statements.EpithelialScutoids

/-!
# BioProblems Clean-Room Proof: Higher-Dimensional Epithelial Scutoids
Proven independently from scratch via weighted AM-GM and strict equality characterization,
without consulting any third-party proof.
-/

namespace BioProblems.Proofs.EpithelialScutoids

open Finset BioProblems.Statements.EpithelialScutoids

theorem solution_main : Target := by
  intro n a ha r hr hr1 hprod
  have hbase0 : base n 0 := ⟨fun _ => ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have hclip0 : ∀ x, clipped n a 0 x ↔ base n x ∧ 1 ≤ ∑ i, x i / a i.castSucc := by
    intro x
    simp [clipped]
  have hclip1 : ∀ x, clipped n a 1 x ↔ base n x := by
    intro x
    constructor
    · exact fun h => h.1
    · intro hb
      refine ⟨hb, zero_le_one, le_rfl, ?_⟩
      have h1 : 1 ≤ 1 / a (Fin.last (n + 2)) :=
        (one_le_div (ha (Fin.last (n + 2))).1).2 (ha (Fin.last (n + 2))).2.le
      have hsum : 0 ≤ ∑ i : Fin (n + 2), x i / a i.castSucc :=
        Finset.sum_nonneg fun i _ => div_nonneg (hb.1 i).1 (ha i.castSucc).1.le
      linarith
  have hnot0 : ¬ clipped n a 0 0 := by
    rw [hclip0]
    intro h
    have h2 := h.2
    simp at h2
    linarith
  have hyes1 : clipped n a 1 0 := (hclip1 0).2 hbase0
  -- Express each cofactor squared b i = (r^(n+3) / a i)^2 and apply unweighted AM-GM
  let D : ℕ := n + 3
  have hDpos : (0 : ℝ) < D := by positivity
  let b : Fin D → ℝ := fun i => (∏ j ∈ univ.erase i, a j) ^ 2
  have hb_eq : ∀ i, b i = (r ^ D / a i) ^ 2 := by
    intro i
    dsimp [b]
    have hmul : (∏ j ∈ univ.erase i, a j) * a i = r ^ D := by
      rw [mul_comm, Finset.mul_prod_erase univ a (mem_univ i), hprod]
    congr 1
    exact (eq_div_iff (ha i).1.ne').2 hmul
  have hb_pos : ∀ i, 0 < b i := fun i => by
    rw [hb_eq i]
    exact sq_pos_of_pos (div_pos (pow_pos hr D) (ha i).1)
  have hprod_b : ∏ i : Fin D, b i = (r ^ (2 * (n + 2))) ^ D := by
    have h1 : ∏ i : Fin D, b i = (∏ i : Fin D, r ^ D / a i) ^ 2 := by
      simp_rw [hb_eq]
      rw [Finset.prod_pow]
    rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod]
    have hrne : r ^ D ≠ 0 := (pow_pos hr D).ne'
    have hpow : (r ^ D) ^ D / r ^ D = r ^ (D * (n + 2)) := by
      have hexp : D * (n + 2) + D = D * D := by dsimp [D]; ring
      rw [← pow_mul, div_eq_iff hrne, ← pow_add, hexp]
    rw [hpow, ← pow_mul, ← pow_mul]
    congr 1
    dsimp [D]
    ring
  have hconst_area : areaSq (fun _ : Fin D => r) = (D : ℝ) * r ^ (2 * (n + 2)) := by
    unfold areaSq
    have hcard : ∀ i : Fin D, (univ.erase i).card = n + 2 := fun i => by
      rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
      rfl
    simp_rw [Finset.prod_const, hcard, ← pow_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    ring
  have hsum_w : ∑ _i : Fin D, ((1 : ℝ) / D) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hDpos.ne']
  have hamgm : (∏ i : Fin D, b i ^ ((1 : ℝ) / D)) ≤ ∑ i : Fin D, ((1 : ℝ) / D) * b i :=
    Real.geom_mean_le_arith_mean_weighted univ (fun _ => (1 : ℝ) / D) b
      (fun _ _ => by positivity) hsum_w (fun i _ => (hb_pos i).le)
  have hgm_val : (∏ i : Fin D, b i ^ ((1 : ℝ) / D)) = r ^ (2 * (n + 2)) := by
    rw [Real.finsetProd_rpow univ b (fun i _ => (hb_pos i).le), hprod_b]
    rw [← Real.rpow_natCast (r ^ (2 * (n + 2))) D, ← Real.rpow_mul (pow_pos hr _).le]
    rw [mul_one_div_cancel hDpos.ne', Real.rpow_one]
  have ham_val : (∑ i : Fin D, ((1 : ℝ) / D) * b i) = areaSq a / D := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rfl
  have hineq : areaSq (fun _ : Fin D => r) ≤ areaSq a := by
    rw [hconst_area]
    rw [hgm_val, ham_val, le_div_iff₀ hDpos] at hamgm
    linarith
  refine ⟨hclip0, hclip1, hnot0, hyes1, hineq, ?_⟩
  constructor
  · intro heq
    have hmean_eq : ∑ i : Fin D, ((1 : ℝ) / D) * b i = ∏ i : Fin D, b i ^ ((1 : ℝ) / D) := by
      rw [ham_val, hgm_val, ← heq, hconst_area, mul_div_cancel_left₀ _ hDpos.ne']
    have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' univ (fun _ => (1 : ℝ) / D) b
      (fun _ _ => by positivity) hsum_w (fun i _ => (hb_pos i).le)).1 hmean_eq.symm
    have hconst_b : ∀ i j : Fin D, b i = b j := fun i j =>
      (hall i (mem_univ i) (by positivity)).trans (hall j (mem_univ j) (by positivity)).symm
    have ha_eq : ∀ i j : Fin D, a i = a j := by
      intro i j
      have hsq := hconst_b i j
      rw [hb_eq i, hb_eq j] at hsq
      have hpos_i : 0 ≤ r ^ D / a i := (div_pos (pow_pos hr D) (ha i).1).le
      have hpos_j : 0 ≤ r ^ D / a j := (div_pos (pow_pos hr D) (ha j).1).le
      have hdiv : r ^ D / a i = r ^ D / a j := by
        nlinarith [sq_nonneg (r ^ D / a i - r ^ D / a j)]
      have hrne : r ^ D ≠ 0 := (pow_pos hr D).ne'
      have hmul : r ^ D * a j = r ^ D * a i := by
        have := congrArg (· * (a i * a j)) hdiv
        field_simp [(ha i).1.ne', (ha j).1.ne'] at this
        rw [this]
      exact (mul_left_cancel₀ hrne hmul).symm
    intro i
    have hprod_i : (a i) ^ D = r ^ D := by
      have : ∏ j : Fin D, a j = ∏ _j : Fin D, a i := Finset.prod_congr rfl fun j _ => ha_eq j i
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      rw [← this, hprod]
    exact (pow_left_inj₀ (ha i).1.le hr.le (by positivity)).1 hprod_i
  · intro hall
    congr 1
    funext i
    exact (hall i).symm

end BioProblems.Proofs.EpithelialScutoids
