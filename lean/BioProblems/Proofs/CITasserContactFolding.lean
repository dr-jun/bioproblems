import BioProblems.Statements.CITasserContactFolding

/-!
# Verified Proofs for C-I-TASSER Deep-Learning Contact-Guided Protein Folding

Machine-checked Lean 4 proofs for Zheng, Zhang, Li, Pearce, Bell & Zhang (2021),
*Cell Reports Methods* 1(3):100014 (`PMC8336924`):
1. Local Cα orthonormal frame triad (`solution_local_ca_frame_orthonormality`).
2. C¹ smooth sinusoidal contact restraint potential (`solution_contact_potential_smoothness`).
3. REMC geometric temperature ladder & TM-score vs RMSD Jensen bound (`solution_remc_ladder_and_tmscore_jensen`).
-/

namespace BioProblems.Proofs.CITasserContactFolding

open BioProblems.Statements.CITasserContactFolding

private lemma normSq3_normalize (w : Fin 3 → ℝ) (hw : 0 < normSq3 w) :
    normSq3 (normalize3 w) = 1 := by
  unfold normalize3 smul3 normSq3 dot3 at *
  have hsq : Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) ^ 2 =
      w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := Real.sq_sqrt (le_of_lt hw)
  have hne : Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hw)
  have hrew :
      (1 / Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * w 0) *
        (1 / Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * w 0) +
      (1 / Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * w 1) *
        (1 / Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * w 1) +
      (1 / Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * w 2) *
        (1 / Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * w 2) =
      (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) /
        Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) ^ 2 := by ring
  rw [hrew, hsq, div_self (ne_of_gt hw)]

private lemma dot3_smul (a b : ℝ) (x y : Fin 3 → ℝ) :
    dot3 (smul3 a x) (smul3 b y) = a * b * dot3 x y := by
  unfold dot3 smul3
  ring

theorem solution_local_ca_frame_orthonormality : TargetLocalCAFrameOrthonormality := by
  intro u v hu hv hadd hsub hcr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normSq3 dot3 at *
    linarith
  · exact normSq3_normalize _ hadd
  · exact normSq3_normalize _ hcr
  · exact normSq3_normalize _ hsub
  · unfold localEx localEz normalize3
    rw [dot3_smul]
    have hperp : dot3 (fun k => u k + v k) (fun k => u k - v k) = 0 := by
      unfold normSq3 dot3 at *
      linarith
    rw [hperp, mul_zero]
  · unfold localEx localEy normalize3
    rw [dot3_smul]
    have hperp : dot3 (fun k => u k + v k) (cross3 u v) = 0 := by
      unfold dot3 cross3
      ring
    rw [hperp, mul_zero]
  · unfold localEy localEz normalize3
    rw [dot3_smul]
    have hperp : dot3 (cross3 u v) (fun k => u k - v k) = 0 := by
      unfold dot3 cross3
      ring
    rw [hperp, mul_zero]

private lemma sin_affine_deriv (a b x : ℝ) :
    HasDerivAt (fun d => Real.sin ((d - a) / b * Real.pi))
      (Real.cos ((x - a) / b * Real.pi) * (Real.pi / b)) x := by
  have h1 : HasDerivAt (fun d => (d - a) / b * Real.pi) (Real.pi / b) x := by
    have ha : HasDerivAt (fun d : ℝ => d - a) 1 x := (hasDerivAt_id x).sub_const a
    have hb : HasDerivAt (fun d : ℝ => (d - a) / b) (1 / b) x := ha.div_const b
    have hc : HasDerivAt (fun d : ℝ => (d - a) / b * Real.pi) (1 / b * Real.pi) x :=
      hb.mul_const Real.pi
    have hval : 1 / b * Real.pi = Real.pi / b := by ring
    rwa [hval] at hc
  exact (Real.hasDerivAt_sin ((x - a) / b * Real.pi)).comp x h1

theorem solution_contact_potential_smoothness : TargetContactPotentialSmoothness := by
  intro U dCut D dMax hU h12 h23
  have h12_pos : 0 < D - dCut := by linarith
  have h23_pos : 0 < dMax - D := by linarith
  have h12_ne : D - dCut ≠ 0 := ne_of_gt h12_pos
  have h23_ne : dMax - D ≠ 0 := ne_of_gt h23_pos
  have hf1_bounds : ∀ d : ℝ, dCut ≤ d → d ≤ D →
      -U ≤ -(U / 2) * (1 - Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi)) ∧
      -(U / 2) * (1 - Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi)) ≤ 0 := by
    intro d _ _
    have hs1 : -1 ≤ Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi) := Real.neg_one_le_sin _
    have hs2 : Real.sin ((d - (dCut + D) / 2) / (D - dCut) * Real.pi) ≤ 1 := Real.sin_le_one _
    constructor <;> nlinarith
  have hf2_bounds : ∀ d : ℝ, D ≤ d → d ≤ dMax →
      0 ≤ (U / 2) * (1 + Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi)) ∧
      (U / 2) * (1 + Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi)) ≤ U := by
    intro d _ _
    have hs1 : -1 ≤ Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi) := Real.neg_one_le_sin _
    have hs2 : Real.sin ((d - (D + dMax) / 2) / (dMax - D) * Real.pi) ≤ 1 := Real.sin_le_one _
    constructor <;> nlinarith
  have harg1_left : (dCut - (dCut + D) / 2) / (D - dCut) * Real.pi = -(Real.pi / 2) := by
    field_simp [h12_ne]; ring
  have harg1_right : (D - (dCut + D) / 2) / (D - dCut) * Real.pi = Real.pi / 2 := by
    field_simp [h12_ne]; ring
  have harg2_left : (D - (D + dMax) / 2) / (dMax - D) * Real.pi = -(Real.pi / 2) := by
    field_simp [h23_ne]; ring
  have harg2_right : (dMax - (D + dMax) / 2) / (dMax - D) * Real.pi = Real.pi / 2 := by
    field_simp [h23_ne]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    unfold contactEnergy
    split_ifs with ha hb hc
    · exact ⟨le_refl _, by linarith⟩
    · have hbnd := hf1_bounds d (le_of_not_gt ha) (le_of_lt hb)
      exact ⟨hbnd.1, by linarith⟩
    · have hbnd := hf2_bounds d (le_of_not_gt hb) (le_of_lt hc)
      exact ⟨by linarith, hbnd.2⟩
    · exact ⟨by linarith, le_refl _⟩
  · unfold contactEnergy
    rw [if_neg (lt_irrefl dCut), if_pos h12, harg1_left, Real.sin_neg, Real.sin_pi_div_two]
    ring
  · unfold contactEnergy
    rw [if_neg (by linarith), if_neg (lt_irrefl D), if_pos h23,
      harg2_left, Real.sin_neg, Real.sin_pi_div_two]
    ring
  · unfold contactEnergy
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (lt_irrefl dMax)]
  · intro d1 d2 hd
    have hsin1_mono : ∀ x y : ℝ, dCut ≤ x → x ≤ y → y ≤ D →
        -(U / 2) * (1 - Real.sin ((x - (dCut + D) / 2) / (D - dCut) * Real.pi)) ≤
        -(U / 2) * (1 - Real.sin ((y - (dCut + D) / 2) / (D - dCut) * Real.pi)) := by
      intro x y hx hxy hy
      have hax : -(Real.pi / 2) ≤ (x - (dCut + D) / 2) / (D - dCut) * Real.pi := by
        rw [← harg1_left]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt h12_pos)) (le_of_lt Real.pi_pos)
      have hay : (y - (dCut + D) / 2) / (D - dCut) * Real.pi ≤ Real.pi / 2 := by
        rw [← harg1_right]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt h12_pos)) (le_of_lt Real.pi_pos)
      have hle : (x - (dCut + D) / 2) / (D - dCut) * Real.pi ≤
          (y - (dCut + D) / 2) / (D - dCut) * Real.pi :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt h12_pos)) (le_of_lt Real.pi_pos)
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hax hay hle
      nlinarith
    have hsin2_mono : ∀ x y : ℝ, D ≤ x → x ≤ y → y ≤ dMax →
        (U / 2) * (1 + Real.sin ((x - (D + dMax) / 2) / (dMax - D) * Real.pi)) ≤
        (U / 2) * (1 + Real.sin ((y - (D + dMax) / 2) / (dMax - D) * Real.pi)) := by
      intro x y hx hxy hy
      have hax : -(Real.pi / 2) ≤ (x - (D + dMax) / 2) / (dMax - D) * Real.pi := by
        rw [← harg2_left]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt h23_pos)) (le_of_lt Real.pi_pos)
      have hay : (y - (D + dMax) / 2) / (dMax - D) * Real.pi ≤ Real.pi / 2 := by
        rw [← harg2_right]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt h23_pos)) (le_of_lt Real.pi_pos)
      have hle : (x - (D + dMax) / 2) / (dMax - D) * Real.pi ≤
          (y - (D + dMax) / 2) / (dMax - D) * Real.pi :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt h23_pos)) (le_of_lt Real.pi_pos)
      have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hax hay hle
      nlinarith
    unfold contactEnergy
    by_cases h1a : d1 < dCut
    · rw [if_pos h1a]
      by_cases h2a : d2 < dCut
      · rw [if_pos h2a]
      · rw [if_neg h2a]
        by_cases h2b : d2 < D
        · rw [if_pos h2b]; exact (hf1_bounds d2 (le_of_not_gt h2a) (le_of_lt h2b)).1
        · rw [if_neg h2b]
          by_cases h2c : d2 < dMax
          · rw [if_pos h2c]; have := (hf2_bounds d2 (le_of_not_gt h2b) (le_of_lt h2c)).1; linarith
          · rw [if_neg h2c]; linarith
    · rw [if_neg h1a]
      have h2a : ¬ (d2 < dCut) := by linarith
      rw [if_neg h2a]
      by_cases h1b : d1 < D
      · rw [if_pos h1b]
        by_cases h2b : d2 < D
        · rw [if_pos h2b]; exact hsin1_mono d1 d2 (le_of_not_gt h1a) hd (le_of_lt h2b)
        · rw [if_neg h2b]
          have hA := (hf1_bounds d1 (le_of_not_gt h1a) (le_of_lt h1b)).2
          by_cases h2c : d2 < dMax
          · rw [if_pos h2c]; have hB := (hf2_bounds d2 (le_of_not_gt h2b) (le_of_lt h2c)).1; linarith
          · rw [if_neg h2c]; linarith
      · rw [if_neg h1b]
        have h2b : ¬ (d2 < D) := by linarith
        rw [if_neg h2b]
        by_cases h1c : d1 < dMax
        · rw [if_pos h1c]
          by_cases h2c : d2 < dMax
          · rw [if_pos h2c]; exact hsin2_mono d1 d2 (le_of_not_gt h1b) hd (le_of_lt h2c)
          · rw [if_neg h2c]; exact (hf2_bounds d1 (le_of_not_gt h1b) (le_of_lt h1c)).2
        · rw [if_neg h1c, if_neg (by linarith)]
  · have hs := sin_affine_deriv ((dCut + D) / 2) (D - dCut) dCut
    have hall := ((hasDerivAt_const dCut (1 : ℝ)).sub hs).const_mul (-(U / 2))
    rw [harg1_left, Real.cos_neg, Real.cos_pi_div_two] at hall
    simpa using hall
  · have hs := sin_affine_deriv ((dCut + D) / 2) (D - dCut) D
    have hall := ((hasDerivAt_const D (1 : ℝ)).sub hs).const_mul (-(U / 2))
    rw [harg1_right, Real.cos_pi_div_two] at hall
    simpa using hall
  · have hs := sin_affine_deriv ((D + dMax) / 2) (dMax - D) D
    have hall := ((hasDerivAt_const D (1 : ℝ)).add hs).const_mul (U / 2)
    rw [harg2_left, Real.cos_neg, Real.cos_pi_div_two] at hall
    simpa using hall
  · have hs := sin_affine_deriv ((D + dMax) / 2) (dMax - D) dMax
    have hall := ((hasDerivAt_const dMax (1 : ℝ)).add hs).const_mul (U / 2)
    rw [harg2_right, Real.cos_pi_div_two] at hall
    simpa using hall

theorem solution_remc_ladder_and_tmscore_jensen : TargetREMCLadderAndTMScoreJensen := by
  constructor
  · intro tMin tMax N htMin hlt hN
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hN1_pos
    have hrat_gt1 : 1 < tMax / tMin := (one_lt_div htMin).mpr hlt
    have hrat_pos : 0 < tMax / tMin := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold remcTemp
      simp
    · unfold remcTemp
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcast, div_self hN1_ne, Real.rpow_one]
      field_simp [ne_of_gt htMin]
    · intro i _
      unfold remcTemp
      have hexp_lt : (i : ℝ) / ((N : ℝ) - 1) < ((i + 1 : ℕ) : ℝ) / ((N : ℝ) - 1) := by
        apply div_lt_div_of_pos_right _ hN1_pos
        push_cast
        linarith
      constructor
      · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hrat_gt1 hexp_lt) htMin
      · have hsplit : ((i + 1 : ℕ) : ℝ) / ((N : ℝ) - 1) =
            (i : ℝ) / ((N : ℝ) - 1) + 1 / ((N : ℝ) - 1) := by
          push_cast
          ring
        rw [hsplit, Real.rpow_add hrat_pos]
        have hpos_den : 0 < tMin * (tMax / tMin) ^ ((i : ℝ) / ((N : ℝ) - 1)) :=
          mul_pos htMin (Real.rpow_pos_of_pos hrat_pos _)
        have hne_den : tMin * (tMax / tMin) ^ ((i : ℝ) / ((N : ℝ) - 1)) ≠ 0 := ne_of_gt hpos_den
        field_simp [hne_den]
  · intro m L d0 d hm hmL hd0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hL_pos : 0 < L := lt_of_lt_of_le hm_pos hmL
    have hd0_sq : 0 < d0 ^ 2 := sq_pos_of_pos hd0
    have hterm_pos : ∀ i : Fin m, 0 < 1 / (1 + (d i / d0) ^ 2) := by
      intro i
      exact div_pos one_pos (by positivity)
    have hterm_le1 : ∀ i : Fin m, 1 / (1 + (d i / d0) ^ 2) ≤ 1 := by
      intro i
      have hge : 1 ≤ 1 + (d i / d0) ^ 2 := by nlinarith [sq_nonneg (d i / d0)]
      exact (div_le_one (by linarith)).mpr hge
    have hsum_pos : 0 < ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2) := by
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
        exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact Finset.sum_pos (fun i _ => hterm_pos i) hne
    have hsum_lem : ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2) ≤ (m : ℝ) := by
      calc ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hterm_le1 i)
        _ = (m : ℝ) := by simp
    have htm_le_mL : tmScore L d0 d ≤ (m : ℝ) / L := by
      unfold tmScore
      have h := mul_le_mul_of_nonneg_left hsum_lem (le_of_lt (div_pos one_pos hL_pos))
      have hrew : 1 / L * (m : ℝ) = (m : ℝ) / L := by ring
      linarith
    have hmL_le1 : (m : ℝ) / L ≤ 1 := (div_le_one hL_pos).mpr hmL
    -- Exact algebraic Cauchy-Schwarz / Jensen proof for convex f(u) = 1 / (1 + u) on u ≥ 0:
    -- (∑_i 1/(1 + u_i)) * (∑_i (1 + u_i)) ≥ m²
    have hjensen : ((m : ℝ) / L) / (1 + rmsdSq d / d0 ^ 2) ≤ tmScore L d0 d := by
      let a : Fin m → ℝ := fun i => 1 / Real.sqrt (1 + (d i / d0) ^ 2)
      let b : Fin m → ℝ := fun i => Real.sqrt (1 + (d i / d0) ^ 2)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) a b
      have hab : ∑ i : Fin m, a i * b i = (m : ℝ) := by
        have h1 : ∀ i : Fin m, a i * b i = 1 := by
          intro i
          dsimp only [a, b]
          have hp : 0 < 1 + (d i / d0) ^ 2 := by positivity
          exact one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr hp))
        simp [h1]
      have ha2 : ∑ i : Fin m, a i ^ 2 = ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [a]
        have hp : 0 ≤ 1 + (d i / d0) ^ 2 := by positivity
        rw [div_pow, one_pow, Real.sq_sqrt hp]
      have hb2 : ∑ i : Fin m, b i ^ 2 = (m : ℝ) * (1 + rmsdSq d / d0 ^ 2) := by
        have h1 : ∑ i : Fin m, b i ^ 2 = ∑ i : Fin m, (1 + (d i / d0) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp only [b]
          exact Real.sq_sqrt (by positivity)
        rw [h1, Finset.sum_add_distrib]
        unfold rmsdSq
        have h2 : ∑ i : Fin m, (d i / d0) ^ 2 = (∑ i : Fin m, (d i) ^ 2) / d0 ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [div_pow]
        rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [ne_of_gt hm_pos, ne_of_gt hd0_sq]
      rw [hab, ha2, hb2] at hcs
      have hden_pos : 0 < 1 + rmsdSq d / d0 ^ 2 := by
        unfold rmsdSq
        have : 0 ≤ ∑ i : Fin m, (d i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        positivity
      have hmain : (m : ℝ) / (1 + rmsdSq d / d0 ^ 2) ≤ ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2) := by
        rw [div_le_iff₀ hden_pos]
        have hprod : (m : ℝ) ^ 2 ≤ (∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2)) *
            ((m : ℝ) * (1 + rmsdSq d / d0 ^ 2)) := hcs
        nlinarith
      unfold tmScore
      have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt (div_pos one_pos hL_pos))
      have hlhs : ((m : ℝ) / L) / (1 + rmsdSq d / d0 ^ 2) =
          (1 / L) * ((m : ℝ) / (1 + rmsdSq d / d0 ^ 2)) := by ring
      linarith
    refine ⟨?_, htm_le_mL, le_trans htm_le_mL hmL_le1, hjensen, ?_⟩
    · unfold tmScore
      exact mul_pos (div_pos one_pos hL_pos) hsum_pos
    · constructor
      · intro htm1
        have hmL_eq : (m : ℝ) = L := by
          have hge1 : 1 ≤ (m : ℝ) / L := by linarith
          have heq1 : (m : ℝ) / L = 1 := le_antisymm hmL_le1 hge1
          exact (div_eq_one_iff_eq (ne_of_gt hL_pos)).mp heq1
        refine ⟨hmL_eq, ?_⟩
        have hsum_eq : ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2) = (m : ℝ) := by
          unfold tmScore at htm1
          rw [← hmL_eq] at htm1
          have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          have hmul : (m : ℝ) * ((1 / (m : ℝ)) * ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2)) = (m : ℝ) * 1 :=
            congrArg (fun x => (m : ℝ) * x) htm1
          have hcancel : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hne
          rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
          exact hmul
        have hsum_zero : ∑ i : Fin m, (1 - 1 / (1 + (d i / d0) ^ 2)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, hsum_eq, sub_self]
        intro i
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ 1 - 1 / (1 + (d j / d0) ^ 2) :=
          fun j _ => sub_nonneg.mpr (hterm_le1 j)
        have hi0 : 1 - 1 / (1 + (d i / d0) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
        have hfrac1 : 1 / (1 + (d i / d0) ^ 2) = 1 := by linarith
        have hden1 : 1 + (d i / d0) ^ 2 = 1 := ((div_eq_one_iff_eq (by positivity)).mp hfrac1).symm
        have hsq0 : (d i / d0) ^ 2 = 0 := by linarith
        have hdiv0 : d i / d0 = 0 := sq_eq_zero_iff.mp hsq0
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hd0)
      · rintro ⟨hmL_eq, hd0_all⟩
        unfold tmScore
        have hsum_m : ∑ i : Fin m, 1 / (1 + (d i / d0) ^ 2) = (m : ℝ) := by
          simp [hd0_all]
        rw [hsum_m, hmL_eq]
        field_simp [ne_of_gt hL_pos]

end BioProblems.Proofs.CITasserContactFolding
