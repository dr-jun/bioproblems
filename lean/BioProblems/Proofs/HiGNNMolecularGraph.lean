import BioProblems.Statements.HiGNNMolecularGraph

/-!
# Verified Proofs for HiGNN: Hierarchical Informative Graph Neural Network

Machine-checked Lean 4 proofs for Zhu W, Zhang Y, Zhao D, Xu J & Wang L (2023),
*Journal of Chemical Information and Modeling*, DOI `10.1021/acs.jcim.2c01099` (`PMID:36519623`):
1. Interactive message passing (NTNConv, Eqs. 4–6), linear redundancy & Eq. (7) gating
   erratum counterexamples + corrected sigmoid-gated update
   (`solution_interactive_message_passing_and_gate_erratum`).
2. Feature-wise attention (Eqs. 10–11) & dual-path softmax inter-attention (Eq. 12)
   (`solution_feature_wise_and_inter_attention`).
3. Dual-view atom/fragment readout invariance (Eqs. 8, 12–13), molecule–fragment cosine
   similarity bounds (Fig. 4), and strict convexity of HiGNN regression/classification losses
   (`solution_dual_view_readout_and_convex_losses`).
-/

namespace BioProblems.Proofs.HiGNNMolecularGraph

open BioProblems.Statements.HiGNNMolecularGraph

private lemma tanh_bounds (x : ℝ) : -1 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hexp1 : 0 < Real.exp x := Real.exp_pos x
  have hexp2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hlt1 : -Real.cosh x < Real.sinh x := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hlt2 : Real.sinh x < Real.cosh x := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  constructor
  · rw [lt_div_iff₀ hcosh]
    linarith
  · rw [div_lt_iff₀ hcosh]
    linarith

private lemma sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  exact inv_pos.mpr (by linarith [Real.exp_pos (-z)])

private lemma sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  have h1 : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_lt_one_of_one_lt₀ h1

private lemma sigmoid_neg (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by
  unfold sigmoid
  have he : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hden1 : 1 + Real.exp (-z) ≠ 0 := by linarith
  have hrew : Real.exp (- -z) = (Real.exp (-z))⁻¹ := by
    rw [neg_neg, Real.exp_neg, inv_inv]
  rw [hrew]
  have hden2 : 1 + (Real.exp (-z))⁻¹ ≠ 0 := by
    have : 0 < (Real.exp (-z))⁻¹ := inv_pos.mpr he
    linarith
  have hene : Real.exp (-z) ≠ 0 := ne_of_gt he
  field_simp [hden1, hden2, hene]
  ring

private lemma sigmoid_zero : sigmoid 0 = 1 / 2 := by
  unfold sigmoid
  norm_num

private lemma hasDerivAt_sigmoid (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  have hden_pos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have hden_ne : 1 + Real.exp (-z) ≠ 0 := ne_of_gt hden_pos
  have h1 : HasDerivAt (fun u : ℝ => -u) (-1) z := (hasDerivAt_id z).neg
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-z) * (-1)) z := h1.exp
  have h3 : HasDerivAt (fun u : ℝ => 1 + Real.exp (-u)) (Real.exp (-z) * (-1)) z :=
    h2.const_add 1
  have h4 : HasDerivAt (fun u : ℝ => (1 + Real.exp (-u))⁻¹)
      (-(Real.exp (-z) * (-1)) / (1 + Real.exp (-z)) ^ 2) z := h3.inv hden_ne
  have heq : -(Real.exp (-z) * (-1)) / (1 + Real.exp (-z)) ^ 2 =
      sigmoid z * (1 - sigmoid z) := by
    unfold sigmoid
    field_simp [hden_ne]
    ring
  rw [heq] at h4
  exact h4

private lemma sigmoid_strictMono : StrictMono sigmoid := by
  intro a b hab
  unfold sigmoid
  have h1 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  have hpos : 0 < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  exact inv_strictAnti₀ hpos (by linarith)

private lemma softmax_denom_pos {t : ℕ} (e : Fin (t + 1) → ℝ) :
    0 < ∑ u : Fin (t + 1), Real.exp (e u) :=
  Finset.sum_pos (fun u _ => Real.exp_pos (e u)) Finset.univ_nonempty

private lemma softmax_pos {t : ℕ} (e : Fin (t + 1) → ℝ) (idx : Fin (t + 1)) :
    0 < softmax e idx :=
  div_pos (Real.exp_pos (e idx)) (softmax_denom_pos e)

private lemma softmax_le_one {t : ℕ} (e : Fin (t + 1) → ℝ) (idx : Fin (t + 1)) :
    softmax e idx ≤ 1 := by
  unfold softmax
  have hden := softmax_denom_pos e
  rw [div_le_one hden]
  exact Finset.single_le_sum (fun u _ => le_of_lt (Real.exp_pos (e u))) (Finset.mem_univ idx)

private lemma softmax_sum_eq_one {t : ℕ} (e : Fin (t + 1) → ℝ) :
    ∑ idx : Fin (t + 1), softmax e idx = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self (ne_of_gt (softmax_denom_pos e))]

private lemma softmax_shift {t : ℕ} (e : Fin (t + 1) → ℝ) (κ : ℝ) (idx : Fin (t + 1)) :
    softmax (fun u => e u + κ) idx = softmax e idx := by
  unfold softmax
  have hnum : Real.exp (e idx + κ) = Real.exp (e idx) * Real.exp κ := Real.exp_add (e idx) κ
  have hden : (∑ u : Fin (t + 1), Real.exp (e u + κ)) =
      (∑ u : Fin (t + 1), Real.exp (e u)) * Real.exp κ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro u _
    exact Real.exp_add (e u) κ
  rw [hnum, hden, mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos κ))]

private lemma sumPool_perm {n d : ℕ} (H : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) :
    sumPool (H ∘ π) = sumPool H := by
  funext k
  unfold sumPool
  exact Equiv.sum_comp π (fun i => H i k)

private lemma maxPool_perm {n d : ℕ} (H : Fin (n + 1) → Fin d → ℝ)
    (π : Equiv.Perm (Fin (n + 1))) :
    maxPool (H ∘ π) = maxPool H := by
  funext k
  unfold maxPool
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => Finset.le_sup' (fun j => H j k) (Finset.mem_univ (π i)))
  · refine Finset.sup'_le _ _ (fun j _ => ?_)
    have hle := Finset.le_sup' (f := fun i => (H ∘ π) i k) (Finset.mem_univ (π.symm j))
    have heq : (H ∘ π) (π.symm j) k = H j k := by
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rwa [heq] at hle

private lemma maxPool_mul_left {n d : ℕ} (H : Fin (n + 1) → Fin d → ℝ) (c : ℝ) (hc : 0 < c)
    (k : Fin d) :
    maxPool (fun i j => c * H i j) k = c * maxPool H k := by
  unfold maxPool
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => H j k) (Finset.mem_univ i)) (le_of_lt hc))
  · have hstep : Finset.univ.sup' Finset.univ_nonempty (fun i => H i k) ≤
        c⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun i => c * H i k) := by
      refine Finset.sup'_le _ _ (fun i _ => ?_)
      have h1 : c * H i k ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => c * H j k) :=
        Finset.le_sup' (f := fun j => c * H j k) (Finset.mem_univ i)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hc))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hstep (le_of_lt hc)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul] at h3

private lemma strictConvexOn_of_hasDerivAt_strictMono {f f' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hmono : StrictMono f') :
    StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hmain : ∀ u v c d : ℝ, u < v → 0 < c → 0 < d → c + d = 1 →
      f (c * u + d * v) < c * f u + d * f v := by
    intro u v c d huv hc hd hcd
    set m := c * u + d * v
    have hmu : m - u = d * (v - u) := by
      calc m - u = c * u + d * v - (c + d) * u := by rw [hcd, one_mul]
        _ = d * (v - u) := by ring
    have hvm : v - m = c * (v - u) := by
      calc v - m = (c + d) * v - (c * u + d * v) := by rw [hcd, one_mul]
        _ = c * (v - u) := by ring
    have hum : u < m := by nlinarith
    have hmv : m < v := by nlinarith
    have hcont : Continuous f := fun_prop_of_deriv hderiv
    obtain ⟨ξ1, hξ1_mem, hξ1_eq⟩ := exists_hasDerivAt_eq_slope f f' hum
      hcont.continuousOn (fun z _ => hderiv z)
    obtain ⟨ξ2, hξ2_mem, hξ2_eq⟩ := exists_hasDerivAt_eq_slope f f' hmv
      hcont.continuousOn (fun z _ => hderiv z)
    have hξ12 : ξ1 < ξ2 := lt_trans hξ1_mem.2 hξ2_mem.1
    have hslope : (f m - f u) / (m - u) < (f v - f m) / (v - m) := by
      rw [← hξ1_eq, ← hξ2_eq]
      exact hmono hξ12
    have hpos1 : 0 < m - u := by linarith
    have hpos2 : 0 < v - m := by linarith
    have hcross : (f m - f u) * (v - m) < (f v - f m) * (m - u) := by
      have hmul := mul_lt_mul_of_pos_right hslope (mul_pos hpos1 hpos2)
      have hl : (f m - f u) / (m - u) * ((m - u) * (v - m)) = (f m - f u) * (v - m) := by
        field_simp [ne_of_gt hpos1]
      have hr : (f v - f m) / (v - m) * ((m - u) * (v - m)) = (f v - f m) * (m - u) := by
        field_simp [ne_of_gt hpos2]
      linarith
    rw [hmu, hvm] at hcross
    have hvupos : 0 < v - u := by linarith
    have hred : c * (f m - f u) < d * (f v - f m) := by nlinarith
    have hfm : (c + d) * f m = f m := by rw [hcd, one_mul]
    linarith
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simpa [smul_eq_mul] using hmain x y a b hlt ha hb hab
  · have h := hmain y x b a hgt hb ha (by linarith)
    simpa [smul_eq_mul, add_comm] using h
where
  fun_prop_of_deriv {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) : Continuous g :=
    continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)

theorem solution_interactive_message_passing_and_gate_erratum :
    TargetInteractiveMessagePassingAndGateErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) NTNConv interaction scores lie strictly in (-1, 1)
    intro d a W1 W2h W2e W2n b hi eji hj s
    unfold ntnInteractionScore
    exact tanh_bounds _
  · -- (2a) Multi-subspace message aggregation bounds
    intro deg a dbar alpha hNeigh coord halpha
    unfold ntnMessage relu
    have hterm_le : ∀ j : Fin deg, alpha j coord.1 * hNeigh j coord ≤ |hNeigh j coord| := by
      intro j
      have h1 : alpha j coord.1 * hNeigh j coord ≤ |alpha j coord.1 * hNeigh j coord| :=
        le_abs_self _
      have h2 : |alpha j coord.1 * hNeigh j coord| = |alpha j coord.1| * |hNeigh j coord| :=
        abs_mul _ _
      have h3 : |alpha j coord.1| * |hNeigh j coord| ≤ 1 * |hNeigh j coord| :=
        mul_le_mul_of_nonneg_right (le_of_lt (halpha j coord.1)) (abs_nonneg _)
      linarith
    refine ⟨le_max_left _ _, ?_, ?_⟩
    · refine max_le (Finset.sum_nonneg (fun j _ => abs_nonneg _)) ?_
      exact Finset.sum_le_sum (fun j _ => hterm_le j)
    · rintro ⟨j0, hj0⟩
      have hj0_pos : 0 < |hNeigh j0 coord| := abs_pos.mpr hj0
      have hsum_pos : 0 < ∑ j : Fin deg, |hNeigh j coord| :=
        lt_of_lt_of_le hj0_pos
          (Finset.single_le_sum (f := fun j => |hNeigh j coord|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ j0))
      have hstrict_j0 : alpha j0 coord.1 * hNeigh j0 coord < |hNeigh j0 coord| := by
        have h1 : alpha j0 coord.1 * hNeigh j0 coord ≤ |alpha j0 coord.1| * |hNeigh j0 coord| := by
          rw [← abs_mul]
          exact le_abs_self _
        have h2 : |alpha j0 coord.1| * |hNeigh j0 coord| < 1 * |hNeigh j0 coord| :=
          mul_lt_mul_of_pos_right (halpha j0 coord.1) hj0_pos
        linarith
      have hsum_lt : (∑ j : Fin deg, alpha j coord.1 * hNeigh j coord) <
          ∑ j : Fin deg, |hNeigh j coord| :=
        Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨j0, Finset.mem_univ j0, hstrict_j0⟩
      exact max_lt hsum_pos hsum_lt
  · -- (2b) Neighbor-order permutation invariance
    intro deg a dbar alpha hNeigh π
    funext coord
    unfold ntnMessage
    congr 1
    exact Equiv.sum_comp π (fun j => alpha j coord.1 * hNeigh j coord)
  · -- (3) Linear redundancy of `[h_i, m_i, h_i - m_i]` inside `gateLinear`
    intro d W3h W3m W3diff hi mi
    funext k
    unfold gateLinear
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub]
    ring
  · -- (4a) Erratum counterexample 1: literal Eq. (7) violates convex hull upper bound
    refine ⟨!![(1 : ℝ)], !![(0 : ℝ)], !![(0 : ℝ)], ![(2 : ℝ)], ![(1 : ℝ)], ?_⟩
    unfold literalGateUpdate gateLinear
    simp
    norm_num
  · -- (4b) Erratum counterexample 2: literal Eq. (7) breaks non-negativity on positive inputs
    refine ⟨!![(3 : ℝ)], !![(0 : ℝ)], !![(0 : ℝ)], ![(1 : ℝ)], ![(2 : ℝ)], ?_⟩
    unfold literalGateUpdate gateLinear
    simp
    norm_num
  · -- (5) Corrected sigmoid-gated Eq. (7) update properties
    intro d W3h W3m W3diff hi mi k
    dsimp only
    unfold sigmoidGateUpdate
    set β := sigmoid (gateLinear W3h W3m W3diff hi mi k)
    have hβ0 : 0 < β := sigmoid_pos _
    have hβ1 : β < 1 := sigmoid_lt_one _
    have h1β : 0 < 1 - β := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : β * min (hi k) (mi k) ≤ β * hi k :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hβ0)
      have h2 : (1 - β) * min (hi k) (mi k) ≤ (1 - β) * mi k :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt h1β)
      linarith
    · have h1 : β * hi k ≤ β * max (hi k) (mi k) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hβ0)
      have h2 : (1 - β) * mi k ≤ (1 - β) * max (hi k) (mi k) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt h1β)
      linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        constructor <;> nlinarith
      · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        constructor <;> nlinarith
    · calc |β * hi k + (1 - β) * mi k|
          ≤ |β * hi k| + |(1 - β) * mi k| := abs_add_le _ _
        _ = |β| * |hi k| + |1 - β| * |mi k| := by rw [abs_mul, abs_mul]
        _ = β * |hi k| + (1 - β) * |mi k| := by
            rw [abs_of_pos hβ0, abs_of_pos h1β]
        _ ≤ β * max |hi k| |mi k| + (1 - β) * max |hi k| |mi k| := by
            have h1 := mul_le_mul_of_nonneg_left (le_max_left |hi k| |mi k|) (le_of_lt hβ0)
            have h2 := mul_le_mul_of_nonneg_left (le_max_right |hi k| |mi k|) (le_of_lt h1β)
            linarith
        _ = max |hi k| |mi k| := by ring
    · intro hhi hmi
      exact add_nonneg (mul_nonneg (le_of_lt hβ0) hhi) (mul_nonneg (le_of_lt h1β) hmi)

theorem solution_feature_wise_and_inter_attention :
    TargetFeatureWiseAndInterAttention := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Sigmoid regularity, symmetry, and derivative in (0, 1/4]
    intro z
    have h0 := sigmoid_pos z
    have h1 := sigmoid_lt_one z
    refine ⟨h0, h1, sigmoid_neg z, hasDerivAt_sigmoid z, mul_pos h0 (by linarith), ?_⟩
    have hsq : 0 ≤ (sigmoid z - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  · -- (2) FA weight boundedness, zero-input midpoint, attenuation & sign preservation
    intro n d m W4 W5 H i k
    have hc0 : 0 < faWeights W4 W5 H k := sigmoid_pos _
    have hc1 : faWeights W4 W5 H k < 1 := sigmoid_lt_one _
    refine ⟨hc0, hc1, ?_, ?_, ?_, ?_⟩
    · unfold faWeights sumPool maxPool
      have hsup : Finset.univ.sup' (Finset.univ_nonempty (α := Fin (n + 1)))
          (fun _ : Fin (n + 1) => (0 : ℝ)) = 0 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
        · exact Finset.le_sup' (f := fun _ : Fin (n + 1) => (0 : ℝ)) (Finset.mem_univ 0)
      have hsum0 : (fun _ : Fin d => ∑ _ : Fin (n + 1), (0 : ℝ)) = 0 := by
        funext j; simp
      have hmax0 : (fun _ : Fin d =>
          Finset.univ.sup' (Finset.univ_nonempty (α := Fin (n + 1)))
            (fun _ : Fin (n + 1) => (0 : ℝ))) = 0 := by
        funext j; exact hsup
      have hzero : (fun j : Fin m => relu (Matrix.mulVec W4 0 j)) = 0 := by
        funext j
        simp [Matrix.mulVec_zero, relu]
      rw [hsum0, hmax0]
      dsimp only
      rw [hzero, Matrix.mulVec_zero]
      simp only [Pi.zero_apply, add_zero, sigmoid_zero]
    · unfold faRecalibrate
      rw [abs_mul, abs_of_pos hc0]
      nlinarith [abs_nonneg (H i k)]
    · intro hne
      unfold faRecalibrate
      rw [abs_mul, abs_of_pos hc0]
      have habs : 0 < |H i k| := abs_pos.mpr hne
      nlinarith
    · unfold faRecalibrate
      exact mul_pos_iff_of_pos_left hc0
  · -- (3) Permutation invariance of `faWeights`, equivariance of `faRecalibrate`,
    --     and commutativity with sum-pooling & max-pooling
    intro n d m W4 W5 H π i k
    have hfa_perm : faWeights W4 W5 (H ∘ π) k = faWeights W4 W5 H k := by
      unfold faWeights
      rw [sumPool_perm H π, maxPool_perm H π]
    refine ⟨hfa_perm, ?_, ?_, ?_⟩
    · unfold faRecalibrate
      rw [hfa_perm]
      rfl
    · unfold sumPool faRecalibrate
      rw [← Finset.mul_sum]
    · unfold maxPool faRecalibrate
      have hc0 : 0 < faWeights W4 W5 H k := sigmoid_pos _
      simpa [maxPool] using maxPool_mul_left H (faWeights W4 W5 H k) hc0 k
  · -- (4a) Softmax simplex normalization & shift invariance
    intro t e κ
    refine ⟨fun idx => ⟨softmax_pos e idx, softmax_le_one e idx⟩,
            softmax_sum_eq_one e,
            fun idx => softmax_shift e κ idx⟩
  · -- (4b) Positive-regime static-attention corollary for Eq. (12)
    intro t d negSlope W6 a1 a2 hG frags hnonneg idx
    unfold interAttnWeights
    have hfun : (fun u => leakyRelu negSlope (interPreScore W6 a1 a2 hG (frags u))) =
        (fun u => dotProduct a2 (Matrix.mulVec W6 (frags u)) +
          dotProduct a1 (Matrix.mulVec W6 hG)) := by
      funext u
      unfold leakyRelu
      rw [if_pos (hnonneg u)]
      unfold interPreScore
      rw [add_comm]
    rw [hfun]
    exact softmax_shift (fun u => dotProduct a2 (Matrix.mulVec W6 (frags u)))
      (dotProduct a1 (Matrix.mulVec W6 hG)) idx

theorem solution_dual_view_readout_and_convex_losses :
    TargetDualViewReadoutAndConvexLosses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Joint atom- and fragment-permutation invariance of `[h_G ‖ s_G]`
    intro n t d negSlope W6 a1 a2 H frags π τ
    unfold dualPathReadout
    dsimp only
    rw [sumPool_perm H π]
    congr 1
    funext k
    unfold fragReadout
    have hweights : ∀ idx : Fin (t + 1),
        interAttnWeights negSlope W6 a1 a2 (sumPool H) (frags ∘ τ) idx =
        interAttnWeights negSlope W6 a1 a2 (sumPool H) frags (τ idx) := by
      intro idx
      unfold interAttnWeights softmax
      congr 1
      exact Equiv.sum_comp τ (fun u =>
        Real.exp (leakyRelu negSlope (interPreScore W6 a1 a2 (sumPool H) (frags u))))
    have hsum : (∑ idx : Fin (t + 1),
        interAttnWeights negSlope W6 a1 a2 (sumPool H) (frags ∘ τ) idx * (frags ∘ τ) idx k) =
        ∑ idx : Fin (t + 1),
          interAttnWeights negSlope W6 a1 a2 (sumPool H) frags (τ idx) * frags (τ idx) k := by
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      rw [hweights idx]
      rfl
    rw [hsum]
    exact Equiv.sum_comp τ (fun u =>
      interAttnWeights negSlope W6 a1 a2 (sumPool H) frags u * frags u k)
  · -- (2a) Coordinatewise convex hull enclosure of `fragReadout`
    intro t d negSlope W6 a1 a2 hG frags k L U hLU
    unfold fragReadout
    set w := interAttnWeights negSlope W6 a1 a2 hG frags
    have hw_pos : ∀ idx, 0 < w idx := fun idx => softmax_pos _ idx
    have hw_sum : ∑ idx : Fin (t + 1), w idx = 1 := softmax_sum_eq_one _
    constructor
    · calc L = (∑ idx : Fin (t + 1), w idx) * L := by rw [hw_sum, one_mul]
        _ = ∑ idx : Fin (t + 1), w idx * L := Finset.sum_mul _ _ _
        _ ≤ ∑ idx : Fin (t + 1), w idx * frags idx k :=
            Finset.sum_le_sum (fun idx _ =>
              mul_le_mul_of_nonneg_left (hLU idx).1 (le_of_lt (hw_pos idx)))
    · calc (∑ idx : Fin (t + 1), w idx * frags idx k)
          ≤ ∑ idx : Fin (t + 1), w idx * U :=
            Finset.sum_le_sum (fun idx _ =>
              mul_le_mul_of_nonneg_left (hLU idx).2 (le_of_lt (hw_pos idx)))
        _ = (∑ idx : Fin (t + 1), w idx) * U := (Finset.sum_mul _ _ _).symm
        _ = U := by rw [hw_sum, one_mul]
  · -- (2b) Euclidean norm bound on hierarchical fragment readout
    intro t d negSlope W6 a1 a2 hG frags v M hvM
    set w := interAttnWeights negSlope W6 a1 a2 hG frags
    have hw_pos : ∀ idx, 0 < w idx := fun idx => softmax_pos _ idx
    have hw_sum : ∑ idx : Fin (t + 1), w idx = 1 := softmax_sum_eq_one _
    calc ‖∑ idx : Fin (t + 1), w idx • v idx‖
        ≤ ∑ idx : Fin (t + 1), ‖w idx • v idx‖ := norm_sum_le _ _
      _ = ∑ idx : Fin (t + 1), w idx * ‖v idx‖ := by
          refine Finset.sum_congr rfl (fun idx _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt (hw_pos idx))]
      _ ≤ ∑ idx : Fin (t + 1), w idx * M :=
          Finset.sum_le_sum (fun idx _ =>
            mul_le_mul_of_nonneg_left (hvM idx) (le_of_lt (hw_pos idx)))
      _ = (∑ idx : Fin (t + 1), w idx) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hw_sum, one_mul]
  · -- (2c) Uncleaved BRICS molecule collapse (`T = 1` implies `s_G = h_G`)
    intro d negSlope W6 a1 a2 hG
    funext k
    unfold fragReadout interAttnWeights softmax
    have h1 : ∀ f : Fin 1 → ℝ, (∑ i : Fin 1, f i) = f 0 := fun f => Fin.sum_univ_one f
    rw [h1, h1]
    have hpos : Real.exp (leakyRelu negSlope (interPreScore W6 a1 a2 hG hG)) ≠ 0 :=
      ne_of_gt (Real.exp_pos _)
    rw [div_self hpos, one_mul]
  · -- (3) Molecule–fragment cosine similarity interpretability bounds
    intro d hG st hhG hst
    have hnh : 0 < ‖hG‖ := norm_pos_iff.mpr hhG
    have hns : 0 < ‖st‖ := norm_pos_iff.mpr hst
    have hprod : 0 < ‖hG‖ * ‖st‖ := mul_pos hnh hns
    refine ⟨?_, ?_, ?_⟩
    · unfold molFragCosSim
      rw [abs_div, abs_of_pos hprod, div_le_one hprod]
      exact abs_real_inner_le_norm hG st
    · unfold molFragCosSim
      rw [real_inner_self_eq_norm_sq, sq, div_self (ne_of_gt (mul_pos hnh hnh))]
    · intro r1 r2 hr1 hr2
      unfold molFragCosSim
      rw [inner_smul_left, inner_smul_right, norm_smul, norm_smul,
          Real.norm_of_nonneg (le_of_lt hr1), Real.norm_of_nonneg (le_of_lt hr2)]
      simp only [conj_trivial]
      have h1 : r1 ≠ 0 := ne_of_gt hr1
      have h2 : r2 ≠ 0 := ne_of_gt hr2
      have h3 : ‖hG‖ ≠ 0 := ne_of_gt hnh
      have h4 : ‖st‖ ≠ 0 := ne_of_gt hns
      field_simp [h1, h2, h3, h4]
  · -- (4a) Squared-error regression loss properties & strict convexity
    intro y
    refine ⟨?_, ?_, ?_⟩
    · intro yHat
      unfold squaredErrorLoss
      refine ⟨sq_nonneg _, ?_⟩
      rw [sq_eq_zero_iff, sub_eq_zero]
    · intro yHat
      have hmul : HasDerivAt (fun u : ℝ => (u - y) * (u - y))
          (1 * (yHat - y) + (yHat - y) * 1) yHat :=
        ((hasDerivAt_id yHat).sub_const y).mul ((hasDerivAt_id yHat).sub_const y)
      have heq : (fun u : ℝ => squaredErrorLoss u y) = (fun u : ℝ => (u - y) * (u - y)) := by
        funext u
        unfold squaredErrorLoss
        ring
      rw [heq]
      have hd : 1 * (yHat - y) + (yHat - y) * 1 = 2 * (yHat - y) := by ring
      rwa [hd] at hmul
    · refine ⟨convex_univ, ?_⟩
      intro x _ w _ hxw a b ha hb hab
      simp only [smul_eq_mul, squaredErrorLoss]
      have hdiff : x - w ≠ 0 := sub_ne_zero.mpr hxw
      have hsq_pos : 0 < a * b * (x - w) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hdiff)
      have h1 : a * x + b * w - y = a * (x - y) + b * (w - y) := by
        calc a * x + b * w - y = a * x + b * w - (a + b) * y := by rw [hab, one_mul]
          _ = a * (x - y) + b * (w - y) := by ring
      have h2 : a - a ^ 2 = a * b := by
        calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
          _ = a * b := by ring
      have h3 : b - b ^ 2 = a * b := by
        calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
          _ = a * b := by ring
      have hid : a * (x - y) ^ 2 + b * (w - y) ^ 2 - (a * x + b * w - y) ^ 2 =
          a * b * (x - w) ^ 2 := by
        rw [h1]
        calc a * (x - y) ^ 2 + b * (w - y) ^ 2 - (a * (x - y) + b * (w - y)) ^ 2
            = (a - a ^ 2) * (x - y) ^ 2 + (b - b ^ 2) * (w - y) ^ 2 -
                2 * a * b * (x - y) * (w - y) := by ring
          _ = a * b * (x - y) ^ 2 + a * b * (w - y) ^ 2 -
                2 * a * b * (x - y) * (w - y) := by rw [h2, h3]
          _ = a * b * (x - w) ^ 2 := by ring
      linarith
  · -- (4b) Binary cross-entropy logit loss positivity, exact 1st/2nd derivatives & strict convexity
    intro y hy0 hy1
    have hderiv1 : ∀ z : ℝ, HasDerivAt (fun u => bceLogitLoss u y) (sigmoid z - y) z := by
      intro z
      have hden_pos : 0 < 1 + Real.exp z := by linarith [Real.exp_pos z]
      have hlog : HasDerivAt (fun u => Real.log (1 + Real.exp u))
          (Real.exp z / (1 + Real.exp z)) z :=
        ((Real.hasDerivAt_exp z).const_add 1).log (ne_of_gt hden_pos)
      have hlin : HasDerivAt (fun u => y * u) y z := by
        simpa using (hasDerivAt_id z).const_mul y
      have hsub := hlog.sub hlin
      have hsig_eq : Real.exp z / (1 + Real.exp z) = sigmoid z := by
        unfold sigmoid
        have he : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
        have h1 : 1 + Real.exp z ≠ 0 := ne_of_gt hden_pos
        have h2 : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
        rw [Real.exp_neg]
        field_simp [he, h1, h2]
        ring
      rw [hsig_eq] at hsub
      exact hsub
    refine ⟨?_, hderiv1, ?_, ?_⟩
    · intro z
      unfold bceLogitLoss
      by_cases hz : z ≤ 0
      · have hlog_pos : 0 < Real.log (1 + Real.exp z) :=
          Real.log_pos (by linarith [Real.exp_pos z])
        have hyz : y * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0 hz
        linarith
      · have hz' : 0 < z := lt_of_not_ge hz
        have hyz : y * z ≤ z := by nlinarith
        have hfact : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
          rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
        have hlog_eq : Real.log (1 + Real.exp z) - z = Real.log (1 + Real.exp (-z)) := by
          rw [hfact, Real.log_mul (ne_of_gt (Real.exp_pos z))
            (by linarith [Real.exp_pos (-z)]), Real.log_exp]
          ring
        have hpos : 0 < Real.log (1 + Real.exp (-z)) :=
          Real.log_pos (by linarith [Real.exp_pos (-z)])
        linarith
    · intro z
      exact (hasDerivAt_sigmoid z).sub_const y
    · exact strictConvexOn_of_hasDerivAt_strictMono hderiv1
        (fun a b hab => sub_lt_sub_right (sigmoid_strictMono hab) y)

end BioProblems.Proofs.HiGNNMolecularGraph
