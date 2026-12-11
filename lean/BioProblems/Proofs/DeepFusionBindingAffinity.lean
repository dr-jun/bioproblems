import BioProblems.Statements.DeepFusionBindingAffinity

/-!
# Verified Proofs for Structure-Based Deep Fusion Binding Affinity Prediction

Machine-checked Lean 4 proofs for Jones et al. (2021),
*Improved Protein-Ligand Binding Affinity Prediction with Structure-Based Deep Fusion Inference*,
Journal of Chemical Information and Modeling (`arXiv:2005.07704`, DOI `10.1021/acs.jcim.0c01306`):
1. SG-CNN outer & inner edge network, corrected Softsign regularity, SI Eq. 4 erratum
   refutation, and covalent/non-covalent cutoff nesting (`solution_outer_inner_edge_network`).
2. Sigmoid-gated attention readout & ligand-subgraph gather stability and sharp `1/4`-Lipschitz
   gate (`solution_sigmoid_attention_readout`).
3. Convex mid/late fusion ensemble MSE & MAE reduction via ambiguity decomposition and optimal
   convex weight dominance (`solution_convex_fusion_mse_reduction`).
-/

namespace BioProblems.Proofs.DeepFusionBindingAffinity

open BioProblems.Statements.DeepFusionBindingAffinity

private lemma softsign_abs_lt_one (x : ℝ) : |softsign x| < 1 := by
  unfold softsign
  have hden : 0 < 1 + |x| := by linarith [abs_nonneg x]
  rw [abs_div, abs_of_pos hden, div_lt_one hden]
  linarith

private lemma softsign_hasDerivAt (x : ℝ) :
    HasDerivAt softsign (1 / (1 + |x|) ^ 2) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hden : -x + 1 ≠ 0 := by linarith
    have hd2 : HasDerivAt (fun u : ℝ => -u + 1) (-1) x :=
      (hasDerivAt_id x).neg.add_const (1 : ℝ)
    have hd : HasDerivAt (fun u : ℝ => u / (-u + 1))
        ((1 * (-x + 1) - x * (-1)) / (-x + 1) ^ 2) x :=
      (hasDerivAt_id x).div hd2 hden
    have heq_d : (1 * (-x + 1) - x * (-1)) / (-x + 1) ^ 2 = 1 / (1 + |x|) ^ 2 := by
      rw [abs_of_neg hx]; ring
    rw [heq_d] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hx] with u hu
    have hu_lt : u < 0 := hu
    unfold softsign
    rw [abs_of_neg hu_lt]
    ring
  · have hval : (1 : ℝ) / (1 + |(0 : ℝ)|) ^ 2 = 1 := by norm_num
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun t : ℝ => (1 + |t|)⁻¹) 0 := by
      refine ContinuousAt.inv₀ ?_ (by norm_num)
      exact continuousAt_const.add continuous_abs.continuousAt
    have htend : Filter.Tendsto (fun t : ℝ => (1 + |t|)⁻¹) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h0 : Filter.Tendsto (fun t : ℝ => (1 + |t|)⁻¹) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds ((1 + |(0 : ℝ)|)⁻¹)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hden : 1 + |t| ≠ 0 := by linarith [abs_nonneg t]
    unfold softsign
    simp only [smul_eq_mul, zero_add, abs_zero, add_zero, zero_div, sub_zero]
    field_simp [ht0, hden]
  · have hden : x + 1 ≠ 0 := by linarith
    have hd2 : HasDerivAt (fun u : ℝ => u + 1) 1 x :=
      (hasDerivAt_id x).add_const (1 : ℝ)
    have hd : HasDerivAt (fun u : ℝ => u / (u + 1))
        ((1 * (x + 1) - x * 1) / (x + 1) ^ 2) x :=
      (hasDerivAt_id x).div hd2 hden
    have heq_d : (1 * (x + 1) - x * 1) / (x + 1) ^ 2 = 1 / (1 + |x|) ^ 2 := by
      rw [abs_of_pos hx]; ring
    rw [heq_d] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx] with u hu
    have hu_gt : 0 < u := hu
    unfold softsign
    rw [abs_of_pos hu_gt]
    ring

private lemma softsign_strictMono : StrictMono softsign := by
  intro a b hab
  have hcont : ContinuousOn softsign (Set.Icc a b) := fun u _ =>
    (softsign_hasDerivAt u).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope softsign
    (fun u => 1 / (1 + |u|) ^ 2) hab hcont (fun u _ => softsign_hasDerivAt u)
  have hden : 0 < (1 + |c|) ^ 2 := by positivity
  have hpos : 0 < (softsign b - softsign a) / (b - a) := by
    rw [← hc]
    positivity
  have hsub : 0 < b - a := by linarith
  have hdiff : 0 < softsign b - softsign a := (div_pos_iff_of_pos_right hsub).mp hpos
  linarith

private lemma softsign_lipschitz_one (x y : ℝ) : |softsign x - softsign y| ≤ |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn softsign (Set.Icc x y) := fun u _ =>
      (softsign_hasDerivAt u).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope softsign
      (fun u => 1 / (1 + |u|) ^ 2) hxy hcont (fun u _ => softsign_hasDerivAt u)
    have hge1 : (1 : ℝ) ≤ (1 + |c|) ^ 2 := by nlinarith [abs_nonneg c]
    have hle1 : 1 / (1 + |c|) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hge1
    have hsub_pos : 0 < y - x := by linarith
    have hslope_le : (softsign y - softsign x) / (y - x) ≤ 1 := by linarith
    have hdiff_le : softsign y - softsign x ≤ y - x := by
      have := (div_le_iff₀ hsub_pos).mp hslope_le
      linarith
    have hdiff_nonneg : 0 ≤ softsign y - softsign x := by
      linarith [softsign_strictMono hxy]
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg, abs_sub_comm, abs_of_pos hsub_pos]
    exact hdiff_le
  · simp
  · have hcont : ContinuousOn softsign (Set.Icc y x) := fun u _ =>
      (softsign_hasDerivAt u).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope softsign
      (fun u => 1 / (1 + |u|) ^ 2) hyx hcont (fun u _ => softsign_hasDerivAt u)
    have hge1 : (1 : ℝ) ≤ (1 + |c|) ^ 2 := by nlinarith [abs_nonneg c]
    have hle1 : 1 / (1 + |c|) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hge1
    have hsub_pos : 0 < x - y := by linarith
    have hslope_le : (softsign x - softsign y) / (x - y) ≤ 1 := by linarith
    have hdiff_le : softsign x - softsign y ≤ x - y := by
      have := (div_le_iff₀ hsub_pos).mp hslope_le
      linarith
    have hdiff_nonneg : 0 ≤ softsign x - softsign y := by
      linarith [softsign_strictMono hyx]
    rw [abs_of_nonneg hdiff_nonneg, abs_of_pos hsub_pos]
    exact hdiff_le

theorem solution_outer_inner_edge_network : TargetOuterInnerEdgeNetwork := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact softsign_abs_lt_one
  · constructor
    · unfold softsign; norm_num
    · intro x; unfold softsign; rw [abs_neg, neg_div]
  · exact softsign_hasDerivAt
  · exact softsign_strictMono
  · exact softsign_lipschitz_one
  · refine ⟨⟨2, ?_⟩, ?_, ?_⟩
    · unfold paperPrintedSoftsign; norm_num
    · unfold paperParenthesizedSoftsign; norm_num
    · unfold paperParenthesizedSoftsign; norm_num
  · intro f1 f2 e
    exact softsign_abs_lt_one _
  · intro d _ hlt
    unfold alphaCovalent alphaNonCovalent thresholdedAdj at *
    have hlt2 : d < 9 / 2 := by linarith
    exact ⟨hlt2, if_pos hlt, if_pos hlt2⟩
  · intro n nbrs Theta a b h1 h2 w i
    unfold outerEdgeNet
    have hsum : ∑ j ∈ nbrs, (a * h1 j + b * h2 j) * w j =
        a * (∑ j ∈ nbrs, h1 j * w j) + b * (∑ j ∈ nbrs, h2 j * w j) := by
      have hterm : ∀ j ∈ nbrs, (a * h1 j + b * h2 j) * w j =
          a * (h1 j * w j) + b * (h2 j * w j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    ring
  · intro n nbrs Theta h f1 f2 edgeDist i
    have htri : |outerEdgeNet nbrs Theta h (fun j => innerEdgeNet f1 f2 (edgeDist j)) i| ≤
        |Theta| * |h i| + ∑ j ∈ nbrs, |h j| * |innerEdgeNet f1 f2 (edgeDist j)| := by
      unfold outerEdgeNet
      calc |Theta * h i + ∑ j ∈ nbrs, h j * innerEdgeNet f1 f2 (edgeDist j)|
          ≤ |Theta * h i| + |∑ j ∈ nbrs, h j * innerEdgeNet f1 f2 (edgeDist j)| := abs_add_le _ _
        _ ≤ |Theta * h i| + ∑ j ∈ nbrs, |h j * innerEdgeNet f1 f2 (edgeDist j)| := by
            linarith [Finset.abs_sum_le_sum_abs
              (fun j => h j * innerEdgeNet f1 f2 (edgeDist j)) nbrs]
        _ = |Theta| * |h i| + ∑ j ∈ nbrs, |h j| * |innerEdgeNet f1 f2 (edgeDist j)| := by
            rw [abs_mul]
            congr 1
            exact Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    have hterm_le : ∀ j ∈ nbrs, |h j| * |innerEdgeNet f1 f2 (edgeDist j)| ≤ |h j| := by
      intro j _
      have hw : |innerEdgeNet f1 f2 (edgeDist j)| ≤ 1 := le_of_lt (softsign_abs_lt_one _)
      nlinarith [abs_nonneg (h j)]
    constructor
    · have hsum_le : ∑ j ∈ nbrs, |h j| * |innerEdgeNet f1 f2 (edgeDist j)| ≤ ∑ j ∈ nbrs, |h j| :=
        Finset.sum_le_sum hterm_le
      linarith
    · rintro ⟨j0, hj0, hne⟩
      have hpos : 0 < |h j0| := abs_pos.mpr hne
      have hlt0 : |h j0| * |innerEdgeNet f1 f2 (edgeDist j0)| < |h j0| := by
        have hw : |innerEdgeNet f1 f2 (edgeDist j0)| < 1 := softsign_abs_lt_one _
        nlinarith
      have hsum_lt : ∑ j ∈ nbrs, |h j| * |innerEdgeNet f1 f2 (edgeDist j)| < ∑ j ∈ nbrs, |h j| :=
        Finset.sum_lt_sum hterm_le ⟨j0, hj0, hlt0⟩
      linarith
  · intro n nbrs Theta h h' w i hw
    have hdiff : outerEdgeNet nbrs Theta h w i - outerEdgeNet nbrs Theta h' w i =
        Theta * (h i - h' i) + ∑ j ∈ nbrs, (h j - h' j) * w j := by
      unfold outerEdgeNet
      have hsub : (∑ j ∈ nbrs, h j * w j) - (∑ j ∈ nbrs, h' j * w j) =
          ∑ j ∈ nbrs, (h j - h' j) * w j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      linarith
    rw [hdiff]
    calc |Theta * (h i - h' i) + ∑ j ∈ nbrs, (h j - h' j) * w j|
        ≤ |Theta * (h i - h' i)| + |∑ j ∈ nbrs, (h j - h' j) * w j| := abs_add_le _ _
      _ ≤ |Theta * (h i - h' i)| + ∑ j ∈ nbrs, |(h j - h' j) * w j| := by
          linarith [Finset.abs_sum_le_sum_abs (fun j => (h j - h' j) * w j) nbrs]
      _ = |Theta| * |h i - h' i| + ∑ j ∈ nbrs, |h j - h' j| * |w j| := by
          rw [abs_mul]
          congr 1
          exact Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ |Theta| * |h i - h' i| + ∑ j ∈ nbrs, |h j - h' j| := by
          have hsum_le : ∑ j ∈ nbrs, |h j - h' j| * |w j| ≤ ∑ j ∈ nbrs, |h j - h' j| := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            nlinarith [hw j hj, abs_nonneg (h j - h' j)]
          linarith

private lemma sigmoid_bounds (z : ℝ) : 0 < sigmoid z ∧ sigmoid z < 1 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hden : 1 < 1 + Real.exp (-z) := by linarith
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩

private lemma sigmoid_hasDerivAt (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) z := (hasDerivAt_id z).neg
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-z) * (-1)) z := hneg.exp
  have hadd : HasDerivAt (fun u : ℝ => Real.exp (-u) + 1) (Real.exp (-z) * (-1)) z :=
    hexp.add_const (1 : ℝ)
  have hden : Real.exp (-z) + 1 ≠ 0 := by linarith [Real.exp_pos (-z)]
  have hinv : HasDerivAt (fun u : ℝ => (Real.exp (-u) + 1)⁻¹)
      (-(Real.exp (-z) * (-1)) / (Real.exp (-z) + 1) ^ 2) z := hadd.inv hden
  have heq_fn : (fun u : ℝ => (Real.exp (-u) + 1)⁻¹) = sigmoid := by
    ext u
    unfold sigmoid
    rw [add_comm]
  have heq_deriv : -(Real.exp (-z) * (-1)) / (Real.exp (-z) + 1) ^ 2 =
      sigmoid z * (1 - sigmoid z) := by
    unfold sigmoid
    have hden' : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
    field_simp [hden, hden']
    ring
  rw [heq_fn, heq_deriv] at hinv
  exact hinv

private lemma sigmoid_strictMono : StrictMono sigmoid := by
  intro a b hab
  have hcont : ContinuousOn sigmoid (Set.Icc a b) := fun u _ =>
    (sigmoid_hasDerivAt u).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmoid
    (fun u => sigmoid u * (1 - sigmoid u)) hab hcont (fun u _ => sigmoid_hasDerivAt u)
  have hbc := sigmoid_bounds c
  have hdpos : 0 < sigmoid c * (1 - sigmoid c) := mul_pos hbc.1 (by linarith [hbc.2])
  have hpos : 0 < (sigmoid b - sigmoid a) / (b - a) := by linarith
  have hsub : 0 < b - a := by linarith
  have hdiff : 0 < sigmoid b - sigmoid a := (div_pos_iff_of_pos_right hsub).mp hpos
  linarith

private lemma sigmoid_lipschitz_quarter (z1 z2 : ℝ) :
    |sigmoid z1 - sigmoid z2| ≤ (1 / 4 : ℝ) * |z1 - z2| := by
  rcases lt_trichotomy z1 z2 with h | rfl | h
  · have hcont : ContinuousOn sigmoid (Set.Icc z1 z2) := fun u _ =>
      (sigmoid_hasDerivAt u).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmoid
      (fun u => sigmoid u * (1 - sigmoid u)) h hcont (fun u _ => sigmoid_hasDerivAt u)
    have hq : sigmoid c * (1 - sigmoid c) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sigmoid c - 1 / 2)]
    have hsub : 0 < z2 - z1 := by linarith
    have hslope : (sigmoid z2 - sigmoid z1) / (z2 - z1) ≤ 1 / 4 := by linarith
    have hle : sigmoid z2 - sigmoid z1 ≤ (1 / 4 : ℝ) * (z2 - z1) :=
      (div_le_iff₀ hsub).mp hslope
    have hnn : 0 ≤ sigmoid z2 - sigmoid z1 := by linarith [sigmoid_strictMono h]
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_pos hsub]
    exact hle
  · simp
  · have hcont : ContinuousOn sigmoid (Set.Icc z2 z1) := fun u _ =>
      (sigmoid_hasDerivAt u).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmoid
      (fun u => sigmoid u * (1 - sigmoid u)) h hcont (fun u _ => sigmoid_hasDerivAt u)
    have hq : sigmoid c * (1 - sigmoid c) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sigmoid c - 1 / 2)]
    have hsub : 0 < z1 - z2 := by linarith
    have hslope : (sigmoid z1 - sigmoid z2) / (z1 - z2) ≤ 1 / 4 := by linarith
    have hle : sigmoid z1 - sigmoid z2 ≤ (1 / 4 : ℝ) * (z1 - z2) :=
      (div_le_iff₀ hsub).mp hslope
    have hnn : 0 ≤ sigmoid z1 - sigmoid z2 := by linarith [sigmoid_strictMono h]
    rw [abs_of_nonneg hnn, abs_of_pos hsub]
    exact hle

private lemma attentionGate_lipschitz (p1 p2 q1 q2 : ℝ) :
    |attentionGate p1 q1 - attentionGate p2 q2| ≤
      (1 / 4 : ℝ) * |q1| * |p1 - p2| + |q1 - q2| := by
  unfold attentionGate
  have hsplit : sigmoid p1 * q1 - sigmoid p2 * q2 =
      (sigmoid p1 - sigmoid p2) * q1 + sigmoid p2 * (q1 - q2) := by ring
  rw [hsplit]
  have hb := sigmoid_bounds p2
  have hlip := sigmoid_lipschitz_quarter p1 p2
  calc |(sigmoid p1 - sigmoid p2) * q1 + sigmoid p2 * (q1 - q2)|
      ≤ |(sigmoid p1 - sigmoid p2) * q1| + |sigmoid p2 * (q1 - q2)| := abs_add_le _ _
    _ = |sigmoid p1 - sigmoid p2| * |q1| + |sigmoid p2| * |q1 - q2| := by
        rw [abs_mul, abs_mul]
    _ = |sigmoid p1 - sigmoid p2| * |q1| + sigmoid p2 * |q1 - q2| := by
        rw [abs_of_pos hb.1]
    _ ≤ (1 / 4 : ℝ) * |q1| * |p1 - p2| + |q1 - q2| := by
        have h1 : |sigmoid p1 - sigmoid p2| * |q1| ≤ (1 / 4 : ℝ) * |q1| * |p1 - p2| := by
          nlinarith [abs_nonneg q1]
        have h2 : sigmoid p2 * |q1 - q2| ≤ |q1 - q2| := by
          nlinarith [hb.2, abs_nonneg (q1 - q2)]
        linarith

theorem solution_sigmoid_attention_readout : TargetSigmoidAttentionReadout := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sigmoid_bounds
  · constructor
    · unfold sigmoid; norm_num
    · intro z
      unfold sigmoid
      rw [neg_neg, Real.exp_neg]
      have he : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
      have h1 : 1 + Real.exp z ≠ 0 := by linarith [Real.exp_pos z]
      have h2 : 1 + (Real.exp z)⁻¹ ≠ 0 := by positivity
      field_simp [he, h1, h2]
      ring
  · exact sigmoid_strictMono
  · exact sigmoid_hasDerivAt
  · intro z
    have hb := sigmoid_bounds z
    refine ⟨mul_pos hb.1 (by linarith [hb.2]), by nlinarith [sq_nonneg (sigmoid z - 1 / 2)], ?_⟩
    constructor
    · intro heq
      have hsq : (sigmoid z - 1 / 2) ^ 2 = 0 := by linarith
      have hs : sigmoid z = 1 / 2 := by nlinarith [sq_eq_zero_iff.mp hsq]
      unfold sigmoid at hs
      have hden : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
      have h1 : 1 + Real.exp (-z) = 2 := by
        have := congrArg (fun u => u * (1 + Real.exp (-z))) hs
        field_simp [hden] at this
        linarith
      have hexp1 : Real.exp (-z) = 1 := by linarith
      have hneg0 : -z = 0 := Real.exp_injective (by rw [hexp1, Real.exp_zero])
      linarith
    · rintro rfl
      unfold sigmoid
      norm_num
  · exact sigmoid_lipschitz_quarter
  · intro p q
    unfold attentionGate
    have hb := sigmoid_bounds p
    rw [abs_mul, abs_of_pos hb.1]
    constructor
    · nlinarith [hb.2, abs_nonneg q]
    · intro hq
      have hpos : 0 < |q| := abs_pos.mpr hq
      nlinarith [hb.2]
  · exact attentionGate_lipschitz
  · intro n lig p q
    unfold gatherReadout
    calc |∑ v ∈ lig, attentionGate (p v) (q v)|
        ≤ ∑ v ∈ lig, |attentionGate (p v) (q v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ lig, |q v| := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          unfold attentionGate
          have hb := sigmoid_bounds (p v)
          rw [abs_mul, abs_of_pos hb.1]
          nlinarith [hb.2, abs_nonneg (q v)]
  · intro n lig p1 p2 q1 q2
    unfold gatherReadout
    rw [← Finset.sum_sub_distrib]
    calc |∑ v ∈ lig, (attentionGate (p1 v) (q1 v) - attentionGate (p2 v) (q2 v))|
        ≤ ∑ v ∈ lig, |attentionGate (p1 v) (q1 v) - attentionGate (p2 v) (q2 v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ lig, ((1 / 4 : ℝ) * |q1 v| * |p1 v - p2 v| + |q1 v - q2 v|) :=
          Finset.sum_le_sum (fun v _ => attentionGate_lipschitz (p1 v) (p2 v) (q1 v) (q2 v))

private lemma datasetMSE_convexFuse2_decomp {n : ℕ} (S : Finset (Fin n))
    (ySG y3D y : Fin n → ℝ) (w : ℝ) :
    datasetMSE S (fun k => convexFuse2 w (ySG k) (y3D k)) y =
      w * datasetMSE S ySG y + (1 - w) * datasetMSE S y3D y -
        w * (1 - w) * datasetMSD S ySG y3D := by
  unfold datasetMSE datasetMSD convexFuse2
  have hpt : ∀ k ∈ S, (w * ySG k + (1 - w) * y3D k - y k) ^ 2 =
      w * (ySG k - y k) ^ 2 + (1 - w) * (y3D k - y k) ^ 2 -
        w * (1 - w) * (ySG k - y3D k) ^ 2 := fun k _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma datasetMSD_nonneg {n : ℕ} (S : Finset (Fin n)) (y1 y2 : Fin n → ℝ) :
    0 ≤ datasetMSD S y1 y2 := by
  unfold datasetMSD
  exact div_nonneg (Finset.sum_nonneg (fun k _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem solution_convex_fusion_mse_reduction : TargetConvexFusionMSEReduction := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n S ySG y3D y w _
    exact datasetMSE_convexFuse2_decomp S ySG y3D y w
  · intro n S ySG y3D y w _ hw0 hw1
    rw [datasetMSE_convexFuse2_decomp S ySG y3D y w]
    have hmsd : 0 ≤ datasetMSD S ySG y3D := datasetMSD_nonneg S ySG y3D
    have hpen : 0 ≤ w * (1 - w) * datasetMSD S ySG y3D :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) hmsd
    linarith
  · intro n S ySG y3D y w hS hw0 hw1 ⟨k0, hk0, hne⟩
    rw [datasetMSE_convexFuse2_decomp S ySG y3D y w]
    have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hsum_pos : 0 < ∑ k ∈ S, (ySG k - y3D k) ^ 2 := by
      refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k0, hk0, ?_⟩
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hmsd_pos : 0 < datasetMSD S ySG y3D := div_pos hsum_pos hcard
    have hpen_pos : 0 < w * (1 - w) * datasetMSD S ySG y3D :=
      mul_pos (mul_pos hw0 (by linarith)) hmsd_pos
    linarith
  · intro n m S M w pred y hS hw_nn hw_sum
    dsimp only
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hdecomp : datasetMSE S (fun k => convexFuse M w (fun j => pred j k)) y =
        (∑ j ∈ M, w j * datasetMSE S (pred j) y) -
          (∑ j ∈ M, w j * datasetMSD S (pred j) (fun k => convexFuse M w (fun j => pred j k))) := by
      have hpt : ∀ k ∈ S,
          (convexFuse M w (fun j => pred j k) - y k) ^ 2 =
            (∑ j ∈ M, w j * (pred j k - y k) ^ 2) -
              (∑ j ∈ M, w j * (pred j k - convexFuse M w (fun j => pred j k)) ^ 2) := by
        intro k _
        set mu := convexFuse M w (fun j => pred j k)
        have hmu_def : ∑ j ∈ M, w j * pred j k = mu := rfl
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j ∈ M,
            w j * (pred j k - y k) ^ 2 - w j * (pred j k - mu) ^ 2 =
              (2 * (mu - y k)) * (w j * pred j k) - (mu ^ 2 - y k ^ 2) * w j := fun j _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, hmu_def, hw_sum]
        ring
      unfold datasetMSE datasetMSD
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, sub_div]
      have hswap1 : (∑ k ∈ S, ∑ j ∈ M, w j * (pred j k - y k) ^ 2) / (S.card : ℝ) =
          ∑ j ∈ M, w j * ((∑ k ∈ S, (pred j k - y k) ^ 2) / (S.card : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum, mul_div_assoc]
      have hswap2 : (∑ k ∈ S, ∑ j ∈ M, w j * (pred j k - convexFuse M w (fun j => pred j k)) ^ 2) /
            (S.card : ℝ) =
          ∑ j ∈ M, w j * ((∑ k ∈ S, (pred j k - convexFuse M w (fun j => pred j k)) ^ 2) /
            (S.card : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hswap1, hswap2]
    refine ⟨hdecomp, ?_, ?_⟩
    · have hdiv_nn : 0 ≤ ∑ j ∈ M, w j * datasetMSD S (pred j)
          (fun k => convexFuse M w (fun j => pred j k)) :=
        Finset.sum_nonneg (fun j hj => mul_nonneg (hw_nn j hj) (datasetMSD_nonneg S _ _))
      linarith
    · unfold datasetMAE
      have hpt_abs : ∀ k ∈ S,
          |convexFuse M w (fun j => pred j k) - y k| ≤ ∑ j ∈ M, w j * |pred j k - y k| := by
        intro k _
        unfold convexFuse
        have hsub : (∑ j ∈ M, w j * pred j k) - y k = ∑ j ∈ M, w j * (pred j k - y k) := by
          have hy : y k = (∑ j ∈ M, w j) * y k := by rw [hw_sum, one_mul]
          conv_lhs => rw [hy, Finset.sum_mul]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsub]
        calc |∑ j ∈ M, w j * (pred j k - y k)|
            ≤ ∑ j ∈ M, |w j * (pred j k - y k)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ M, w j * |pred j k - y k| := by
              refine Finset.sum_congr rfl (fun j hj => ?_)
              rw [abs_mul, abs_of_nonneg (hw_nn j hj)]
      have hsum_le : ∑ k ∈ S, |convexFuse M w (fun j => pred j k) - y k| ≤
          ∑ k ∈ S, ∑ j ∈ M, w j * |pred j k - y k| :=
        Finset.sum_le_sum hpt_abs
      have hdiv_le : (∑ k ∈ S, |convexFuse M w (fun j => pred j k) - y k|) / (S.card : ℝ) ≤
          (∑ k ∈ S, ∑ j ∈ M, w j * |pred j k - y k|) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right hsum_le (le_of_lt hcard_pos)
      have hswap : (∑ k ∈ S, ∑ j ∈ M, w j * |pred j k - y k|) / (S.card : ℝ) =
          ∑ j ∈ M, w j * ((∑ k ∈ S, |pred j k - y k|) / (S.card : ℝ)) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.mul_sum, mul_div_assoc]
      linarith
  · intro n S ySG y3D y _ hD
    dsimp only
    set A := datasetMSE S ySG y
    set B := datasetMSE S y3D y
    set D := datasetMSD S ySG y3D
    set wOpt := (D + B - A) / (2 * D)
    have hopt : ∀ w : ℝ,
        datasetMSE S (fun k => convexFuse2 wOpt (ySG k) (y3D k)) y ≤
          datasetMSE S (fun k => convexFuse2 w (ySG k) (y3D k)) y := by
      intro w
      rw [datasetMSE_convexFuse2_decomp S ySG y3D y wOpt,
          datasetMSE_convexFuse2_decomp S ySG y3D y w]
      have hsq : (w * A + (1 - w) * B - w * (1 - w) * D) -
          (wOpt * A + (1 - wOpt) * B - wOpt * (1 - wOpt) * D) = D * (w - wOpt) ^ 2 := by
        have h2D : 2 * D ≠ 0 := by linarith
        change (w * A + (1 - w) * B - w * (1 - w) * D) -
          (((D + B - A) / (2 * D)) * A + (1 - (D + B - A) / (2 * D)) * B -
            ((D + B - A) / (2 * D)) * (1 - (D + B - A) / (2 * D)) * D) =
          D * (w - (D + B - A) / (2 * D)) ^ 2
        field_simp [h2D]
        ring
      have hnn : 0 ≤ D * (w - wOpt) ^ 2 := mul_nonneg (le_of_lt hD) (sq_nonneg _)
      linarith
    refine ⟨hopt, ?_, ?_, ?_⟩
    · have h1 := hopt 1
      have heq : (fun k => convexFuse2 1 (ySG k) (y3D k)) = ySG := by
        ext k; unfold convexFuse2; ring
      rw [heq] at h1
      exact h1
    · have h0 := hopt 0
      have heq : (fun k => convexFuse2 0 (ySG k) (y3D k)) = y3D := by
        ext k; unfold convexFuse2; ring
      rw [heq] at h0
      exact h0
    · have h2D : 0 < 2 * D := by linarith
      rw [abs_le]
      constructor
      · rintro ⟨hge0, hle1⟩
        have hnum_ge : 0 ≤ D + B - A := (div_nonneg_iff.mp hge0).resolve_right
          (by intro h; linarith) |>.1
        have hnum_le : D + B - A ≤ 2 * D := (div_le_one h2D).mp hle1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨div_nonneg (by linarith) (le_of_lt h2D), (div_le_one h2D).mpr (by linarith)⟩

end BioProblems.Proofs.DeepFusionBindingAffinity
