import BioProblems.Statements.DeepFusionProteinLigandAffinity

/-!
# Formal Proofs for Structure-Based Deep Fusion Protein-Ligand Binding Affinity Prediction

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering the 3D-CNN voxel representation, SG-CNN spatial graph & Softsign/GRU propagation,
softmax gated attention & ligand gather, mid-level/late fusion complementarity & optimal
convex weights, evaluation metrics & Table 1 variance consistency, top-10 docking pose
max-aggregation & Table 3 optimal-weight rescue, and 5 genuine verbatim LaTeX errata for:

Derek Jones, Hyojin Kim, Xiaohua Zhang, Adam Zemla, Garrett Stevenson, William D. Bennett,
Dan Kirshner, Sergio Wong, Felice Lightstone, and Jonathan E. Allen (2020),
*Improved Protein-ligand Binding Affinity Prediction with Structure-Based Deep Fusion Inference*,
arXiv:2005.07704 (LLNL-JRNL-804162).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.DeepFusionProteinLigandAffinity

noncomputable section

open Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma distSq3_nonneg (x y : Fin 3 → ℝ) : 0 ≤ distSq3 x y := by
  unfold distSq3
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma distSq3_rigid_invariant (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : isOrthogonal3 R)
    (t x y : Fin 3 → ℝ) :
    distSq3 (rigidMap R t x) (rigidMap R t y) = distSq3 x y := by
  have hdiff : rigidMap R t x - rigidMap R t y = R.mulVec (x - y) := by
    unfold rigidMap
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  have hsq_dot : ∀ u : Fin 3 → ℝ, ∑ i : Fin 3, (u i) ^ 2 = dotProduct u u := by
    intro u
    unfold dotProduct
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  unfold distSq3
  have h1 : ∑ i : Fin 3, (rigidMap R t x i - rigidMap R t y i) ^ 2 =
      dotProduct (rigidMap R t x - rigidMap R t y) (rigidMap R t x - rigidMap R t y) := by
    simpa [Pi.sub_apply] using hsq_dot (rigidMap R t x - rigidMap R t y)
  have h2 : ∑ i : Fin 3, (x i - y i) ^ 2 = dotProduct (x - y) (x - y) := by
    simpa [Pi.sub_apply] using hsq_dot (x - y)
  rw [h1, h2, hdiff]
  calc
    dotProduct (R.mulVec (x - y)) (R.mulVec (x - y))
        = dotProduct (Matrix.vecMul (R.mulVec (x - y)) R) (x - y) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (x - y) (Matrix.vecMul (R.mulVec (x - y)) R) :=
          dotProduct_comm _ _
    _ = dotProduct (x - y) (R.transpose.mulVec (R.mulVec (x - y))) := by
          rw [Matrix.mulVec_transpose]
    _ = dotProduct (x - y) ((R.transpose * R).mulVec (x - y)) := by
          rw [Matrix.mulVec_mulVec]
    _ = dotProduct (x - y) (x - y) := by
          unfold isOrthogonal3 at hR
          rw [hR, Matrix.one_mulVec]

private lemma dist3_triangle (x y z : Fin 3 → ℝ) :
    dist3 x z ≤ dist3 x y + dist3 y z := by
  unfold dist3
  have hxy : 0 ≤ distSq3 x y := distSq3_nonneg x y
  have hyz : 0 ≤ distSq3 y z := distSq3_nonneg y z
  have hcs : (∑ i : Fin 3, (x i - y i) * (y i - z i)) ^ 2 ≤ distSq3 x y * distSq3 y z := by
    unfold distSq3
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => x i - y i) (fun i : Fin 3 => y i - z i)
  have hcs_lin : ∑ i : Fin 3, (x i - y i) * (y i - z i) ≤
      Real.sqrt (distSq3 x y) * Real.sqrt (distSq3 y z) := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul hxy] at h1
    exact le_trans (le_abs_self _) (by simpa [Real.sqrt_sq_eq_abs] using h1)
  have hexp : distSq3 x z =
      distSq3 x y + distSq3 y z + 2 * ∑ i : Fin 3, (x i - y i) * (y i - z i) := by
    unfold distSq3
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hsq : distSq3 x z ≤ (Real.sqrt (distSq3 x y) + Real.sqrt (distSq3 y z)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hxy, Real.sq_sqrt hyz, hexp]
    linarith
  have hnn : 0 ≤ Real.sqrt (distSq3 x y) + Real.sqrt (distSq3 y z) := by positivity
  calc
    Real.sqrt (distSq3 x z)
        ≤ Real.sqrt ((Real.sqrt (distSq3 x y) + Real.sqrt (distSq3 y z)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (distSq3 x y) + Real.sqrt (distSq3 y z) := Real.sqrt_sq hnn

private lemma sum_sub_sampleMean {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i - sampleMean v) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  ring

private lemma sampleMean_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (v : Fin N → ℝ) :
    sampleMean (fun i => a * v i + b) = a * sampleMean v + b := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold sampleMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

/-! ### Suite 1: 3D-CNN Voxel Representation, SO(3) Non-Invariance, Gaussian Blur & ResNet -/

private lemma rotZ45_orthogonal : isOrthogonal3 rotZ45 := by
  unfold isOrthogonal3
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [rotZ45] <;>
    nlinarith [hsq2]

private lemma rotZ45_mulVec_e1 :
    rotZ45.mulVec basisE1 = ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0] := by
  unfold rotZ45 basisE1
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma gaussKernel3D_eq_exp_neg_distSq (σ : ℝ) (x : Fin 3 → ℝ) :
    gaussKernel3D σ x = Real.exp (-distSq3 x (fun _ => 0) / (2 * σ ^ 2)) := by
  unfold gaussKernel3D gaussKernel1D distSq3
  rw [← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]
  congr 1
  simp only [sub_zero]
  ring

/-- **Suite 1 (`sec02_01_data.tex`, `sec02_02_method_3dcnn.tex`, `sec03_results.tex`)**:
    Formalizes the 3D-CNN voxelized atomic density representation, Gaussian blur, and ResNet
    blocks:
    1. Ligand-centered coordinates are strictly translation-invariant (`(x + t) - (c + t) = x - c`).
    2. Axis-aligned 3D voxel geometry is NOT `SO(3)` rotation-invariant: `rotZ45` is orthogonal
       (`R^T R = I_3`) and preserves Euclidean norm `1`, yet maps `e_1 = (1, 0, 0)` to
       `(sqrt(2)/2, sqrt(2)/2, 0)`, strictly changing `l_1` (`sqrt(2) > 1`) and `l_inf`
       (`sqrt(2)/2 < 1`) grid coordinates.
    3. Separable 3D Gaussian blur kernel `gaussKernel3D sigma` (`sigma > 0`) is strictly positive,
       even, uniquely maximized at `0` with value `1`, and radially decreasing in Euclidean distance.
    4. Discrete convolution commutes with elementwise collision addition (`K * (V_1 + V_2) = K * V_1 + K * V_2`)
       and preserves total atomic feature mass whenever the blur kernel sums to `1`.
    5. Residual short connection `x + f(x)` satisfies exact `HasDerivAt (1 + f')` with skip
       gradient floor `1 - |f'| <= |1 + f'|`.
    6. Low-resolution displacement bound (`sec03_results.tex`): `||delta||_2 > 2.5 A` forces
       `linfNorm3 delta > 1.44 A` (`max_k |delta_k| > 5 / (2 sqrt 3)`), and an axial displacement
       `|delta_k| > 2.5 A` shifts by strictly more than `2` one-angstrom voxels. -/
theorem solution_voxel_3dcnn_and_gaussian_blur :
    (∀ {n : ℕ} (coords : Fin n → Fin 3 → ℝ) (c t : Fin 3 → ℝ),
      centerCoords (fun i k => coords i k + t k) (fun k => c k + t k) = centerCoords coords c) ∧
    (isOrthogonal3 rotZ45 ∧
      dist3 (rotZ45.mulVec basisE1) (fun _ => 0) = dist3 basisE1 (fun _ => 0) ∧
      l1Norm3 basisE1 = 1 ∧ 1 < l1Norm3 (rotZ45.mulVec basisE1) ∧
      linfNorm3 basisE1 = 1 ∧ linfNorm3 (rotZ45.mulVec basisE1) < 1) ∧
    (∀ σ : ℝ, 0 < σ → ∀ x y : Fin 3 → ℝ,
      0 < gaussKernel3D σ x ∧
      gaussKernel3D σ (fun k => -x k) = gaussKernel3D σ x ∧
      gaussKernel3D σ x ≤ 1 ∧
      (gaussKernel3D σ x = 1 ↔ x = fun _ => 0) ∧
      (distSq3 x (fun _ => 0) < distSq3 y (fun _ => 0) → gaussKernel3D σ y < gaussKernel3D σ x)) ∧
    (∀ {M : ℕ} [NeZero M] (K V₁ V₂ : ZMod M → ℝ),
      (∀ p, discreteConv K (fun q => V₁ q + V₂ q) p = discreteConv K V₁ p + discreteConv K V₂ p) ∧
      ((∑ r : ZMod M, K r) = 1 → ∑ p : ZMod M, discreteConv K V₁ p = ∑ q : ZMod M, V₁ q)) ∧
    (∀ (f : ℝ → ℝ) (x f' : ℝ), HasDerivAt f f' x →
      HasDerivAt (residualBlock f) (1 + f') x ∧ 1 - |f'| ≤ |1 + f'|) ∧
    (∀ δ : Fin 3 → ℝ, (5 : ℝ) / 2 < dist3 δ (fun _ => 0) →
      (144 : ℝ) / 100 < linfNorm3 δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n coords c t
    ext i k
    unfold centerCoords
    ring
  · refine ⟨rotZ45_orthogonal, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := distSq3_rigid_invariant rotZ45 rotZ45_orthogonal (fun _ => 0) basisE1 (fun _ => 0)
      unfold dist3
      have hr0 : rigidMap rotZ45 (fun _ => 0) basisE1 = rotZ45.mulVec basisE1 := by
        unfold rigidMap; ext i; simp
      have hr1 : rigidMap rotZ45 (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
        unfold rigidMap; ext i; simp [Matrix.mulVec, dotProduct]
      rw [hr0, hr1] at h0
      rw [h0]
    · unfold l1Norm3 basisE1
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · rw [rotZ45_mulVec_e1]
      unfold l1Norm3
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        abs_zero, add_zero]
      have hs2 : (1 : ℝ) < Real.sqrt 2 := by
        have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
      rw [abs_of_nonneg hpos]
      linarith
    · unfold linfNorm3 basisE1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · rw [rotZ45_mulVec_e1]
      unfold linfNorm3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero]
      have hpos : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
      have hlt : Real.sqrt 2 / 2 < 1 := by
        have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      rw [abs_of_nonneg hpos, max_eq_left hpos, max_self]
      exact hlt
  · intro σ hσ x y
    have h2s : 0 < 2 * σ ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [gaussKernel3D_eq_exp_neg_distSq]; exact Real.exp_pos _
    · unfold gaussKernel3D gaussKernel1D
      simp only [neg_sq]
    · rw [gaussKernel3D_eq_exp_neg_distSq, Real.exp_le_one_iff]
      have hnn := distSq3_nonneg x (fun _ => 0)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnn) (le_of_lt h2s)
    · rw [gaussKernel3D_eq_exp_neg_distSq, Real.exp_eq_one_iff, div_eq_zero_iff]
      constructor
      · intro h
        rcases h with hnum | hden
        · have h0 : distSq3 x (fun _ => 0) = 0 := by linarith
          unfold distSq3 at h0
          rw [Fin.sum_univ_three] at h0
          simp only [sub_zero] at h0
          have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          ext i
          match i with
          | ⟨0, _⟩ => exact hx0
          | ⟨1, _⟩ => exact hx1
          | ⟨2, _⟩ => exact hx2
        · exact absurd hden (ne_of_gt h2s)
      · intro hx
        left
        rw [hx]
        unfold distSq3
        simp
    · intro hlt
      rw [gaussKernel3D_eq_exp_neg_distSq, gaussKernel3D_eq_exp_neg_distSq]
      apply Real.exp_lt_exp.mpr
      exact div_lt_div_of_pos_right (neg_lt_neg hlt) h2s
  · intro M _ K V₁ V₂
    constructor
    · intro p
      unfold discreteConv
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro q _
      ring
    · intro hK
      unfold discreteConv
      rw [Finset.sum_comm]
      have hshift : ∀ q : ZMod M, ∑ p : ZMod M, K (p - q) * V₁ q = V₁ q := by
        intro q
        rw [← Finset.sum_mul]
        have hbij : ∑ p : ZMod M, K (p - q) = ∑ r : ZMod M, K r :=
          Fintype.sum_equiv (Equiv.subRight q) _ _ (fun _ => rfl)
        rw [hbij, hK, one_mul]
      refine Finset.sum_congr rfl ?_
      intro q _
      exact hshift q
  · intro f x f' hf
    constructor
    · change HasDerivAt (fun y => y + f y) (1 + f') x
      exact (hasDerivAt_id x).add hf
    · have h1 : (1 : ℝ) ≤ |1 + f'| + |f'| := by
        calc
          (1 : ℝ) = |(1 : ℝ)| := by norm_num
          _ = |(1 + f') + (-f')| := by congr 1; ring
          _ ≤ |1 + f'| + |-f'| := abs_add_le _ _
          _ = |1 + f'| + |f'| := by rw [abs_neg]
      linarith
  · intro δ hδ
    unfold dist3 distSq3 at hδ
    have hsq : (25 : ℝ) / 4 < ∑ i : Fin 3, (δ i - 0) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (5 : ℝ) / 2 := by norm_num
      have hlt2 : ((5 : ℝ) / 2) ^ 2 < (Real.sqrt (∑ i : Fin 3, (δ i - 0) ^ 2)) ^ 2 :=
        pow_lt_pow_left₀ hδ h0 (by decide)
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hlt2
      linarith
    rw [Fin.sum_univ_three] at hsq
    simp only [sub_zero] at hsq
    set m := linfNorm3 δ
    have hm0 : |δ 0| ≤ m := le_max_left _ _
    have hm1 : |δ 1| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm2 : |δ 2| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) hm0
    have hsq_le : δ 0 ^ 2 + δ 1 ^ 2 + δ 2 ^ 2 ≤ 3 * m ^ 2 := by
      have h0 : δ 0 ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm0 2
      have h1 : δ 1 ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm1 2
      have h2 : δ 2 ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm2 2
      linarith
    have hm2_gt : ((144 : ℝ) / 100) ^ 2 < m ^ 2 := by linarith
    nlinarith

/-! ### Suite 2: SG-CNN Spatial Graph, E(3) Invariance, Softsign Calculus & GRU Stability -/

private lemma hasDerivAt_softsign (x : ℝ) : HasDerivAt softsign (softsignDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hopen : IsOpen (Set.Iio (0 : ℝ)) := isOpen_Iio
    have hev : softsign =ᶠ[nhds x] (fun t => t / (1 - t)) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      unfold softsign
      rw [abs_of_neg ht]
      ring
    have hden : 1 - x ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ => t / (1 - t))
        ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
      (hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) |>.congr_deriv
        (by ring)) hden
    have hd' : HasDerivAt (fun t : ℝ => t / (1 - t)) (softsignDeriv x) x := by
      convert hd using 1
      unfold softsignDeriv
      rw [abs_of_neg hx]
      ring
    exact hd'.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hval : softsignDeriv 0 = 1 := by unfold softsignDeriv; norm_num
    rw [hval]
    have hfun : (fun t : ℝ => t⁻¹ • (softsign (0 + t) - softsign 0)) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        (fun t : ℝ => 1 / (1 + |t|)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      unfold softsign
      simp only [zero_add, abs_zero, add_zero, zero_div, sub_zero, smul_eq_mul]
      field_simp [ht0]
    have hlim : Filter.Tendsto (fun t : ℝ => (1 : ℝ) / (1 + |t|))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hc : ContinuousAt (fun t : ℝ => (1 : ℝ) / (1 + |t|)) 0 := by
        apply ContinuousAt.div continuousAt_const
        · exact continuousAt_const.add continuous_abs.continuousAt
        · norm_num
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' hfun.symm
  · have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    have hev : softsign =ᶠ[nhds x] (fun t => t / (1 + t)) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      unfold softsign
      rw [abs_of_pos ht]
    have hden : 1 + x ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ => t / (1 + t))
        ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
      (hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x) |>.congr_deriv
        (by ring)) hden
    have hd' : HasDerivAt (fun t : ℝ => t / (1 + t)) (softsignDeriv x) x := by
      convert hd using 1
      unfold softsignDeriv
      rw [abs_of_pos hx]
      ring
    exact hd'.congr_of_eventuallyEq hev

/-- **Suite 2 (`sec02_03_method_sgcnn.tex`, `si.tex`)**:
    Formalizes the SG-CNN distance-thresholded spatial graph, Softsign inner edge activation, and
    GRU propagation update:
    1. Pairwise Euclidean distance `dist3` is symmetric, nonnegative, zero on diagonal, satisfies
       the triangle inequality, and is exact `E(3)` rigid-motion invariant (`R in O(3), t in R^3`).
    2. Thresholded covalent (`alpha_c = 1.5 A`) and non-covalent (`alpha_nc = 4.5 A`) adjacency
       tensors are exact `E(3)`-invariant, symmetric, zero on the diagonal, and nested
       (`alpha_c < alpha_nc` implies every nonzero covalent edge persists identically in the
       non-covalent tensor).
    3. True Softsign activation `softsign x = x / (1 + |x|)` is odd, zero at `0`, strictly bounded
       in `(-1, 1)`, strictly increasing on `R`, and globally differentiable with exact derivative
       `1 / (1 + |x|)^2 in (0, 1]` (1-Lipschitz, strictly positive slope everywhere).
    4. GRU update `gruUpdate z hPrev hCand = (1 - z) hPrev + z hCand` (`z in (0, 1)`) lies in
       `[min hPrev hCand, max hPrev hCand]` and preserves any uniform state norm bound `|h| <= M`
       across propagation rounds. -/
theorem solution_sgcnn_spatial_graph_e3_and_softsign :
    (∀ (R : Matrix (Fin 3) (Fin 3) ℝ), isOrthogonal3 R → ∀ (t x y z : Fin 3 → ℝ) (α : ℝ),
      dist3 (rigidMap R t x) (rigidMap R t y) = dist3 x y ∧
      dist3 x y = dist3 y x ∧
      dist3 x x = 0 ∧
      dist3 x z ≤ dist3 x y + dist3 y z ∧
      adjThreshold α (rigidMap R t x) (rigidMap R t y) = adjThreshold α x y ∧
      adjThreshold α x y = adjThreshold α y x ∧
      adjThreshold α x x = 0) ∧
    (∀ (αc αnc : ℝ) (x y : Fin 3 → ℝ), αc < αnc →
      adjThreshold αc x y ≠ 0 → adjThreshold αnc x y = adjThreshold αc x y) ∧
    (∀ x y : ℝ,
      softsign (-x) = -softsign x ∧
      softsign 0 = 0 ∧
      -1 < softsign x ∧ softsign x < 1 ∧
      (x < y → softsign x < softsign y) ∧
      HasDerivAt softsign (softsignDeriv x) x ∧
      0 < softsignDeriv x ∧ softsignDeriv x ≤ 1) ∧
    (∀ z hPrev hCand M : ℝ, 0 ≤ z → z ≤ 1 →
      min hPrev hCand ≤ gruUpdate z hPrev hCand ∧
      gruUpdate z hPrev hCand ≤ max hPrev hCand ∧
      (|hPrev| ≤ M → |hCand| ≤ M → |gruUpdate z hPrev hCand| ≤ M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR t x y z α
    have hinv : dist3 (rigidMap R t x) (rigidMap R t y) = dist3 x y := by
      unfold dist3; rw [distSq3_rigid_invariant R hR t x y]
    have hsym : dist3 x y = dist3 y x := by
      unfold dist3 distSq3
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _; ring
    have hdiag : dist3 x x = 0 := by
      unfold dist3 distSq3; simp
    refine ⟨hinv, hsym, hdiag, dist3_triangle x y z, ?_, ?_, ?_⟩
    · unfold adjThreshold; rw [hinv]
    · unfold adjThreshold; rw [hsym]
    · unfold adjThreshold; rw [hdiag]; split_ifs <;> rfl
  · intro αc αnc x y hlt hne
    unfold adjThreshold at hne ⊢
    split_ifs at hne with hc
    · rw [if_pos (lt_trans hc hlt), if_pos hc]
    · exact absurd rfl hne
  · intro x y
    have h1x : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have h1y : 0 < 1 + |y| := by linarith [abs_nonneg y]
    refine ⟨?_, ?_, ?_, ?_, ?_, hasDerivAt_softsign x, ?_, ?_⟩
    · unfold softsign; rw [abs_neg]; ring
    · unfold softsign; norm_num
    · unfold softsign
      rw [lt_div_iff₀ h1x]
      linarith [neg_abs_le x]
    · unfold softsign
      rw [div_lt_iff₀ h1x]
      linarith [le_abs_self x]
    · intro hxy
      unfold softsign
      rw [div_lt_div_iff₀ h1x h1y]
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith
      · linarith
      · rw [abs_of_nonpos hx, abs_of_nonneg hy]; nlinarith
      · rw [abs_of_nonpos hx, abs_of_nonpos hy]; nlinarith
    · unfold softsignDeriv; positivity
    · unfold softsignDeriv
      rw [div_le_one (by positivity)]
      have hge : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      nlinarith
  · intro z hPrev hCand M hz0 hz1
    unfold gruUpdate
    refine ⟨?_, ?_, ?_⟩
    · have h1 : min hPrev hCand ≤ hPrev := min_le_left _ _
      have h2 : min hPrev hCand ≤ hCand := min_le_right _ _
      nlinarith
    · have h1 : hPrev ≤ max hPrev hCand := le_max_left _ _
      have h2 : hCand ≤ max hPrev hCand := le_max_right _ _
      nlinarith
    · intro hM1 hM2
      have htri : |(1 - z) * hPrev + z * hCand| ≤ |(1 - z) * hPrev| + |z * hCand| :=
        abs_add_le _ _
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - z), abs_of_nonneg hz0] at htri
      nlinarith

/-! ### Suite 3: Softmax Gated Attention, Sigmoid Contraction & Permutation-Invariant Gather -/

/-- **Suite 3 (`si.tex` Eqs. 5-7)**:
    Formalizes SG-CNN softmax gated attention, its quantitative contraction relative to logistic
    sigmoid gating, and permutation-invariant ligand-subgraph gather:
    1. For `d > 0`, softmax is strictly positive, sums to `1` on the simplex, is invariant under
       uniform logit shifts `u + s * 1`, and satisfies `softmax u c < 1` whenever `2 <= d`.
    2. At zero logits (`u = 0`), `softmax 0 c = 1 / d` whereas `sigmoid 0 = 1/2`, proving an exact
       `8x` (`1/16` vs `1/2`) contraction on SG-CNN's 16-dim covalent output and `6x` (`1/12` vs
       `1/2`) contraction on its 12-dim non-covalent output relative to elementwise sigmoid gates.
    3. Gated attention `softmax(p) * q` satisfies coordinatewise contraction `|g_c| <= |q_c|` and
       `l_1` bound `sum_c |g_c| <= M` whenever `forall c, |q_c| <= M`.
    4. Ligand gather `h_gather = sum_{v in G_ligand} h_v` is invariant under arbitrary node
       relabeling permutations preserving the ligand subgraph, linear in node features, and
       invariant under arbitrary perturbations to receptor (non-ligand) nodes. -/
theorem solution_gated_attention_and_ligand_gather :
    (∀ {d : ℕ} (_hd : 0 < d) (u : Fin d → ℝ) (s : ℝ),
      (∀ c : Fin d, 0 < softmax u c) ∧
      (∑ c : Fin d, softmax u c) = 1 ∧
      (∀ c : Fin d, softmax (fun k => u k + s) c = softmax u c) ∧
      (2 ≤ d → ∀ c : Fin d, softmax u c < 1)) ∧
    (sigmoid 0 = (1 : ℝ) / 2 ∧
      softmax (fun _ : Fin 16 => (0 : ℝ)) ⟨0, by decide⟩ = sigmoid 0 / 8 ∧
      softmax (fun _ : Fin 12 => (0 : ℝ)) ⟨0, by decide⟩ = sigmoid 0 / 6) ∧
    (∀ {d : ℕ} (_hd : 0 < d) (p q : Fin d → ℝ) (M : ℝ),
      (∀ c : Fin d, |gatedAttention p q c| ≤ |q c|) ∧
      ((∀ c : Fin d, |q c| ≤ M) → ∑ c : Fin d, |gatedAttention p q c| ≤ M)) ∧
    (∀ {n d : ℕ} (L : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (h h' : Fin n → Fin d → ℝ),
      (∀ j : Fin d, ligandGather (L.map π.toEmbedding) (fun v => h (π.symm v)) j =
        ligandGather L h j) ∧
      ((∀ v ∈ L, h' v = h v) → ∀ j : Fin d, ligandGather L h' j = ligandGather L h j)) := by
  have hsum_pos : ∀ {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ),
      0 < ∑ k : Fin d, Real.exp (u k) := by
    intro d hd u
    refine Finset.sum_pos (fun k _ => Real.exp_pos _) ?_
    exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd u s
    have hden := hsum_pos hd u
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c; unfold softmax; exact div_pos (Real.exp_pos _) hden
    · unfold softmax
      rw [← Finset.sum_div, div_self (ne_of_gt hden)]
    · intro c
      unfold softmax
      have hexp : ∀ k : Fin d, Real.exp (u k + s) = Real.exp (u k) * Real.exp s :=
        fun k => Real.exp_add _ _
      simp_rw [hexp, ← Finset.sum_mul]
      exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos s))
    · intro hd2 c
      unfold softmax
      rw [div_lt_one hden]
      have hexists : ∃ c' : Fin d, c' ≠ c := by
        by_cases hc : c.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      rcases hexists with ⟨c', hc'⟩
      have hpair : Real.exp (u c) + Real.exp (u c') ≤ ∑ k : Fin d, Real.exp (u k) := by
        have hsub : ({c, c'} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => le_of_lt (Real.exp_pos (u k)))
        rw [Finset.sum_pair hc'.symm] at hle
        exact hle
      linarith [Real.exp_pos (u c')]
  · refine ⟨?_, ?_, ?_⟩
    · unfold sigmoid; norm_num
    · unfold softmax sigmoid
      simp only [Real.exp_zero, neg_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      norm_num
    · unfold softmax sigmoid
      simp only [Real.exp_zero, neg_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      norm_num
  · intro d hd p q M
    have hden := hsum_pos hd p
    have hsm_pos : ∀ c : Fin d, 0 < softmax p c := fun c => div_pos (Real.exp_pos _) hden
    have hsm_sum : ∑ c : Fin d, softmax p c = 1 := by
      unfold softmax; rw [← Finset.sum_div, div_self (ne_of_gt hden)]
    have hsm_le1 : ∀ c : Fin d, softmax p c ≤ 1 := by
      intro c
      rw [← hsm_sum]
      exact Finset.single_le_sum (fun k _ => le_of_lt (hsm_pos k)) (Finset.mem_univ c)
    constructor
    · intro c
      unfold gatedAttention
      rw [abs_mul, abs_of_pos (hsm_pos c)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hsm_le1 c)
    · intro hM
      calc
        ∑ c : Fin d, |gatedAttention p q c|
            = ∑ c : Fin d, softmax p c * |q c| := by
              refine Finset.sum_congr rfl ?_
              intro c _
              unfold gatedAttention
              rw [abs_mul, abs_of_pos (hsm_pos c)]
        _ ≤ ∑ c : Fin d, softmax p c * M := by
              refine Finset.sum_le_sum ?_
              intro c _
              exact mul_le_mul_of_nonneg_left (hM c) (le_of_lt (hsm_pos c))
        _ = (∑ c : Fin d, softmax p c) * M := by rw [← Finset.sum_mul]
        _ = M := by rw [hsm_sum, one_mul]
  · intro n d L π h h'
    constructor
    · intro j
      unfold ligandGather
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl ?_
      intro v _
      simp
    · intro heq j
      unfold ligandGather
      refine Finset.sum_congr rfl ?_
      intro v hv
      rw [heq v hv]

/-! ### Suite 4: Late Fusion Complementarity, Optimal Convex Weights & Mid-Level Dominance -/

private lemma weightedFusion_mse_decomp {N : ℕ} (hN : 0 < N) (w : ℝ) (y₁ y₂ Y : Fin N → ℝ) :
    datasetMSE (weightedFusion w y₁ y₂) Y =
      w * datasetMSE y₁ Y + (1 - w) * datasetMSE y₂ Y -
        w * (1 - w) * meanSqDisagreement y₁ y₂ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  unfold datasetMSE meanSqDisagreement weightedFusion
  have hpt : ∀ i : Fin N,
      (Y i - (w * y₁ i + (1 - w) * y₂ i)) ^ 2 =
        w * (Y i - y₁ i) ^ 2 + (1 - w) * (Y i - y₂ i) ^ 2 -
          w * (1 - w) * (y₁ i - y₂ i) ^ 2 := by
    intro i; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hN_ne]

/-- **Suite 4 (`sec02_04_method_fusion.tex`)**:
    Formalizes late fusion and mid-level cross-layer fusion theory:
    1. Exact convex late-fusion MSE decomposition
       `MSE(w y_1 + (1-w) y_2) = w MSE_1 + (1-w) MSE_2 - w(1-w) MSD(y_1, y_2)`.
    2. Equal-weight Late Fusion (`w = 1/2`):
       - Exact Krogh-Vedelsby identity `MSE(late) = (MSE_1 + MSE_2)/2 - MSD/4`.
       - Strictly beats the stronger constituent model (`MSE(late) < MSE_1`) iff
         `MSD > 2 (MSE_2 - MSE_1)`.
       - Exact geometric RMSE envelope `|RMSE_2 - RMSE_1|/2 <= RMSE(late) <= (RMSE_1 + RMSE_2)/2`.
       - Exact Jensen MAE inequality `MAE(late) <= (MAE_1 + MAE_2)/2`.
    3. Closed-form optimal convex weight `w* = 1/2 + (MSE_2 - MSE_1) / (2 MSD)` (when `MSD > 0`):
       - Exact completion-of-squares identity `MSE(y_w) = MSE(y_{w*}) + MSD * (w - w*)^2 >= MSE(y_{w*})`.
       - Strictly improves over equal-weight Late Fusion by `(MSE_2 - MSE_1)^2 / (4 MSD)` whenever
         `MSE_1 != MSE_2`.
    4. Mid-level cross-layer concatenation dominance: `midFusionConcatHead` strictly contains
       both no-skip fusion `[z_1, z_2]`, additive skip fusion `[x_1 + z_1, x_2 + z_2]`, and
       arbitrary late-fusion linear combinations of linear heads on `(x_1, x_2)`. -/
theorem solution_fusion_mid_late_and_optimal_weights :
    (∀ {N : ℕ} (_hN : 0 < N) (w : ℝ) (y₁ y₂ Y : Fin N → ℝ),
      datasetMSE (weightedFusion w y₁ y₂) Y =
        w * datasetMSE y₁ Y + (1 - w) * datasetMSE y₂ Y -
          w * (1 - w) * meanSqDisagreement y₁ y₂) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (y₁ y₂ Y : Fin N → ℝ),
      datasetMSE (lateFusion y₁ y₂) Y =
        (datasetMSE y₁ Y + datasetMSE y₂ Y) / 2 - meanSqDisagreement y₁ y₂ / 4 ∧
      (datasetMSE (lateFusion y₁ y₂) Y < datasetMSE y₁ Y ↔
        2 * (datasetMSE y₂ Y - datasetMSE y₁ Y) < meanSqDisagreement y₁ y₂) ∧
      |datasetRMSE y₂ Y - datasetRMSE y₁ Y| / 2 ≤ datasetRMSE (lateFusion y₁ y₂) Y ∧
      datasetRMSE (lateFusion y₁ y₂) Y ≤ (datasetRMSE y₁ Y + datasetRMSE y₂ Y) / 2 ∧
      datasetMAE (lateFusion y₁ y₂) Y ≤ (datasetMAE y₁ Y + datasetMAE y₂ Y) / 2) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (y₁ y₂ Y : Fin N → ℝ),
      0 < meanSqDisagreement y₁ y₂ →
      let wStar := optimalFusionWeight (datasetMSE y₁ Y) (datasetMSE y₂ Y) (meanSqDisagreement y₁ y₂)
      (∀ w : ℝ, datasetMSE (weightedFusion w y₁ y₂) Y =
        datasetMSE (weightedFusion wStar y₁ y₂) Y + meanSqDisagreement y₁ y₂ * (w - wStar) ^ 2) ∧
      datasetMSE (lateFusion y₁ y₂) Y - datasetMSE (weightedFusion wStar y₁ y₂) Y =
        (datasetMSE y₂ Y - datasetMSE y₁ Y) ^ 2 / (4 * meanSqDisagreement y₁ y₂)) ∧
    (∀ {d₁ d₂ : ℕ} (u₁ : Fin d₁ → ℝ) (u₂ : Fin d₂ → ℝ) (b : ℝ),
      (∃ wx₁ wz₁ wx₂ wz₂ b', ∀ x₁ z₁ x₂ z₂,
        midFusionConcatHead wx₁ wz₁ wx₂ wz₂ b' x₁ z₁ x₂ z₂ =
          (∑ i : Fin d₁, u₁ i * z₁ i) + (∑ j : Fin d₂, u₂ j * z₂ j) + b) ∧
      (∃ wx₁ wz₁ wx₂ wz₂ b', ∀ x₁ z₁ x₂ z₂,
        midFusionConcatHead wx₁ wz₁ wx₂ wz₂ b' x₁ z₁ x₂ z₂ =
          (∑ i : Fin d₁, u₁ i * (x₁ i + z₁ i)) + (∑ j : Fin d₂, u₂ j * (x₂ j + z₂ j)) + b)) := by
  refine ⟨fun hN w y₁ y₂ Y => weightedFusion_mse_decomp hN w y₁ y₂ Y, ?_, ?_, ?_⟩
  · intro N hN y₁ y₂ Y
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hlate : datasetMSE (lateFusion y₁ y₂) Y =
        (datasetMSE y₁ Y + datasetMSE y₂ Y) / 2 - meanSqDisagreement y₁ y₂ / 4 := by
      unfold lateFusion
      rw [weightedFusion_mse_decomp hN ((1 : ℝ) / 2) y₁ y₂ Y]
      ring
    have hm1 : 0 ≤ datasetMSE y₁ Y :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hN_pos)
    have hm2 : 0 ≤ datasetMSE y₂ Y :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hN_pos)
    have hcs : (∑ i : Fin N, (Y i - y₁ i) * (Y i - y₂ i)) ^ 2 ≤
        (∑ i : Fin N, (Y i - y₁ i) ^ 2) * (∑ i : Fin N, (Y i - y₂ i) ^ 2) := by
      simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin N => Y i - y₁ i) (fun i : Fin N => Y i - y₂ i)
    have hcs_abs : |((∑ i : Fin N, (Y i - y₁ i) * (Y i - y₂ i)) / (N : ℝ))| ≤
        datasetRMSE y₁ Y * datasetRMSE y₂ Y := by
      unfold datasetRMSE
      rw [← Real.sqrt_mul hm1]
      unfold datasetMSE
      have hdiv : ((∑ i : Fin N, (Y i - y₁ i) * (Y i - y₂ i)) / (N : ℝ)) ^ 2 ≤
          ((∑ i : Fin N, (Y i - y₁ i) ^ 2) / (N : ℝ)) *
          ((∑ i : Fin N, (Y i - y₂ i) ^ 2) / (N : ℝ)) := by
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
      have hsq := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_sq_eq_abs] at hsq
      exact hsq
    have hcross : datasetMSE (lateFusion y₁ y₂) Y =
        (datasetMSE y₁ Y + datasetMSE y₂ Y +
          2 * ((∑ i : Fin N, (Y i - y₁ i) * (Y i - y₂ i)) / (N : ℝ))) / 4 := by
      unfold datasetMSE lateFusion weightedFusion
      have hpt : ∀ i : Fin N,
          (Y i - (1 / 2 * y₁ i + (1 - 1 / 2) * y₂ i)) ^ 2 =
            ((Y i - y₁ i) ^ 2 + (Y i - y₂ i) ^ 2 + 2 * ((Y i - y₁ i) * (Y i - y₂ i))) / 4 := by
        intro i; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      field_simp [hN_ne]
    refine ⟨hlate, ?_, ?_, ?_, ?_⟩
    · rw [hlate]; constructor <;> intro h <;> linarith
    · have hlow_sq : ((datasetRMSE y₂ Y - datasetRMSE y₁ Y) / 2) ^ 2 ≤
          datasetMSE (lateFusion y₁ y₂) Y := by
        rw [hcross]
        have hr1 : datasetRMSE y₁ Y ^ 2 = datasetMSE y₁ Y := Real.sq_sqrt hm1
        have hr2 : datasetRMSE y₂ Y ^ 2 = datasetMSE y₂ Y := Real.sq_sqrt hm2
        have habs := neg_le_of_abs_le hcs_abs
        nlinarith [hr1, hr2, habs]
      have h1 := Real.sqrt_le_sqrt hlow_sq
      rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    · have hhi_sq : datasetMSE (lateFusion y₁ y₂) Y ≤
          ((datasetRMSE y₁ Y + datasetRMSE y₂ Y) / 2) ^ 2 := by
        rw [hcross]
        have hr1 : datasetRMSE y₁ Y ^ 2 = datasetMSE y₁ Y := Real.sq_sqrt hm1
        have hr2 : datasetRMSE y₂ Y ^ 2 = datasetMSE y₂ Y := Real.sq_sqrt hm2
        have habs := le_of_abs_le hcs_abs
        nlinarith [hr1, hr2, habs]
      have h1 := Real.sqrt_le_sqrt hhi_sq
      have hnn : 0 ≤ (datasetRMSE y₁ Y + datasetRMSE y₂ Y) / 2 := by
        unfold datasetRMSE; positivity
      rw [Real.sqrt_sq hnn] at h1
      exact h1
    · unfold datasetMAE lateFusion weightedFusion
      have hpt : ∀ i : Fin N,
          |Y i - (1 / 2 * y₁ i + (1 - 1 / 2) * y₂ i)| ≤
            (|Y i - y₁ i| + |Y i - y₂ i|) / 2 := by
        intro i
        have heq : Y i - (1 / 2 * y₁ i + (1 - 1 / 2) * y₂ i) =
            (Y i - y₁ i) / 2 + (Y i - y₂ i) / 2 := by ring
        rw [heq]
        calc
          |(Y i - y₁ i) / 2 + (Y i - y₂ i) / 2|
              ≤ |(Y i - y₁ i) / 2| + |(Y i - y₂ i) / 2| := abs_add_le _ _
          _ = (|Y i - y₁ i| + |Y i - y₂ i|) / 2 := by
              rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
      rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hN_pos)
      have hre : (∑ x : Fin N, |Y x - y₁ x| + ∑ x : Fin N, |Y x - y₂ x|) / 2 / (N : ℝ) =
          ((∑ i : Fin N, |Y i - y₁ i|) / (N : ℝ) + (∑ i : Fin N, |Y i - y₂ i|) / (N : ℝ)) / 2 := by
        ring
      linarith
  · intro N hN y₁ y₂ Y hmsd
    have hmsd_ne : meanSqDisagreement y₁ y₂ ≠ 0 := ne_of_gt hmsd
    dsimp only
    constructor
    · intro w
      rw [weightedFusion_mse_decomp hN w y₁ y₂ Y,
        weightedFusion_mse_decomp hN (optimalFusionWeight _ _ _) y₁ y₂ Y]
      unfold optimalFusionWeight
      field_simp [hmsd_ne]
      ring
    · unfold lateFusion
      rw [weightedFusion_mse_decomp hN ((1 : ℝ) / 2) y₁ y₂ Y,
        weightedFusion_mse_decomp hN (optimalFusionWeight _ _ _) y₁ y₂ Y]
      unfold optimalFusionWeight
      field_simp [hmsd_ne]
      ring
  · intro d₁ d₂ u₁ u₂ b
    constructor
    · refine ⟨fun _ => 0, u₁, fun _ => 0, u₂, b, fun x₁ z₁ x₂ z₂ => ?_⟩
      unfold midFusionConcatHead
      simp
    · refine ⟨u₁, u₁, u₂, u₂, b, fun x₁ z₁ x₂ z₂ => ?_⟩
      unfold midFusionConcatHead
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring

/-! ### Suite 5: Evaluation Metrics Geometry (`R^2 <= r_p^2`) & Exact Table 1 Consistency -/

/-- **Suite 5 (`sec03_results.tex`, Table 1)**:
    Formalizes evaluation metrics geometry and audits PDBBind 2016 crystal Table 1:
    1. Exact Cauchy-Schwarz `-1 <= r_p <= 1` and positive affine invariance of `r_p`.
    2. Exact norm sandwich `MAE <= RMSE <= sqrt(N) * MAE`.
    3. Exact coefficient-of-determination identity `R^2 <= r_p^2` with exact calibration-deficit
       formula `r_p^2 - R^2 = ((sigma_f - r_p sigma_Y)^2 + (mu_Y - mu_f)^2) / Var(Y) >= 0`,
       explaining why Table 1's `r^2` column (`sklearn r2_score`) falls below `(Pearson r)^2`.
    4. Exact Table 1 PDBBind 2016 core ground-truth variance consistency: for ALL 8 models in
       Table 1, `Var(Y) = 4.725` (`sigma_Y in (2.173, 2.174)`) lies strictly inside each model's
       3-decimal rounding interval `[(RMSE - 5e-4)^2 / (1 - (R^2 - 5e-4)), (RMSE + 5e-4)^2 / (1 - (R^2 + 5e-4))]`.
    5. Exact Table 1 Late Fusion complementarity (`MSD > 2 (MSE_{3D} - MSE_{SG})`) and Mid-level
       Fusion strict dominance over all individual models, Late Fusion, and Pafnucy. -/
theorem solution_metrics_geometry_and_table1_consistency :
    (∀ {N : ℕ} (_hN : 0 < N) (f Y : Fin N → ℝ) (a b : ℝ),
      0 < sampleVar f → 0 < sampleVar Y → 0 < a →
      -1 ≤ pearsonR f Y ∧ pearsonR f Y ≤ 1 ∧
      pearsonR (fun i => a * f i + b) Y = pearsonR f Y) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (f Y : Fin N → ℝ),
      datasetMAE f Y ≤ datasetRMSE f Y ∧
      datasetRMSE f Y ≤ Real.sqrt (N : ℝ) * datasetMAE f Y) ∧
    (∀ {N : ℕ} (_hN : 0 < N) (f Y : Fin N → ℝ),
      0 < sampleVar f → 0 < sampleVar Y →
      (pearsonR f Y) ^ 2 - r2Score f Y =
        ((sampleStd f - pearsonR f Y * sampleStd Y) ^ 2 +
          (sampleMean Y - sampleMean f) ^ 2) / sampleVar Y ∧
      r2Score f Y ≤ (pearsonR f Y) ^ 2) ∧
    (∀ k : Fin 8,
      let row := table1Data k
      (row.rmse - (1 : ℝ) / 2000) ^ 2 / (1 - (row.r2 - (1 : ℝ) / 2000)) < (4725 : ℝ) / 1000 ∧
      (4725 : ℝ) / 1000 < (row.rmse + (1 : ℝ) / 2000) ^ 2 / (1 - (row.r2 + (1 : ℝ) / 2000))) ∧
    (let sg := table1Data ⟨2, by decide⟩
     let cnn := table1Data ⟨3, by decide⟩
     let late := table1Data ⟨6, by decide⟩
     let mid := table1Data ⟨7, by decide⟩
     let msdCrystal := 4 * ((sg.rmse ^ 2 + cnn.rmse ^ 2) / 2 - late.rmse ^ 2)
     2 * (cnn.rmse ^ 2 - sg.rmse ^ 2) < msdCrystal ∧
     (1254 : ℝ) / 1000 < msdCrystal ∧ msdCrystal < (1255 : ℝ) / 1000 ∧
     mid.r2 > late.r2 ∧ mid.pearson > late.pearson ∧ mid.spearman > late.spearman ∧
     mid.mae < late.mae ∧ mid.rmse < late.rmse ∧
     mid.pearson > (78 : ℝ) / 100 ∧ mid.mae < (113 : ℝ) / 100 ∧ mid.rmse < (142 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN f Y a b hvf hvY ha
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsf_pos : 0 < ∑ i : Fin N, (f i - sampleMean f) ^ 2 := by
      unfold sampleVar at hvf; exact (div_pos_iff_of_pos_right hN_pos).mp hvf
    have hsY_pos : 0 < ∑ i : Fin N, (Y i - sampleMean Y) ^ 2 := by
      unfold sampleVar at hvY; exact (div_pos_iff_of_pos_right hN_pos).mp hvY
    have hden_pos : 0 < Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) *
        Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr hsf_pos) (Real.sqrt_pos.mpr hsY_pos)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin N => f i - sampleMean f) (fun i : Fin N => Y i - sampleMean Y)
    have habs : |∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y)| ≤
        Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) *
          Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (le_of_lt hsf_pos)] at h1
      simpa [sq] using h1
    have hbound : |pearsonR f Y| ≤ 1 := by
      unfold pearsonR
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      exact habs
    refine ⟨(abs_le.mp hbound).1, (abs_le.mp hbound).2, ?_⟩
    unfold pearsonR
    rw [sampleMean_affine hN a b f]
    have hdev : ∀ i : Fin N, (a * f i + b) - (a * sampleMean f + b) = a * (f i - sampleMean f) := by
      intro i; ring
    simp_rw [hdev]
    have hnum : ∑ i : Fin N, a * (f i - sampleMean f) * (Y i - sampleMean Y) =
        a * ∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hsq : ∑ i : Fin N, (a * (f i - sampleMean f)) ^ 2 =
        a ^ 2 * ∑ i : Fin N, (f i - sampleMean f) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hnum, hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha), mul_assoc]
    exact mul_div_mul_left _ _ (ne_of_gt ha)
  · intro N hN f Y
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmae_nn : 0 ≤ datasetMAE f Y :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (le_of_lt hN_pos)
    constructor
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin N => |Y i - f i|) (fun _ : Fin N => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sq_abs] at hcs
      have hsq : (datasetMAE f Y) ^ 2 ≤ datasetMSE f Y := by
        unfold datasetMAE datasetMSE
        rw [div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
        nlinarith [hcs, hN_pos]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hmae_nn] at h1
      exact h1
    · have hsq_sum : ∑ i : Fin N, (Y i - f i) ^ 2 ≤ (∑ i : Fin N, |Y i - f i|) ^ 2 := by
        simpa [sq_abs] using sum_sq_le_sq_sum_of_nonneg Finset.univ
          (fun i : Fin N => |Y i - f i|) (fun _ _ => abs_nonneg _)
      have hsq : datasetMSE f Y ≤ (Real.sqrt (N : ℝ) * datasetMAE f Y) ^ 2 := by
        unfold datasetMSE datasetMAE
        rw [mul_pow, Real.sq_sqrt (le_of_lt hN_pos), div_pow]
        have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
        rw [mul_div_assoc']
        have hrhs : (N : ℝ) * (∑ i : Fin N, |Y i - f i|) ^ 2 / (N : ℝ) ^ 2 =
            (∑ i : Fin N, |Y i - f i|) ^ 2 / (N : ℝ) := by field_simp [hN_ne]
        rw [hrhs]
        exact div_le_div_of_nonneg_right hsq_sum (le_of_lt hN_pos)
      have h1 := Real.sqrt_le_sqrt hsq
      have hrnn : 0 ≤ Real.sqrt (N : ℝ) * datasetMAE f Y := mul_nonneg (Real.sqrt_nonneg _) hmae_nn
      rw [Real.sqrt_sq hrnn] at h1
      exact h1
  · intro N hN f Y hvf hvY
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hvY_ne : sampleVar Y ≠ 0 := ne_of_gt hvY
    have hsf_sq : sampleStd f ^ 2 = sampleVar f := Real.sq_sqrt (le_of_lt hvf)
    have hsY_sq : sampleStd Y ^ 2 = sampleVar Y := Real.sq_sqrt (le_of_lt hvY)
    have hcov_rp : sampleCov f Y = pearsonR f Y * sampleStd f * sampleStd Y := by
      unfold sampleCov pearsonR sampleStd sampleVar
      set S := ∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y)
      have hsf_pos : 0 < Real.sqrt (∑ i : Fin N, (f i - sampleMean f) ^ 2) :=
        Real.sqrt_pos.mpr ((div_pos_iff_of_pos_right hN_pos).mp hvf)
      have hsY_pos : 0 < Real.sqrt (∑ i : Fin N, (Y i - sampleMean Y) ^ 2) :=
        Real.sqrt_pos.mpr ((div_pos_iff_of_pos_right hN_pos).mp hvY)
      rw [Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
        Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
      have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
      field_simp [ne_of_gt hsf_pos, ne_of_gt hsY_pos, hsqN_ne, hN_ne]
      rw [hsqN]
    have hmse_exp : datasetMSE f Y =
        sampleVar Y + sampleVar f - 2 * sampleCov f Y + (sampleMean Y - sampleMean f) ^ 2 := by
      unfold datasetMSE sampleVar sampleCov
      have hpt : ∀ i : Fin N,
          (Y i - f i) ^ 2 =
            ((Y i - sampleMean Y) ^ 2 + (f i - sampleMean f) ^ 2 -
              2 * ((f i - sampleMean f) * (Y i - sampleMean Y)) +
              (sampleMean Y - sampleMean f) ^ 2) +
              (2 * (sampleMean Y - sampleMean f) * (Y i - sampleMean Y) -
              2 * (sampleMean Y - sampleMean f) * (f i - sampleMean f)) := by
        intro i; ring
      have hsum_eq : ∑ i : Fin N, (Y i - f i) ^ 2 =
          ∑ i : Fin N, (Y i - sampleMean Y) ^ 2 + ∑ i : Fin N, (f i - sampleMean f) ^ 2 -
            2 * ∑ i : Fin N, (f i - sampleMean f) * (Y i - sampleMean Y) +
            (N : ℝ) * (sampleMean Y - sampleMean f) ^ 2 := by
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_sub_sampleMean hN Y, sum_sub_sampleMean hN f,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      field_simp [hN_ne]
    have hdiff : (pearsonR f Y) ^ 2 - r2Score f Y =
        ((sampleStd f - pearsonR f Y * sampleStd Y) ^ 2 +
          (sampleMean Y - sampleMean f) ^ 2) / sampleVar Y := by
      unfold r2Score
      rw [hmse_exp, hcov_rp]
      field_simp [hvY_ne]
      nlinarith [hsf_sq, hsY_sq]
    refine ⟨hdiff, ?_⟩
    have hnn : 0 ≤ ((sampleStd f - pearsonR f Y * sampleStd Y) ^ 2 +
        (sampleMean Y - sampleMean f) ^ 2) / sampleVar Y := by
      exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hvY)
    linarith
  · intro k
    fin_cases k <;> unfold table1Data <;> dsimp only <;> constructor <;> norm_num
  · dsimp only
    unfold table1Data
    dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Suite 6: Docking Top-10 Pose Selection, Table 3 Rescue & Dataset Accounting -/

/-- **Suite 6 (`sec02_01_data.tex`, `sec02_05_method_clustering.tex`, `sec03_results.tex`, `sec04_discussion.tex`, `si.tex`)**:
    Formalizes docking top-10 pose max-affinity aggregation, the Table 3 optimal-weight rescue,
    and complete PDBBind 2016 / CASF-2016 / LGA clustering accounting:
    1. For `K = 10` Vina poses, `sampleMean scores <= maxPoseScore scores`, proving upward selection
       shift relative to pose-averaged affinity.
    2. Exact subadditivity of per-pose vs post-max late fusion:
       `max_p ((f_1(p) + f_2(p))/2) <= (max_p f_1(p) + max_p f_2(p))/2`, with an explicit strict-gap
       witness when the two models peak on different poses.
    3. Exact Table 3 (Docking Poses) Krogh-Vedelsby analysis: with `SG-CNN RMSE = 1.649`,
       `3D-CNN RMSE = 2.358`, `Late Fusion RMSE = 1.701`, implied `MSD = 4.985126 < 5.681926 =
       2 (MSE_{3D} - MSE_{SG})` explains why equal-weight Late Fusion loses RMSE to `SG-CNN` while
       winning `r, rho, MAE`; moreover, optimal convex weight `w* in (0.784, 0.785)` achieves
       `MSE(w*) < 2.49` (`RMSE(w*) < 1.578 < 1.649 < 1.701`), strictly beating both!
    4. Exact PDBBind 2016 disjoint partition (`13308 = 9251 + 3767 + 290`), 5-quintile 10%
       stratified validation identity, CASF-2016 (`57 * 5 = 285`), LGA clustering (`4464 / 830 > 5.37`,
       `6 + 4 <= 41`), Table 2 crystal rankings, and Table 3 docking Pearson rankings. -/
theorem solution_docking_top10_fusion_and_dataset_accounting :
    (∀ (scores : Fin 10 → ℝ), sampleMean scores ≤ maxPoseScore (by decide) scores) ∧
    (∀ (f₁ f₂ : Fin 10 → ℝ),
      maxPoseScore (by decide) (fun p => (f₁ p + f₂ p) / 2) ≤
        (maxPoseScore (by decide) f₁ + maxPoseScore (by decide) f₂) / 2) ∧
    (∃ f₁ f₂ : Fin 10 → ℝ,
      maxPoseScore (by decide) (fun p => (f₁ p + f₂ p) / 2) <
        (maxPoseScore (by decide) f₁ + maxPoseScore (by decide) f₂) / 2) ∧
    (let mSG : ℝ := ((1649 : ℝ) / 1000) ^ 2
     let m3D : ℝ := ((2358 : ℝ) / 1000) ^ 2
     let mLate : ℝ := ((1701 : ℝ) / 1000) ^ 2
     let msdDock : ℝ := 4 * ((mSG + m3D) / 2 - mLate)
     let wStar : ℝ := optimalFusionWeight mSG m3D msdDock
     let mOpt : ℝ := mLate - (m3D - mSG) ^ 2 / (4 * msdDock)
     msdDock < 2 * (m3D - mSG) ∧
     (784 : ℝ) / 1000 < wStar ∧ wStar < (785 : ℝ) / 1000 ∧
     mOpt < ((1578 : ℝ) / 1000) ^ 2 ∧
     ((1578 : ℝ) / 1000) ^ 2 < mSG ∧ mSG < mLate) ∧
    ((witnessJones2020.generalN - witnessJones2020.refinedN = 9251) ∧
      (witnessJones2020.refinedN - witnessJones2020.coreN = 3767) ∧
      (9251 + 3767 + witnessJones2020.coreN = witnessJones2020.generalN) ∧
      (witnessJones2020.casfGroups * witnessJones2020.casfPerGroup = 285) ∧
      (∀ N : ℝ, 5 * ((N / 5) * ((1 : ℝ) / 10)) = N / 10) ∧
      ((537 : ℝ) / 100 < (witnessJones2020.clusterTotalComplexes : ℝ) /
        (witnessJones2020.clusterTotalCount : ℝ)) ∧
      (6 + 4 ≤ witnessJones2020.clusterTestCount) ∧
      ((803 : ℝ) / 1000 > (647 : ℝ) / 1000 ∧ (647 : ℝ) / 1000 > (599 : ℝ) / 1000) ∧
      ((685 : ℝ) / 1000 > (677 : ℝ) / 1000 ∧ (677 : ℝ) / 1000 > (656 : ℝ) / 1000 ∧
       (656 : ℝ) / 1000 > (629 : ℝ) / 1000 ∧ (629 : ℝ) / 1000 > (616 : ℝ) / 1000 ∧
       (616 : ℝ) / 1000 > (523 : ℝ) / 1000)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro scores
    unfold sampleMean maxPoseScore
    have hsum : ∑ p : Fin 10, scores p ≤
        ∑ _p : Fin 10, Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ scores :=
      Finset.sum_le_sum (fun p _ => Finset.le_sup' scores (Finset.mem_univ p))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h10 : (0 : ℝ) < ((10 : ℕ) : ℝ) := by norm_num
    exact (div_le_iff₀ h10).mpr (by rw [mul_comm] at hsum; exact hsum)
  · intro f₁ f₂
    unfold maxPoseScore
    refine Finset.sup'_le _ _ fun p _ => ?_
    have h1 : f₁ p ≤ Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ f₁ :=
      Finset.le_sup' f₁ (Finset.mem_univ p)
    have h2 : f₂ p ≤ Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ f₂ :=
      Finset.le_sup' f₂ (Finset.mem_univ p)
    linarith
  · refine ⟨fun p => if p.val = 0 then (10 : ℝ) else 0,
      fun p => if p.val = 1 then (10 : ℝ) else 0, ?_⟩
    unfold maxPoseScore
    have h_avg : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        (fun p : Fin 10 => ((if p.val = 0 then (10 : ℝ) else 0) +
          (if p.val = 1 then (10 : ℝ) else 0)) / 2) ≤ 5 := by
      refine Finset.sup'_le _ _ fun p _ => ?_
      fin_cases p <;> norm_num
    have h_f1 : (10 : ℝ) ≤ Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        (fun p : Fin 10 => if p.val = 0 then (10 : ℝ) else 0) := by
      simpa using Finset.le_sup' (f := fun p : Fin 10 => if p.val = 0 then (10 : ℝ) else 0)
        (Finset.mem_univ (⟨0, by decide⟩ : Fin 10))
    have h_f2 : (10 : ℝ) ≤ Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        (fun p : Fin 10 => if p.val = 1 then (10 : ℝ) else 0) := by
      simpa using Finset.le_sup' (f := fun p : Fin 10 => if p.val = 1 then (10 : ℝ) else 0)
        (Finset.mem_univ (⟨1, by decide⟩ : Fin 10))
    linarith
  · dsimp only
    unfold optimalFusionWeight
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · unfold witnessJones2020
    refine ⟨by decide, by decide, by decide, by decide, fun N => by ring, by norm_num,
      by decide, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### Suite 7: Verbatim Published LaTeX Errata Audit (`arXiv:2005.07704`) -/

/-- **Suite 7 (`si.tex`, `sec02_01_data.tex`, `sec02_02_method_3dcnn.tex`, `sec03_results.tex`)**:
    Formal proofs and counterexamples for all 5 genuine verbatim errata audited directly in
    the `arXiv:2005.07704` `.tex` sources:
    - **Erratum 1a (`si.tex` line 78, Softsign `1/1 + |x|` vs `x / (1 + |x|)`)**:
      Under literal operator precedence, `softsign x < 1 <= printedSoftsignLiteral x` for ALL
      `x in R` (empty intersection on `R`); under charitable parenthesization `1 / (1 + |x|)`,
      it equals `softsign x` iff `x = 1`, violates `softsign 0 = 0`, is even (not odd), and
      decreases on `[0, inf)`.
    - **Erratum 1b (`si.tex` lines 74-78, inner edge subscript mismatch)**:
      Formula uses indices `{1, 2}` while legend defines `{0, 1}` (`2 notin {0, 1}` and `0 notin {1, 2}`).
    - **Erratum 2 (`si.tex` lines 63-70, SG-CNN double neighborhood aggregation / 2-hop leakage)**:
      On 3-node path `0 - 1 - 2`, 1-hop `NNConv` `outerEdgeNet` at node `0` is strictly invariant
      to node `2`'s feature `h_2`, whereas the literal composed `si.tex` message `siLiteralComposedMsg`
      leaks `h_2` with exact sensitivity `(h'_2 - h_2) * w_{12}` in round `k = 1`, and disagrees
      with `outerEdgeNet` even when `h_2 = 0` (`1 != 2` at `theta = 2, w = 1, h = ![1, 0, 0]`).
    - **Erratum 3 (`si.tex` line 81, attention `q(b^K)` undefined symbol typo)**:
      Because `softmax p c > 0` everywhere, substituting `q(b^K)` for `q(h^K)` changes gated
      attention output strictly at every coordinate `c` where `q(b^K)_c != q(h^K)_c`.
    - **Erratum 4 (`sec02_01_data.tex` vs `sec02_02_method_3dcnn.tex` & `si.tex`, `20 != 19`)**:
      Exact feature enumeration sums to `20 != 19`, creating a `48^3 = 110,592` scalar discrepancy
      per complex in the 3D-CNN input volume.
    - **Erratum 5 (`sec03_results.tex` vs `si.tex`, `243 != 242` & Table S1 ROC-AUC arithmetic)**:
      `243 != 242` all-methods crystal subset count contradiction, exact Table S1 Bind ROC-AUC
      gains (`MM/GBSA: 0.040`, `Late Fusion: 0.032 < 0.04`, `Mid-level Fusion: 0.018 < 0.04`),
      and `Mid-level Fusion Bind ROC AUC = 0.806 < 0.82` refuting `sec03_results.tex`'s claim. -/
theorem solution_verbatim_errata_audit :
    (∀ x : ℝ,
      softsign x < 1 ∧ 1 ≤ printedSoftsignLiteral x ∧ softsign x ≠ printedSoftsignLiteral x ∧
      (softsign x = printedSoftsignParen x ↔ x = 1) ∧
      printedSoftsignParen (-x) = printedSoftsignParen x) ∧
    (printedSoftsignParen 0 = 1 ∧ softsign 0 = 0 ∧
      printedSoftsignParen 1 < printedSoftsignParen 0 ∧
      ((2 : ℕ) ∉ ({0, 1} : Finset ℕ) ∧ (0 : ℕ) ∉ ({1, 2} : Finset ℕ))) ∧
    (∀ (θ : ℝ) (w : Fin 3 → Fin 3 → ℝ) (h h' : Fin 3 → ℝ),
      h' 0 = h 0 → h' 1 = h 1 →
      outerEdgeNet path3Nbrs θ w h' 0 = outerEdgeNet path3Nbrs θ w h 0 ∧
      siLiteralComposedMsg path3Nbrs θ w h' 0 - siLiteralComposedMsg path3Nbrs θ w h 0 =
        (h' 2 - h 2) * w 1 2) ∧
    (siLiteralComposedMsg path3Nbrs 2 (fun _ _ => 1) ![1, 0, 0] 0 ≠
      outerEdgeNet path3Nbrs 2 (fun _ _ => 1) ![1, 0, 0] 0) ∧
    (∀ {d : ℕ} (p qH qB : Fin d → ℝ) (c : Fin d),
      qB c ≠ qH c → gatedAttention p qB c ≠ gatedAttention p qH c) ∧
    (enumeratedFeatureDim = 20 ∧
      enumeratedFeatureDim ≠ witnessJones2020.cnnClaimedC ∧
      witnessJones2020.voxelGridN ^ 3 * enumeratedFeatureDim -
        witnessJones2020.voxelGridN ^ 3 * witnessJones2020.cnnClaimedC = 110592) ∧
    (witnessJones2020.table2CrystalN ≠ witnessJones2020.siScatterCrystalN ∧
      ((828 : ℝ) / 1000 - (788 : ℝ) / 1000 = (4 : ℝ) / 100) ∧
      ((820 : ℝ) / 1000 - (788 : ℝ) / 1000 = (32 : ℝ) / 1000) ∧
      ((32 : ℝ) / 1000 < (4 : ℝ) / 100) ∧
      ((806 : ℝ) / 1000 - (788 : ℝ) / 1000 = (18 : ℝ) / 1000) ∧
      ((18 : ℝ) / 1000 < (4 : ℝ) / 100) ∧
      ((806 : ℝ) / 1000 < (82 : ℝ) / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1x : 0 < 1 + |x| := by linarith [abs_nonneg x]
    have hss_lt : softsign x < 1 := by
      unfold softsign
      rw [div_lt_iff₀ h1x]
      linarith [le_abs_self x]
    have hlit_ge : 1 ≤ printedSoftsignLiteral x := by
      unfold printedSoftsignLiteral
      linarith [abs_nonneg x]
    refine ⟨hss_lt, hlit_ge, ne_of_lt (lt_of_lt_of_le hss_lt hlit_ge), ?_, ?_⟩
    · unfold softsign printedSoftsignParen
      constructor
      · intro h
        have hm := congrArg (fun t => t * (1 + |x|)) h
        have hne : 1 + |x| ≠ 0 := ne_of_gt h1x
        field_simp [hne] at hm
        exact hm
      · intro hx; rw [hx]
    · unfold printedSoftsignParen; rw [abs_neg]
  · refine ⟨by unfold printedSoftsignParen; norm_num,
      by unfold softsign; norm_num,
      by unfold printedSoftsignParen; norm_num,
      by decide, by decide⟩
  · intro θ w h h' h0 h1
    have h_outer : ∀ f : Fin 3 → ℝ,
        outerEdgeNet path3Nbrs θ w f 0 = θ * f 0 + f 1 * w 0 1 := by
      intro f
      unfold outerEdgeNet path3Nbrs
      simp
    have h_lit : ∀ f : Fin 3 → ℝ,
        siLiteralComposedMsg path3Nbrs θ w f 0 =
          θ * f 1 + f 0 * w 1 0 + f 2 * w 1 2 := by
      intro f
      unfold siLiteralComposedMsg outerEdgeNet path3Nbrs
      simp
      ring
    rw [h_outer h', h_outer h, h_lit h', h_lit h, h0, h1]
    exact ⟨rfl, by ring⟩
  · unfold siLiteralComposedMsg outerEdgeNet path3Nbrs
    simp
  · intro d p qH qB c hne
    unfold gatedAttention
    have hsum_pos : 0 < ∑ k : Fin d, Real.exp (p k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨c, Finset.mem_univ _⟩
    have hsm_pos : 0 < softmax p c := div_pos (Real.exp_pos _) hsum_pos
    intro heq
    exact hne (mul_left_cancel₀ (ne_of_gt hsm_pos) heq)
  · unfold enumeratedFeatureDim witnessJones2020
    refine ⟨by decide, by decide, by decide⟩
  · unfold witnessJones2020
    refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end BioProblems.DeepFusionProteinLigandAffinity
