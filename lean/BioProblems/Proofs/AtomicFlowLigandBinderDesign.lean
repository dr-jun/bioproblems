import BioProblems.Statements.AtomicFlowLigandBinderDesign
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Formal Proofs for Atomic Flow Matching (AtomFlow) for Ligand-Binding Protein Design

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
J. Liu, S. Li, C. Shi, Z. Yang & J. Tang (2024),
*Design of Ligand-Binding Proteins with Atomic Flow Matching*, arXiv:2409.12080:

1. `solution_se3_group_isometry_and_optimal_translation`
2. `solution_quotient_metric_and_chiral_cut_locus_erratum`
3. `solution_conditional_vector_field_geodesic_and_euler_exactness`
4. `solution_cfm_fm_gradient_equivalence_and_errata1_2`
5. `solution_fape_substitution_proposition2_and_erratum4`
6. `solution_protein_frame_gram_schmidt_and_erratum5`
7. `solution_multiscale_loss_continuity_and_benchmark_audit`
-/

namespace BioProblems.AtomicFlowLigandBinderDesign

open scoped Matrix

noncomputable section

/-! ### Private Algebraic, Geometric & Topological Helpers -/

private lemma dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  unfold dot3
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (v k)

private lemma normSq3_eq_zero (v : Vec3) : normSq3 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext k
    unfold normSq3 dot3 at h
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ v j * v j :=
      fun j _ => mul_self_nonneg (v j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hk
  · intro h
    subst h
    simp [normSq3, dot3]

private lemma lagrange_identity3 (u v : Vec3) :
    normSq3 u * normSq3 v = (dot3 u v) ^ 2 + normSq3 (cross3 u v) := by
  simp [normSq3, dot3, cross3, Fin.sum_univ_three]
  ring

private lemma sqDist_nonneg {N : ℕ} (x y : ComplexConfig N) : 0 ≤ sqDist x y := by
  unfold sqDist
  exact Finset.sum_nonneg fun i _ => normSq3_nonneg _

private lemma sqDist_eq_zero {N : ℕ} (x y : ComplexConfig N) : sqDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    ext i k
    unfold sqDist at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq3_nonneg _)).mp h i
      (Finset.mem_univ i)
    have hsub := (normSq3_eq_zero _).mp hi
    have hk := congrFun hsub k
    simp [sub3] at hk
    linarith
  · intro h
    subst h
    simp [sqDist, normSq3, dot3, sub3]

private lemma sqDist_comm {N : ℕ} (x y : ComplexConfig N) : sqDist x y = sqDist y x := by
  unfold sqDist normSq3 dot3 sub3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma configNormSq_nonneg {N : ℕ} (x : ComplexConfig N) : 0 ≤ configNormSq x := by
  unfold configNormSq configDot
  exact Finset.sum_nonneg fun i _ => normSq3_nonneg (x i)

private lemma configDot_sq_le {N : ℕ} (a b : ComplexConfig N) :
    (configDot a b) ^ 2 ≤ configNormSq a * configNormSq b := by
  by_cases ha : configNormSq a = 0
  · have hzero : a = fun _ _ => 0 := by
      ext i k
      unfold configNormSq configDot at ha
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq3_nonneg (a j))).mp ha i
        (Finset.mem_univ i)
      have hv := (normSq3_eq_zero (a i)).mp hi
      exact congrFun hv k
    rw [hzero]
    simp [configDot, configNormSq, dot3]
  · have ha_pos : 0 < configNormSq a := lt_of_le_of_ne (configNormSq_nonneg a) (Ne.symm ha)
    let lam : ℝ := configDot a b / configNormSq a
    have hquad : 0 ≤ configNormSq (configSub b (configSmul lam a)) := configNormSq_nonneg _
    have hexp : configNormSq (configSub b (configSmul lam a)) =
        configNormSq b - 2 * lam * configDot a b + lam ^ 2 * configNormSq a := by
      unfold configNormSq configDot configSub configSmul dot3
      calc
        ∑ i : Fin N, ∑ k : Fin 3, (b i k - lam * a i k) * (b i k - lam * a i k) =
            (∑ i : Fin N, ∑ k : Fin 3, b i k * b i k) -
              2 * lam * (∑ i : Fin N, ∑ k : Fin 3, a i k * b i k) +
              lam ^ 2 * (∑ i : Fin N, ∑ k : Fin 3, a i k * a i k) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          ring
        _ = configNormSq b - 2 * lam * configDot a b + lam ^ 2 * configNormSq a := rfl
    rw [hexp] at hquad
    have hclear : 0 ≤ (configNormSq b - 2 * lam * configDot a b + lam ^ 2 * configNormSq a) *
        configNormSq a := mul_nonneg hquad (le_of_lt ha_pos)
    have hsimpl : (configNormSq b - 2 * lam * configDot a b + lam ^ 2 * configNormSq a) *
        configNormSq a = configNormSq a * configNormSq b - (configDot a b) ^ 2 := by
      dsimp only [lam]
      field_simp [ne_of_gt ha_pos]
      ring
    linarith

private lemma euclidDist_triangle {N : ℕ} (x y z : ComplexConfig N) :
    euclidDist x z ≤ euclidDist x y + euclidDist y z := by
  unfold euclidDist
  have hxy : 0 ≤ Real.sqrt (sqDist x y) := Real.sqrt_nonneg _
  have hyz : 0 ≤ Real.sqrt (sqDist y z) := Real.sqrt_nonneg _
  have hsum_nonneg : 0 ≤ Real.sqrt (sqDist x y) + Real.sqrt (sqDist y z) := add_nonneg hxy hyz
  rw [← Real.sqrt_sq hsum_nonneg]
  apply Real.sqrt_le_sqrt
  have hcs : configDot (configSub x y) (configSub y z) ≤
      Real.sqrt (sqDist x y) * Real.sqrt (sqDist y z) := by
    have h1 := configDot_sq_le (configSub x y) (configSub y z)
    have h2 : configNormSq (configSub x y) = sqDist x y := rfl
    have h3 : configNormSq (configSub y z) = sqDist y z := rfl
    rw [h2, h3] at h1
    have hsq : (configDot (configSub x y) (configSub y z)) ^ 2 ≤
        (Real.sqrt (sqDist x y) * Real.sqrt (sqDist y z)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sqDist_nonneg x y), Real.sq_sqrt (sqDist_nonneg y z)]
      exact h1
    have hprod : 0 ≤ Real.sqrt (sqDist x y) * Real.sqrt (sqDist y z) := mul_nonneg hxy hyz
    nlinarith
  have hexpand : sqDist x z = sqDist x y + 2 * configDot (configSub x y) (configSub y z) +
      sqDist y z := by
    unfold sqDist configDot configSub normSq3 dot3 sub3
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  calc
    sqDist x z = sqDist x y + 2 * configDot (configSub x y) (configSub y z) + sqDist y z :=
      hexpand
    _ ≤ sqDist x y + 2 * (Real.sqrt (sqDist x y) * Real.sqrt (sqDist y z)) + sqDist y z := by
      linarith
    _ = (Real.sqrt (sqDist x y) + Real.sqrt (sqDist y z)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (sqDist_nonneg x y), Real.sq_sqrt (sqDist_nonneg y z)]
      ring

private lemma o3_dot3_mulVec (Q : O3) (u v : Vec3) :
    dot3 (Q.M.mulVec u) (Q.M.mulVec v) = dot3 u v := by
  change dotProduct (Q.M.mulVec u) (Q.M.mulVec v) = dotProduct u v
  rw [Matrix.dotProduct_mulVec]
  have h1 : Q.M.mulVec u = u ᵥ* Q.Mᵀ := by
    rw [Matrix.vecMul_transpose]
  calc
    (Q.M.mulVec u ᵥ* Q.M) ⬝ᵥ v = ((u ᵥ* Q.Mᵀ) ᵥ* Q.M) ⬝ᵥ v := by rw [h1]
    _ = (u ᵥ* (Q.Mᵀ * Q.M)) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
    _ = (u ᵥ* 1) ⬝ᵥ v := by rw [Q.ortho]
    _ = u ⬝ᵥ v := by simp

private lemma o3_normSq3_mulVec (Q : O3) (v : Vec3) :
    normSq3 (Q.M.mulVec v) = normSq3 v :=
  o3_dot3_mulVec Q v v

private lemma se3_act_id {N : ℕ} (x : ComplexConfig N) : SE3.id.act x = x := by
  ext i k
  simp [SE3.act, SE3.id, SO3.id, O3.id]

private lemma se3_act_comp {N : ℕ} (g1 g2 : SE3) (x : ComplexConfig N) :
    g1.act (g2.act x) = (g1.comp g2).act x := by
  ext i k
  have hadd : g1.R.M.mulVec (fun j => g2.R.M.mulVec (x i) j + g2.t j) k =
      g1.R.M.mulVec (g2.R.M.mulVec (x i)) k + g1.R.M.mulVec g2.t k := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  change g1.R.M.mulVec (fun j => g2.R.M.mulVec (x i) j + g2.t j) k + g1.t k =
    (g1.R.M * g2.R.M).mulVec (x i) k + (g1.R.M.mulVec g2.t k + g1.t k)
  rw [hadd, Matrix.mulVec_mulVec]
  ring

private lemma se3_act_inv_left {N : ℕ} (g : SE3) (x : ComplexConfig N) :
    g.inv.act (g.act x) = x := by
  rw [se3_act_comp]
  ext i k
  have hmul : g.R.Mᵀ * g.R.M = 1 := g.R.ortho
  simp [SE3.act, SE3.comp, SE3.inv, SO3.comp, SO3.inv, O3.comp, O3.inv, hmul]

private lemma se3_act_inv_right {N : ℕ} (g : SE3) (x : ComplexConfig N) :
    g.act (g.inv.act x) = x := by
  rw [se3_act_comp]
  ext i k
  have hmul : g.R.M * g.R.Mᵀ = 1 := mul_eq_one_comm.mp g.R.ortho
  have hneg : g.R.M.mulVec (fun j => -(g.R.Mᵀ.mulVec g.t j)) k =
      -(g.R.M.mulVec (g.R.Mᵀ.mulVec g.t) k) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  simp only [SE3.act, SE3.comp, SE3.inv, SO3.comp, SO3.inv, O3.comp, O3.inv, hmul,
    Matrix.one_mulVec, hneg, Matrix.mulVec_mulVec]
  ring

private lemma sqDist_se3_inv {N : ℕ} (g : SE3) (x y : ComplexConfig N) :
    sqDist (g.act x) (g.act y) = sqDist x y := by
  unfold sqDist
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : sub3 (g.act x i) (g.act y i) = g.R.M.mulVec (sub3 (x i) (y i)) := by
    ext k
    simp [sub3, SE3.act, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hsub]
  exact o3_normSq3_mulVec g.R.toO3 (sub3 (x i) (y i))

private lemma centerConfig_sum_zero {N : ℕ} (hN : 0 < N) (x : ComplexConfig N) (k : Fin 3) :
    ∑ i : Fin N, centerConfig x i k = 0 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [centerConfig, centroid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNr]
  ring

private lemma pythagorean_centroid_decomp {N : ℕ} (hN : 0 < N) (R : SO3) (t : Vec3)
    (x y : ComplexConfig N) :
    sqDist (SE3.act ⟨R, t⟩ y) x =
      sqDist (R.act (centerConfig y)) (centerConfig x) +
        (N : ℝ) * normSq3 (sub3 t (sub3 (centroid x) (R.M.mulVec (centroid y)))) := by
  let d : Vec3 := sub3 t (sub3 (centroid x) (R.M.mulVec (centroid y)))
  have hstep : ∀ i : Fin N, ∀ k : Fin 3,
      (R.M.mulVec (y i) k + t k) - x i k =
        (R.M.mulVec (centerConfig y i) k - centerConfig x i k) + d k := by
    intro i k
    have hlin : R.M.mulVec (y i) k - R.M.mulVec (centroid y) k =
        R.M.mulVec (centerConfig y i) k := by
      simp [centerConfig, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    dsimp only [d, sub3, centerConfig]
    linarith
  have hcross_zero : ∀ k : Fin 3,
      ∑ i : Fin N, (R.M.mulVec (centerConfig y i) k - centerConfig x i k) = 0 := by
    intro k
    rw [Finset.sum_sub_distrib, centerConfig_sum_zero hN x k, sub_zero]
    have hmul : ∑ i : Fin N, R.M.mulVec (centerConfig y i) k =
        R.M.mulVec (fun j => ∑ i : Fin N, centerConfig y i j) k := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmul]
    have hzero_vec : (fun j : Fin 3 => ∑ i : Fin N, centerConfig y i j) = 0 := by
      ext j
      exact centerConfig_sum_zero hN y j
    rw [hzero_vec, Matrix.mulVec_zero]
    rfl
  unfold sqDist normSq3 dot3 SE3.act SO3.act O3.act sub3
  calc
    ∑ i : Fin N, ∑ k : Fin 3, ((R.M.mulVec (y i) k + t k) - x i k) *
        ((R.M.mulVec (y i) k + t k) - x i k)
      = ∑ i : Fin N, ∑ k : Fin 3,
          (((R.M.mulVec (centerConfig y i) k - centerConfig x i k) *
              (R.M.mulVec (centerConfig y i) k - centerConfig x i k)) +
            2 * d k * (R.M.mulVec (centerConfig y i) k - centerConfig x i k) +
            d k * d k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hstep i k]
          ring
    _ = (∑ i : Fin N, ∑ k : Fin 3,
            (R.M.mulVec (centerConfig y i) k - centerConfig x i k) *
              (R.M.mulVec (centerConfig y i) k - centerConfig x i k)) +
        (∑ k : Fin 3, 2 * d k * ∑ i : Fin N,
            (R.M.mulVec (centerConfig y i) k - centerConfig x i k)) +
        (∑ i : Fin N, ∑ k : Fin 3, d k * d k) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
    _ = (∑ i : Fin N, ∑ k : Fin 3,
            (R.M.mulVec (centerConfig y i) k - centerConfig x i k) *
              (R.M.mulVec (centerConfig y i) k - centerConfig x i k)) +
        (N : ℝ) * ∑ k : Fin 3, d k * d k := by
          simp only [hcross_zero, mul_zero, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma kabsch_trace_identity {N : ℕ} (R : SO3) (x y : ComplexConfig N) :
    sqDist (R.act y) x =
      configNormSq x + configNormSq y - 2 * Matrix.trace (R.M * kabschCrossCov x y) := by
  have hnorm : configNormSq (R.act y) = configNormSq y := by
    unfold configNormSq configDot SO3.act O3.act
    refine Finset.sum_congr rfl fun i _ => o3_normSq3_mulVec R.toO3 (y i)
  have htr : Matrix.trace (R.M * kabschCrossCov x y) = configDot (R.act y) x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kabschCrossCov, Matrix.of_apply,
      configDot, dot3, SO3.act, O3.act, Matrix.mulVec, dotProduct]
    calc
      ∑ a : Fin 3, ∑ b : Fin 3, R.M a b * ∑ i : Fin N, y i b * x i a
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin N, R.M a b * (y i b * x i a) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, ∑ a : Fin 3, ∑ b : Fin 3, R.M a b * y i b * x i a := by
            rw [Finset.sum_comm]
            trans ∑ b : Fin 3, ∑ i : Fin N, ∑ a : Fin 3, R.M a b * (y i b * x i a)
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ i : Fin N, ∑ a : Fin 3, (∑ b : Fin 3, R.M a b * y i b) * x i a := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
              (Finset.sum_mul _ _ _).symm
  have hexp : sqDist (R.act y) x =
      configNormSq x + configNormSq (R.act y) - 2 * configDot (R.act y) x := by
    unfold sqDist configNormSq configDot normSq3 dot3 sub3
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, hnorm, htr]

private lemma so3_adjugate_eq_transpose (R : SO3) : Matrix.adjugate R.M = R.Mᵀ := by
  have h1 : R.M * Matrix.adjugate R.M = 1 := by
    rw [Matrix.mul_adjugate, R.det_one, one_smul]
  calc
    Matrix.adjugate R.M = (R.Mᵀ * R.M) * Matrix.adjugate R.M := by rw [R.ortho, Matrix.one_mul]
    _ = R.Mᵀ * (R.M * Matrix.adjugate R.M) := by rw [Matrix.mul_assoc]
    _ = R.Mᵀ := by rw [h1, Matrix.mul_one]

private lemma so3_cofactor_entries (R : SO3) :
    (R.M 1 1 * R.M 2 2 - R.M 1 2 * R.M 2 1 = R.M 0 0) ∧
    (R.M 0 0 * R.M 2 2 - R.M 0 2 * R.M 2 0 = R.M 1 1) ∧
    (R.M 0 0 * R.M 1 1 - R.M 0 1 * R.M 1 0 = R.M 2 2) ∧
    (R.M 1 2 * R.M 2 0 - R.M 1 0 * R.M 2 2 = R.M 0 1) ∧
    (R.M 1 0 * R.M 2 1 - R.M 1 1 * R.M 2 0 = R.M 0 2) ∧
    (R.M 0 2 * R.M 2 1 - R.M 0 1 * R.M 2 2 = R.M 1 0) ∧
    (R.M 0 1 * R.M 2 0 - R.M 0 0 * R.M 2 1 = R.M 1 2) ∧
    (R.M 0 1 * R.M 1 2 - R.M 0 2 * R.M 1 1 = R.M 2 0) ∧
    (R.M 0 2 * R.M 1 0 - R.M 0 0 * R.M 1 2 = R.M 2 1) := by
  have hadj := so3_adjugate_eq_transpose R
  have hentry : ∀ i j : Fin 3, Matrix.adjugate R.M i j = R.M j i := fun i j => by
    have h := congrFun (congrFun hadj i) j
    simpa [Matrix.transpose_apply] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hentry 0 0
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 1 1
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 2 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 1 0
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 2 0
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 0 1
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 2 1
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 0 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  · have h := hentry 1 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith

private lemma so3_col_norm_sq (R : SO3) (j : Fin 3) :
    (R.M 0 j) ^ 2 + (R.M 1 j) ^ 2 + (R.M 2 j) ^ 2 = 1 := by
  have h := congrFun (congrFun R.ortho j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three] at h
  linarith

private lemma so3_trace_poly_identity (R : SO3) :
    (1 + Matrix.trace R.M) * (3 - Matrix.trace R.M) =
      (R.M 2 1 - R.M 1 2) ^ 2 + (R.M 0 2 - R.M 2 0) ^ 2 + (R.M 1 0 - R.M 0 1) ^ 2 := by
  have hc0 := so3_col_norm_sq R 0
  have hc1 := so3_col_norm_sq R 1
  have hc2 := so3_col_norm_sq R 2
  obtain ⟨h00, h11, h22, _, _, _, _, _, _⟩ := so3_cofactor_entries R
  have htr : Matrix.trace R.M = R.M 0 0 + R.M 1 1 + R.M 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [htr]
  linear_combination -(hc0 + hc1 + hc2) - 2 * (h00 + h11 + h22)

private lemma so3_trace_bounds (R : SO3) : -1 ≤ Matrix.trace R.M ∧ Matrix.trace R.M ≤ 3 := by
  have hc0 := so3_col_norm_sq R 0
  have hc1 := so3_col_norm_sq R 1
  have hc2 := so3_col_norm_sq R 2
  have hd0 : R.M 0 0 ≤ 1 := by nlinarith [sq_nonneg (R.M 1 0), sq_nonneg (R.M 2 0)]
  have hd1 : R.M 1 1 ≤ 1 := by nlinarith [sq_nonneg (R.M 0 1), sq_nonneg (R.M 2 1)]
  have hd2 : R.M 2 2 ≤ 1 := by nlinarith [sq_nonneg (R.M 0 2), sq_nonneg (R.M 1 2)]
  have htr : Matrix.trace R.M = R.M 0 0 + R.M 1 1 + R.M 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have hle3 : Matrix.trace R.M ≤ 3 := by linarith
  have hpoly := so3_trace_poly_identity R
  have hnonneg : 0 ≤ (1 + Matrix.trace R.M) * (3 - Matrix.trace R.M) := by
    rw [hpoly]
    positivity
  constructor
  · by_cases h3 : Matrix.trace R.M = 3
    · linarith
    · have hpos : 0 < 3 - Matrix.trace R.M :=
        lt_of_le_of_ne (by linarith) (by intro he; exact h3 (by linarith))
      nlinarith
  · exact hle3

private lemma so3_cross3_mulVec (R : SO3) (u v : Vec3) :
    R.M.mulVec (cross3 u v) = cross3 (R.M.mulVec u) (R.M.mulVec v) := by
  obtain ⟨h00, h11, h22, h01, h02, h10, h12, h20, h21⟩ := so3_cofactor_entries R
  ext k
  fin_cases k
  · simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * (-h00) +
      (u 2 * v 0 - u 0 * v 2) * (-h01) + (u 0 * v 1 - u 1 * v 0) * (-h02)
  · simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * (-h10) +
      (u 2 * v 0 - u 0 * v 2) * (-h11) + (u 0 * v 1 - u 1 * v 0) * (-h12)
  · simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * (-h20) +
      (u 2 * v 0 - u 0 * v 2) * (-h21) + (u 0 * v 1 - u 1 * v 0) * (-h22)

private lemma exists_kabsch_minimizer {N : ℕ} (x y : ComplexConfig N) :
    ∃ g : SE3, IsKabschAligned x y g ∧ se3SqDist x y = sqDist (g.act y) x := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨SE3.id, fun _ => by simp [sqDist], ?_⟩
    unfold se3SqDist
    have hset : { r : ℝ | ∃ g : SE3, r = sqDist (g.act y) x } = {0} := by
      ext r
      simp only [sqDist, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.univ_eq_empty,
        Finset.sum_empty]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨SE3.id, h⟩⟩
    rw [hset, csInf_singleton]
    simp [sqDist]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let S : Set (Fin 3 → Fin 3 → ℝ) :=
      { M | (Matrix.of M)ᵀ * Matrix.of M = 1 ∧ (Matrix.of M).det = 1 }
    have hS_nonempty : S.Nonempty := by
      refine ⟨fun i j => (1 : Mat3) i j, ?_⟩
      have h1 : Matrix.of (fun i j => (1 : Mat3) i j) = (1 : Mat3) := rfl
      simp [S, h1]
    have hS_closed : IsClosed S := by
      have h1 : IsClosed { M : Fin 3 → Fin 3 → ℝ | ∀ i j : Fin 3,
          ∑ k : Fin 3, M k i * M k j = (1 : Mat3) i j } := by
        have heq : { M : Fin 3 → Fin 3 → ℝ | ∀ i j : Fin 3,
            ∑ k : Fin 3, M k i * M k j = (1 : Mat3) i j } =
            ⋂ i : Fin 3, ⋂ j : Fin 3,
              { M : Fin 3 → Fin 3 → ℝ | ∑ k : Fin 3, M k i * M k j = (1 : Mat3) i j } := by
          ext M; simp
        rw [heq]
        refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
        have hcont : Continuous (fun M : Fin 3 → Fin 3 → ℝ => ∑ k : Fin 3, M k i * M k j) := by
          fun_prop
        exact isClosed_eq hcont continuous_const
      have h2 : IsClosed { M : Fin 3 → Fin 3 → ℝ | (Matrix.of M).det = 1 } := by
        have hdet_eq : (fun M : Fin 3 → Fin 3 → ℝ => (Matrix.of M).det) =
            fun M =>
              M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
              M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := by
          ext M
          simp [Matrix.det_fin_three]
        have hcont : Continuous (fun M : Fin 3 → Fin 3 → ℝ => (Matrix.of M).det) := by
          rw [hdet_eq]
          fun_prop
        exact isClosed_eq hcont continuous_const
      have hS_eq : S = { M : Fin 3 → Fin 3 → ℝ | ∀ i j : Fin 3,
          ∑ k : Fin 3, M k i * M k j = (1 : Mat3) i j } ∩
          { M : Fin 3 → Fin 3 → ℝ | (Matrix.of M).det = 1 } := by
        ext M
        change ((Matrix.of M)ᵀ * Matrix.of M = 1 ∧ (Matrix.of M).det = 1) ↔
          ((∀ i j : Fin 3, ∑ k : Fin 3, M k i * M k j = (1 : Mat3) i j) ∧ (Matrix.of M).det = 1)
        constructor
        · rintro ⟨hA, hB⟩
          refine ⟨fun i j => ?_, hB⟩
          have hij := congrFun (congrFun hA i) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using hij
        · rintro ⟨hA, hB⟩
          refine ⟨?_, hB⟩
          ext i j
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using hA i j
      rw [hS_eq]
      exact h1.inter h2
    let K : Set (Fin 3 → Fin 3 → ℝ) :=
      Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1
    have hK_compact : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hS_sub : S ⊆ K := by
      intro M hM i _ j _
      have hjj := congrFun (congrFun hM.1 j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
        Fin.sum_univ_three] at hjj
      have hsq : (M i j) ^ 2 ≤ 1 := by
        fin_cases i
        · change (M 0 j) ^ 2 ≤ 1; nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 1 j), sq_nonneg (M 2 j)]
        · change (M 1 j) ^ 2 ≤ 1; nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 1 j), sq_nonneg (M 2 j)]
        · change (M 2 j) ^ 2 ≤ 1; nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 1 j), sq_nonneg (M 2 j)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hS_compact : IsCompact S := hK_compact.of_isClosed_subset hS_closed hS_sub
    let F : (Fin 3 → Fin 3 → ℝ) → ℝ :=
      fun M => sqDist (fun i => (Matrix.of M).mulVec (centerConfig y i)) (centerConfig x)
    have hF_cont : Continuous F := by
      unfold F sqDist normSq3 dot3 sub3 Matrix.mulVec dotProduct
      simp only [Matrix.of_apply]
      fun_prop
    obtain ⟨Mstar, hMstar_mem, hMstar_min⟩ :=
      hS_compact.exists_isMinOn hS_nonempty hF_cont.continuousOn
    let Rstar : SO3 := ⟨⟨Matrix.of Mstar, hMstar_mem.1⟩, hMstar_mem.2⟩
    let tstar : Vec3 := sub3 (centroid x) (Rstar.M.mulVec (centroid y))
    let gstar : SE3 := ⟨Rstar, tstar⟩
    have halign : IsKabschAligned x y gstar := by
      intro h
      rw [pythagorean_centroid_decomp hNpos h.R h.t x y]
      rw [pythagorean_centroid_decomp hNpos Rstar tstar x y]
      have hzero : normSq3 (sub3 tstar (sub3 (centroid x) (Rstar.M.mulVec (centroid y)))) = 0 := by
        simp [tstar, normSq3, dot3, sub3]
      rw [hzero, mul_zero, add_zero]
      have hM_eq : Matrix.of (fun i j => h.R.M i j) = h.R.M := rfl
      have hmin : F Mstar ≤ F (fun i j => h.R.M i j) :=
        hMstar_min ⟨by rw [hM_eq]; exact h.R.ortho, by rw [hM_eq]; exact h.R.det_one⟩
      have hnonneg : 0 ≤ (N : ℝ) * normSq3 (sub3 h.t (sub3 (centroid x) (h.R.M.mulVec (centroid y)))) :=
        mul_nonneg (Nat.cast_nonneg N) (normSq3_nonneg _)
      exact le_trans hmin (le_add_of_nonneg_right hnonneg)
    refine ⟨gstar, halign, ?_⟩
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro r ⟨g, rfl⟩; exact sqDist_nonneg _ _⟩ ⟨gstar, rfl⟩
    · exact le_csInf ⟨sqDist (gstar.act y) x, ⟨gstar, rfl⟩⟩ (by rintro r ⟨h, rfl⟩; exact halign h)

private lemma se3SqDist_nonneg {N : ℕ} (x y : ComplexConfig N) : 0 ≤ se3SqDist x y := by
  obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer x y
  rw [hEq]
  exact sqDist_nonneg _ _

private lemma se3SqDist_le {N : ℕ} (x y : ComplexConfig N) (g : SE3) :
    se3SqDist x y ≤ sqDist (g.act y) x := by
  obtain ⟨gstar, halign, hEq⟩ := exists_kabsch_minimizer x y
  rw [hEq]
  exact halign g

private lemma se3SqDist_tetraLD : se3SqDist tetraL tetraD = 16 := by
  apply le_antisymm
  · have hle := se3SqDist_le tetraL tetraD ⟨rotX180, fun _ => 0⟩
    have hval : sqDist (SE3.act ⟨rotX180, fun _ => 0⟩ tetraD) tetraL = 16 := by
      simp [sqDist, normSq3, dot3, sub3, SE3.act, rotX180, tetraD, tetraL, O3.act, refNegI,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
      norm_num
    linarith
  · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer tetraL tetraD
    rw [hEq, pythagorean_centroid_decomp (by decide : 0 < 4) g.R g.t tetraL tetraD]
    have hcL : centerConfig tetraL = tetraL := by
      ext i k
      have h0 : centroid tetraL k = 0 := by
        fin_cases k <;> simp [centroid, tetraL, Fin.sum_univ_four]
      simp [centerConfig, h0]
    have hcD : centerConfig tetraD = tetraD := by
      ext i k
      have h0 : centroid tetraD k = 0 := by
        fin_cases k <;> simp [centroid, tetraD, tetraL, O3.act, refNegI,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
      simp [centerConfig, h0]
    rw [hcL, hcD, kabsch_trace_identity g.R tetraL tetraD]
    have hnL : configNormSq tetraL = 12 := by
      simp [configNormSq, configDot, dot3, tetraL, Fin.sum_univ_four, Fin.sum_univ_three]
      norm_num
    have hnD : configNormSq tetraD = 12 := by
      simp [configNormSq, configDot, dot3, tetraD, tetraL, O3.act, refNegI,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
      norm_num
    have hcov : kabschCrossCov tetraL tetraD = (-4 : ℝ) • (1 : Mat3) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [kabschCrossCov, tetraL, tetraD, O3.act, refNegI, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_three] <;> norm_num
    rw [hnL, hnD, hcov, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have htr_lb := (so3_trace_bounds g.R).1
    have hpen : 0 ≤ (4 : ℝ) * normSq3 (sub3 g.t (sub3 (centroid tetraL) (g.R.M.mulVec (centroid tetraD)))) :=
      mul_nonneg (by norm_num) (normSq3_nonneg _)
    push_cast
    linarith

private lemma se3Dist_tetraLD : se3Dist tetraL tetraD = 4 := by
  unfold se3Dist
  rw [se3SqDist_tetraLD]
  norm_num

private lemma matFromCols_det_cross (u v : Vec3) :
    (matFromCols u v (cross3 u v)).det = normSq3 (cross3 u v) := by
  simp [matFromCols, Matrix.det_fin_three, normSq3, dot3, cross3, Fin.sum_univ_three]
  ring

private lemma matFromCols_ortho_of_orthonormal (e1 e2 : Vec3)
    (h1 : normSq3 e1 = 1) (h2 : normSq3 e2 = 1) (h12 : dot3 e1 e2 = 0) :
    (matFromCols e1 e2 (cross3 e1 e2))ᵀ * matFromCols e1 e2 (cross3 e1 e2) = 1 := by
  have hlag := lagrange_identity3 e1 e2
  rw [h1, h2, h12] at hlag
  have h3 : normSq3 (cross3 e1 e2) = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matFromCols, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · simpa [normSq3, dot3, Fin.sum_univ_three] using h1
  · simpa [dot3, Fin.sum_univ_three] using h12
  · simp [cross3]; ring
  · rw [dot3_comm] at h12; simpa [dot3, Fin.sum_univ_three] using h12
  · simpa [normSq3, dot3, Fin.sum_univ_three] using h2
  · simp [cross3]; ring
  · simp [cross3]; ring
  · simp [cross3]; ring
  · simpa [normSq3, dot3, Fin.sum_univ_three] using h3

private lemma so3_eq_one_of_fixes_noncollinear (R : SO3) (u v : Vec3)
    (hnc : cross3 u v ≠ 0) (hu : R.M.mulVec u = u) (hv : R.M.mulVec v = v) :
    R.M = 1 := by
  have hw : R.M.mulVec (cross3 u v) = cross3 u v := by
    rw [so3_cross3_mulVec, hu, hv]
  let B : Mat3 := matFromCols u v (cross3 u v)
  have hRB : R.M * B = B := by
    ext r c
    fin_cases c
    · simpa [Matrix.mul_apply, B, matFromCols, Matrix.mulVec, dotProduct] using congrFun hu r
    · simpa [Matrix.mul_apply, B, matFromCols, Matrix.mulVec, dotProduct] using congrFun hv r
    · simpa [Matrix.mul_apply, B, matFromCols, Matrix.mulVec, dotProduct] using congrFun hw r
  have hdet_pos : 0 < B.det := by
    dsimp only [B]
    rw [matFromCols_det_cross]
    have hne : normSq3 (cross3 u v) ≠ 0 := fun h0 => hnc ((normSq3_eq_zero _).mp h0)
    exact lt_of_le_of_ne (normSq3_nonneg _) (Ne.symm hne)
  have hmul : B.det • R.M = B.det • (1 : Mat3) := by
    calc
      B.det • R.M = R.M * (B.det • 1) := by simp
      _ = R.M * (B * Matrix.adjugate B) := by rw [Matrix.mul_adjugate]
      _ = (R.M * B) * Matrix.adjugate B := by rw [Matrix.mul_assoc]
      _ = B * Matrix.adjugate B := by rw [hRB]
      _ = B.det • 1 := by rw [Matrix.mul_adjugate]
  ext i j
  have hij := congrFun (congrFun hmul i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ (ne_of_gt hdet_pos) hij

/-! ### Theorem Suite 1: `SE(3)` Group Action, Isometries & Optimal Kabsch Translation -/

/-- **Suite 1 (`SE(3)` Rigid Motions, Pairwise Distance-Map Invariance & Optimal Kabsch Centering)**:
    Formalizes the rigid-motion geometry underlying Sections 3.1, 4.1, and 4.3 (Eq. 6):
    (1) exact `SE(3)` group action composition and invertibility,
    (2) exact `SE(3)`-invariance of the pairwise binned distance map `||x_i - x_j||^2` (Eq. 6),
        squared Euclidean distance, and point-wise RMSD,
    (3) the exact Pythagorean centroid-translation decomposition proving `t*(R) = xBar - R yBar`
        is the unique optimal Kabsch translation for every rotation `R in SO(3)`, and
    (4) the exact Kabsch trace-maximization reduction
        `||R yTilde - xTilde||^2 = ||xTilde||^2 + ||yTilde||^2 - 2 tr(R H)`. -/
theorem solution_se3_group_isometry_and_optimal_translation :
    (∀ {N : ℕ} (g1 g2 : SE3) (x : ComplexConfig N), g1.act (g2.act x) = (g1.comp g2).act x) ∧
    (∀ {N : ℕ} (g : SE3) (x : ComplexConfig N), g.inv.act (g.act x) = x ∧ g.act (g.inv.act x) = x) ∧
    (∀ {N : ℕ} (g : SE3) (x : ComplexConfig N) (i j : Fin N),
      pairDistSq (g.act x) i j = pairDistSq x i j) ∧
    (∀ {N : ℕ} (g : SE3) (x y : ComplexConfig N),
      sqDist (g.act x) (g.act y) = sqDist x y ∧ rmsd (g.act x) (g.act y) = rmsd x y) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (R : SO3) (t : Vec3) (x y : ComplexConfig N),
      sqDist (SE3.act ⟨R, t⟩ y) x =
        sqDist (R.act (centerConfig y)) (centerConfig x) +
          (N : ℝ) * normSq3 (sub3 t (sub3 (centroid x) (R.M.mulVec (centroid y))))) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (R : SO3) (t : Vec3) (x y : ComplexConfig N),
      sqDist (SE3.act ⟨R, sub3 (centroid x) (R.M.mulVec (centroid y))⟩ y) x ≤
        sqDist (SE3.act ⟨R, t⟩ y) x) ∧
    (∀ {N : ℕ} (R : SO3) (x y : ComplexConfig N),
      sqDist (R.act (centerConfig y)) (centerConfig x) =
        configNormSq (centerConfig x) + configNormSq (centerConfig y) -
          2 * Matrix.trace (R.M * kabschCrossCov (centerConfig x) (centerConfig y))) := by
  refine ⟨fun g1 g2 x => se3_act_comp g1 g2 x,
    fun g x => ⟨se3_act_inv_left g x, se3_act_inv_right g x⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro N g x i j
    unfold pairDistSq
    have hsub : sub3 (g.act x i) (g.act x j) = g.R.M.mulVec (sub3 (x i) (x j)) := by
      ext k
      simp [sub3, SE3.act, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsub]
    exact o3_normSq3_mulVec g.R.toO3 _
  · intro N g x y
    have hsq := sqDist_se3_inv g x y
    exact ⟨hsq, by unfold rmsd; rw [hsq]⟩
  · intro N hN R t x y
    exact pythagorean_centroid_decomp hN R t x y
  · intro N hN R t x y
    rw [pythagorean_centroid_decomp hN R t x y,
      pythagorean_centroid_decomp hN R (sub3 (centroid x) (R.M.mulVec (centroid y))) x y]
    have h0 : normSq3 (sub3 (sub3 (centroid x) (R.M.mulVec (centroid y)))
        (sub3 (centroid x) (R.M.mulVec (centroid y)))) = 0 := by
      simp [normSq3, dot3, sub3]
    rw [h0, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) (normSq3_nonneg _))
  · intro N R x y
    exact kabsch_trace_identity R (centerConfig x) (centerConfig y)

/-! ### Theorem Suite 2: Quotient Metric, Chiral Separation & Published Erratum 3 (Proposition 1) -/

/-- **Suite 2 (Quotient Metric on `R^{3N}/SE(3)`, Chiral Enantiomer Separation & Published Erratum 3)**:
    Strengthens Proposition 1 (Conditions 1-2) to a full metric on the quotient `R^{3N}/SE(3)`
    while rigorously auditing Proposition 1 Condition 3 and Appendix A.3 Eq. (`nabla_d`):
    (1) Exact compactness & Kabsch minimizer existence for every pair of complexes,
    (2) Quotient metric axioms: non-negativity, `d(x, y) = 0 <-> exists g in SE(3), g . y = x`,
        symmetry, triangle inequality, double-sided `SE(3)`-invariance, and the exact `1/sqrt(N)`
        RMSD-vs-Euclidean scaling identity clarifying Section 4.1 Eq. (3) vs Appendix A.3,
    (3) Polynomial `SO(3)` trace identity `(1 + tr R)(3 - tr R) = ||R - R^T||_F^2 / 2 >= 0`
        implying `-1 <= tr R <= 3` and proving strict chiral separation of the 4-atom tetrahedral
        enantiomers `tetraL` vs `tetraD = -tetraL` (`d_E(3) = 0`, `d_SE(3) = 4`, `RMSD = 2`),
    (4) **Published Erratum 3a**: Exact directional derivative of `x |-> ||y' - x||` equals
        `<(x - y')/||y' - x||, v>`, proving Appendix A.3 Eq. (`nabla_d`)'s printed
        `+(y' - x)/||y' - x||` has the opposite sign (and its `>= 0` inequality is ill-typed on
        vectors),
    (5) **Published Erratum 3b (Cut-Locus Non-Uniqueness & Non-Differentiability)**: At the
        full-rank 3D chiral enantiomer pair `(tetraL, tetraD)`, distinct proper rotations
        `rotX180 != rotY180` both attain the global minimum `16`, and the premetric slice
        `eps |-> se3Dist (tetraL + eps * tetraCutDir) tetraD` is strictly **non-differentiable**
        at `eps = 0`, proving Proposition 1 Condition 3 fails on the cut locus. -/
theorem solution_quotient_metric_and_chiral_cut_locus_erratum :
    (∀ {N : ℕ} (x y : ComplexConfig N), 0 ≤ se3Dist x y) ∧
    (∀ {N : ℕ} (x y : ComplexConfig N), se3Dist x y = 0 ↔ ∃ g : SE3, g.act y = x) ∧
    (∀ {N : ℕ} (x y : ComplexConfig N), se3Dist x y = se3Dist y x) ∧
    (∀ {N : ℕ} (x y z : ComplexConfig N), se3Dist x z ≤ se3Dist x y + se3Dist y z) ∧
    (∀ {N : ℕ} (g1 g2 : SE3) (x y : ComplexConfig N),
      se3Dist (g1.act x) (g2.act y) = se3Dist x y) ∧
    (∀ {N : ℕ} (x y : ComplexConfig N), se3RMSD x y = se3Dist x y / Real.sqrt (N : ℝ)) ∧
    (∀ R : SO3, -1 ≤ Matrix.trace R.M ∧ Matrix.trace R.M ≤ 3) ∧
    (sqDist (refNegI.act tetraD) tetraL = 0 ∧
      se3SqDist tetraL tetraD = 16 ∧ se3Dist tetraL tetraD = 4 ∧ se3RMSD tetraL tetraD = 2) ∧
    (∀ {N : ℕ} (x y' v : ComplexConfig N), x ≠ y' →
      HasDerivAt (fun ε : ℝ => euclidDist (addScaled x ε v) y')
        (configDot (gradDistTrue x y') v) 0 ∧
      gradDistPrinted x y' = configSmul (-1) (gradDistTrue x y')) ∧
    (IsKabschAligned tetraL tetraD ⟨rotX180, fun _ => 0⟩ ∧
      IsKabschAligned tetraL tetraD ⟨rotY180, fun _ => 0⟩ ∧
      rotX180.act tetraD ≠ rotY180.act tetraD ∧
      ¬ DifferentiableAt ℝ (fun ε : ℝ => se3Dist (addScaled tetraL ε tetraCutDir) tetraD) 0) := by
  refine ⟨fun x y => Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_, so3_trace_bounds, ?_, ?_, ?_⟩
  · intro N x y
    unfold se3Dist
    rw [Real.sqrt_eq_zero (se3SqDist_nonneg x y)]
    constructor
    · intro h0
      obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer x y
      rw [h0] at hEq
      exact ⟨g, (sqDist_eq_zero _ _).mp hEq.symm⟩
    · rintro ⟨g, hg⟩
      apply le_antisymm
      · calc se3SqDist x y ≤ sqDist (g.act y) x := se3SqDist_le x y g
          _ = 0 := by rw [hg]; exact (sqDist_eq_zero x x).mpr rfl
      · exact se3SqDist_nonneg x y
  · intro N x y
    unfold se3Dist
    congr 1
    apply le_antisymm
    · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer y x
      rw [hEq]
      calc se3SqDist x y ≤ sqDist (g.inv.act y) x := se3SqDist_le x y g.inv
        _ = sqDist (g.act (g.inv.act y)) (g.act x) := (sqDist_se3_inv g _ _).symm
        _ = sqDist y (g.act x) := by rw [se3_act_inv_right]
        _ = sqDist (g.act x) y := sqDist_comm _ _
    · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer x y
      rw [hEq]
      calc se3SqDist y x ≤ sqDist (g.inv.act x) y := se3SqDist_le y x g.inv
        _ = sqDist (g.act (g.inv.act x)) (g.act y) := (sqDist_se3_inv g _ _).symm
        _ = sqDist x (g.act y) := by rw [se3_act_inv_right]
        _ = sqDist (g.act y) x := sqDist_comm _ _
  · intro N x y z
    obtain ⟨g1, _, h1⟩ := exists_kabsch_minimizer x y
    obtain ⟨g2, _, h2⟩ := exists_kabsch_minimizer y z
    calc
      se3Dist x z = Real.sqrt (se3SqDist x z) := rfl
      _ ≤ Real.sqrt (sqDist ((g1.comp g2).act z) x) :=
          Real.sqrt_le_sqrt (se3SqDist_le x z (g1.comp g2))
      _ = euclidDist ((g1.comp g2).act z) x := rfl
      _ ≤ euclidDist ((g1.comp g2).act z) (g1.act y) + euclidDist (g1.act y) x :=
          euclidDist_triangle _ _ _
      _ = euclidDist (g2.act z) y + euclidDist (g1.act y) x := by
          unfold euclidDist
          rw [← se3_act_comp g1 g2 z, sqDist_se3_inv g1]
      _ = se3Dist y z + se3Dist x y := by unfold se3Dist euclidDist; rw [h1, h2]
      _ = se3Dist x y + se3Dist y z := add_comm _ _
  · intro N g1 g2 x y
    unfold se3Dist
    congr 1
    apply le_antisymm
    · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer x y
      rw [hEq]
      let g' : SE3 := g1.comp (g.comp g2.inv)
      calc se3SqDist (g1.act x) (g2.act y)
          ≤ sqDist (g'.act (g2.act y)) (g1.act x) := se3SqDist_le _ _ g'
        _ = sqDist (g1.act (g.act y)) (g1.act x) := by
            dsimp only [g']
            rw [← se3_act_comp, ← se3_act_comp, se3_act_inv_left]
        _ = sqDist (g.act y) x := sqDist_se3_inv g1 _ _
    · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer (g1.act x) (g2.act y)
      rw [hEq]
      let g' : SE3 := g1.inv.comp (g.comp g2)
      calc se3SqDist x y ≤ sqDist (g'.act y) x := se3SqDist_le x y g'
        _ = sqDist (g1.act (g'.act y)) (g1.act x) := (sqDist_se3_inv g1 _ _).symm
        _ = sqDist (g.act (g2.act y)) (g1.act x) := by
            dsimp only [g']
            rw [← se3_act_comp, ← se3_act_comp, se3_act_inv_right]
  · intro N x y
    unfold se3RMSD se3Dist
    rw [Real.sqrt_div (se3SqDist_nonneg x y)]
  · refine ⟨?_, se3SqDist_tetraLD, se3Dist_tetraLD, ?_⟩
    · simp [sqDist, normSq3, dot3, sub3, tetraD, tetraL, O3.act, refNegI,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · unfold se3RMSD
      rw [se3SqDist_tetraLD]
      norm_num
  · intro N x y' v hxy
    have hsq_pos : 0 < sqDist x y' := by
      have hne : sqDist x y' ≠ 0 := fun h0 => hxy ((sqDist_eq_zero x y').mp h0)
      exact lt_of_le_of_ne (sqDist_nonneg x y') (Ne.symm hne)
    have hpoly : ∀ ε : ℝ, sqDist (addScaled x ε v) y' =
        sqDist x y' + 2 * configDot (configSub x y') v * ε + configNormSq v * ε ^ 2 := by
      intro ε
      unfold sqDist configDot configNormSq configSub addScaled normSq3 dot3 sub3
      calc
        ∑ i : Fin N, ∑ k : Fin 3, (x i k + ε * v i k - y' i k) * (x i k + ε * v i k - y' i k)
          = (∑ i : Fin N, ∑ k : Fin 3, (x i k - y' i k) * (x i k - y' i k)) +
              (∑ i : Fin N, ∑ k : Fin 3, 2 * ((x i k - y' i k) * v i k) * ε) +
              (∑ i : Fin N, ∑ k : Fin 3, (v i k * v i k) * ε ^ 2) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              ring
        _ = (∑ i : Fin N, ∑ k : Fin 3, (x i k - y' i k) * (x i k - y' i k)) +
              2 * (∑ i : Fin N, ∑ k : Fin 3, (x i k - y' i k) * v i k) * ε +
              (∑ i : Fin N, ∑ k : Fin 3, v i k * v i k) * ε ^ 2 := by
              congr 1
              · congr 1
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have hderiv_sq : HasDerivAt (fun ε : ℝ => sqDist (addScaled x ε v) y')
        (2 * configDot (configSub x y') v) 0 := by
      have heq : (fun ε : ℝ => sqDist (addScaled x ε v) y') =
          fun ε : ℝ => sqDist x y' + 2 * configDot (configSub x y') v * ε + configNormSq v * ε ^ 2 :=
        funext hpoly
      rw [heq]
      have hd1 : HasDerivAt (fun ε : ℝ => sqDist x y' + 2 * configDot (configSub x y') v * ε)
          (2 * configDot (configSub x y') v) 0 := by
        have hmul : HasDerivAt (fun ε : ℝ => 2 * configDot (configSub x y') v * ε)
            (2 * configDot (configSub x y') v) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * configDot (configSub x y') v)
        simpa using hmul.const_add (sqDist x y')
      have hd2 : HasDerivAt (fun ε : ℝ => configNormSq v * ε ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (configNormSq v))
      simpa using hd1.fun_add hd2
    have h0 : sqDist (addScaled x 0 v) y' = sqDist x y' := by simp [hpoly]
    have hderiv_sqrt : HasDerivAt (fun ε : ℝ => euclidDist (addScaled x ε v) y')
        ((2 * configDot (configSub x y') v) / (2 * Real.sqrt (sqDist x y'))) 0 := by
      have hrpow := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hsq_pos))
      have hval : (1 / 2 : ℝ) * (sqDist x y') ^ ((1 / 2 : ℝ) - 1) =
          1 / (2 * Real.sqrt (sqDist x y')) := by
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (sqDist_nonneg x y'), ← Real.sqrt_eq_rpow]
        ring
      have h1 : HasDerivAt (fun u : ℝ => u ^ (1 / 2 : ℝ))
          (1 / (2 * Real.sqrt (sqDist x y'))) (sqDist x y') := hval ▸ hrpow
      have hsqrt_at : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (sqDist x y'))) (sqDist x y') :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall Real.sqrt_eq_rpow)
      have hcomp := (h0 ▸ hsqrt_at).comp 0 hderiv_sq
      have hmul_eq : 1 / (2 * Real.sqrt (sqDist x y')) * (2 * configDot (configSub x y') v) =
          (2 * configDot (configSub x y') v) / (2 * Real.sqrt (sqDist x y')) := by ring
      have hcomp2 : HasDerivAt (fun ε : ℝ => euclidDist (addScaled x ε v) y')
          (1 / (2 * Real.sqrt (sqDist x y')) * (2 * configDot (configSub x y') v)) 0 := by
        simpa [euclidDist, Function.comp_def, h0] using hcomp
      rwa [hmul_eq] at hcomp2
    have hval : (2 * configDot (configSub x y') v) / (2 * Real.sqrt (sqDist x y')) =
        configDot (gradDistTrue x y') v := by
      have hpull : configDot (gradDistTrue x y') v =
          (Real.sqrt (sqDist x y'))⁻¹ * configDot (configSub x y') v := by
        unfold gradDistTrue configSmul configDot euclidDist dot3
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      have hsqrt_ne : Real.sqrt (sqDist x y') ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
      field_simp [hsqrt_ne]
    rw [hval] at hderiv_sqrt
    refine ⟨hderiv_sqrt, ?_⟩
    ext i k
    simp [gradDistPrinted, gradDistTrue, configSmul, configSub]
    ring
  · refine ⟨?_, ?_, nonvacuous.2.2.2.2.1, ?_⟩
    · intro h
      have hval : sqDist (SE3.act ⟨rotX180, fun _ => 0⟩ tetraD) tetraL = 16 := by
        simp [sqDist, normSq3, dot3, sub3, SE3.act, rotX180, tetraD, tetraL, O3.act, refNegI,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
        norm_num
      rw [hval, ← se3SqDist_tetraLD]
      exact se3SqDist_le tetraL tetraD h
    · intro h
      have hval : sqDist (SE3.act ⟨rotY180, fun _ => 0⟩ tetraD) tetraL = 16 := by
        simp [sqDist, normSq3, dot3, sub3, SE3.act, rotY180, tetraD, tetraL, O3.act, refNegI,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
        norm_num
      rw [hval, ← se3SqDist_tetraLD]
      exact se3SqDist_le tetraL tetraD h
    · intro hdiff
      let f : ℝ → ℝ := fun ε => se3Dist (addScaled tetraL ε tetraCutDir) tetraD
      set L : ℝ := deriv f 0
      have hL : HasDerivAt f L 0 := hdiff.hasDerivAt
      have hf0 : f 0 = 4 := by
        have h0 : addScaled tetraL 0 tetraCutDir = tetraL := by ext i k; simp [addScaled]
        dsimp only [f]
        rw [h0]
        exact se3Dist_tetraLD
      have hquad1 : ∀ ε : ℝ,
          sqDist (SE3.act ⟨rotX180, fun _ => 0⟩ tetraD) (addScaled tetraL ε tetraCutDir) =
            16 - 32 * ε + 32 * ε ^ 2 := by
        intro ε
        simp [sqDist, normSq3, dot3, sub3, SE3.act, rotX180, tetraD, tetraL, tetraCutDir,
          configSub, addScaled, SO3.act, O3.act, refNegI, rotY180,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
      have hquad2 : ∀ ε : ℝ,
          sqDist (SE3.act ⟨rotY180, fun _ => 0⟩ tetraD) (addScaled tetraL (-ε) tetraCutDir) =
            16 - 32 * ε + 32 * ε ^ 2 := by
        intro ε
        simp [sqDist, normSq3, dot3, sub3, SE3.act, rotY180, tetraD, tetraL, tetraCutDir,
          configSub, addScaled, SO3.act, O3.act, refNegI, rotX180,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
      have hbound_pos : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → f ε ≤ 4 - 3 * ε := by
        intro ε hε hε4
        have hle1 : se3SqDist (addScaled tetraL ε tetraCutDir) tetraD ≤ (4 - 3 * ε) ^ 2 := by
          calc se3SqDist (addScaled tetraL ε tetraCutDir) tetraD
              ≤ sqDist (SE3.act ⟨rotX180, fun _ => 0⟩ tetraD) (addScaled tetraL ε tetraCutDir) :=
                se3SqDist_le _ _ _
            _ = 16 - 32 * ε + 32 * ε ^ 2 := hquad1 ε
            _ ≤ (4 - 3 * ε) ^ 2 := by nlinarith
        dsimp only [f, se3Dist]
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 - 3 * ε)]
        exact Real.sqrt_le_sqrt hle1
      have hbound_neg : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → f (-ε) ≤ 4 - 3 * ε := by
        intro ε hε hε4
        have hle2 : se3SqDist (addScaled tetraL (-ε) tetraCutDir) tetraD ≤ (4 - 3 * ε) ^ 2 := by
          calc se3SqDist (addScaled tetraL (-ε) tetraCutDir) tetraD
              ≤ sqDist (SE3.act ⟨rotY180, fun _ => 0⟩ tetraD) (addScaled tetraL (-ε) tetraCutDir) :=
                se3SqDist_le _ _ _
            _ = 16 - 32 * ε + 32 * ε ^ 2 := hquad2 ε
            _ ≤ (4 - 3 * ε) ^ 2 := by nlinarith
        dsimp only [f, se3Dist]
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 - 3 * ε)]
        exact Real.sqrt_le_sqrt hle2
      have hlim : Filter.Tendsto (fun h : ℝ => (f h - f 0) / h) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
        have hts : Filter.Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0)) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
          simpa [slope_def_field] using hL.tendsto_slope_zero
        have heq : (fun t : ℝ => t⁻¹ * (f t - f 0)) = fun h : ℝ => (f h - f 0) / h := by
          ext h; ring
        rwa [heq] at hts
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ, hδ_pos, hδ⟩ := hlim 1 (by norm_num)
      let ε : ℝ := min (δ / 2) (1 / 8)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_lt_4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hpos_dist : dist ((f ε - f 0) / ε) L < 1 :=
        hδ (by simp [ne_of_gt hε_pos]) (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_δ)
      have hneg_dist : dist ((f (-ε) - f 0) / (-ε)) L < 1 :=
        hδ (by simp [ne_of_gt hε_pos]) (by simpa [Real.dist_eq, abs_neg, abs_of_pos hε_pos] using hε_lt_δ)
      have hr : (f ε - f 0) / ε ≤ -3 := by
        have hb := hbound_pos ε hε_pos hε_lt_4
        rw [hf0, div_le_iff₀ hε_pos]
        linarith
      have hl : 3 ≤ (f (-ε) - f 0) / (-ε) := by
        have hb := hbound_neg ε hε_pos hε_lt_4
        rw [hf0]
        have hneg_eq : (f (-ε) - 4) / (-ε) = (4 - f (-ε)) / ε := by ring
        rw [hneg_eq, le_div_iff₀ hε_pos]
        linarith
      rw [Real.dist_eq, abs_lt] at hpos_dist hneg_dist
      linarith

/-! ### Theorem Suite 3: Conditional Vector Field, Linear Kabsch Geodesics & Exact Euler Sampler -/

/-- **Suite 3 (Conditional Vector Field, Kabsch Geodesic Optimality, Cut-Locus Escape & Exact Euler)**:
    Proves the dynamical and equivariance theorems for Sections 4.1 (Eq. 4), 4.4 (Algorithm 1 &
    Eq. 11), and Appendix A.3 (Eq. `cvf-apx`):
    (1) **Appendix A.3 Double-Sign-Cancellation Audit**: `d/dt log(1 - t) = -1/(1 - t) < 0` on
        `t < 1`; inserting the repaired gradient `gradDistTrue` into Chen-Lipman's Riemannian
        formula recovers `+(y' - x)/(1 - t) = u_t(x | y')`, whereas inserting Appendix A.3's
        printed `gradDistPrinted` produces the opposite repulsive field `-u_t(x | y')`,
    (2) **Exact Kabsch Optimality Preservation & Linear Premetric Decay**: If `x0'` is Kabsch-aligned
        to `x1` (`IsKabschAligned x0' x1 SE3.id`), then along the linear interpolant
        `x(t) = (1 - t) x0' + t x1`, `SE3.id` remains a global Kabsch minimizer aligning `x1` to
        `x(t)` for EVERY `t in [0, 1]`, yielding exact linear premetric decay
        `se3Dist (x t) x1 = (1 - t) * se3Dist x0' x1`,
    (3) **Immediate Cut-Locus Escape for `t in (0, 1]`**: For any non-collinear complex `x1`
        (`exists i0 i1, cross3 (center x1 i0) (center x1 i1) != 0`), `SE3.id` is the UNIQUE
        Kabsch minimizer aligning `x1` to `x(t)` for all `t in (0, 1]` (escaping any `t = 0`
        cut-locus ambiguity immediately!),
    (4) **Exact Rectified-Flow ODE & Zero-Truncation-Error Euler Update (Eq. 11)**:
        `d/dt x(t) = u_t(x(t) | x1)` for all `t < 1`, and `eulerStep (x t0) x1 t0 t1 = x t1`
        identically (with `eulerStep x x1 t0 1 = x1` at the final step `t1 = 1`),
    (5) **Exact `SE(3)`-Equivariance** of both the conditional vector field and Euler sampler. -/
theorem solution_conditional_vector_field_geodesic_and_euler_exactness :
    (∀ t : ℝ, t < 1 →
      HasDerivAt (fun s : ℝ => Real.log (linearKappa s)) (-(1 / (1 - t))) t) ∧
    (∀ {N : ℕ} (x y' : ComplexConfig N) (t : ℝ), x ≠ y' → t < 1 →
      configSmul (-(1 / (1 - t)) * euclidDist x y' / configNormSq (gradDistTrue x y'))
          (gradDistTrue x y') = condVectorField x y' t ∧
      configSmul (-(1 / (1 - t)) * euclidDist x y' / configNormSq (gradDistPrinted x y'))
          (gradDistPrinted x y') = configSmul (-1) (condVectorField x y' t)) ∧
    (∀ {N : ℕ} (x0' x1 : ComplexConfig N) (t : ℝ),
      0 ≤ t → t ≤ 1 → IsKabschAligned x0' x1 SE3.id →
      IsKabschAligned (linearInterpolant x0' x1 t) x1 SE3.id ∧
      se3Dist (linearInterpolant x0' x1 t) x1 = (1 - t) * se3Dist x0' x1) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (x0' x1 : ComplexConfig N) (t : ℝ) (i0 i1 : Fin N),
      0 < t → t ≤ 1 →
      cross3 (centerConfig x1 i0) (centerConfig x1 i1) ≠ 0 →
      IsKabschAligned x0' x1 SE3.id →
      ∀ g : SE3, IsKabschAligned (linearInterpolant x0' x1 t) x1 g →
        g.R.M = 1 ∧ g.t = 0) ∧
    (∀ {N : ℕ} (x0' x1 : ComplexConfig N) (t : ℝ) (i : Fin N) (k : Fin 3), t < 1 →
      HasDerivAt (fun s : ℝ => linearInterpolant x0' x1 s i k)
        (condVectorField (linearInterpolant x0' x1 t) x1 t i k) t) ∧
    (∀ {N : ℕ} (x0' x1 : ComplexConfig N) (t0 t1 : ℝ), t0 ≠ 1 →
      eulerStep (linearInterpolant x0' x1 t0) x1 t0 t1 = linearInterpolant x0' x1 t1 ∧
      eulerStep x0' x1 t0 1 = x1) ∧
    (∀ {N : ℕ} (g : SE3) (x x1 : ComplexConfig N) (t t0 t1 : ℝ),
      condVectorField (g.act x) (g.act x1) t = g.R.act (condVectorField x x1 t) ∧
      eulerStep (g.act x) (g.act x1) t0 t1 = g.act (eulerStep x x1 t0 t1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hpos : 1 - t ≠ 0 := ne_of_gt (by linarith)
    have hlin : HasDerivAt (fun s : ℝ => linearKappa s) (-1) t := by
      unfold linearKappa
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hlog := hlin.log hpos
    convert hlog using 1
    unfold linearKappa
    ring
  · intro N x y' t hxy ht
    have hsq_pos : 0 < sqDist x y' :=
      lt_of_le_of_ne (sqDist_nonneg x y') (Ne.symm fun h0 => hxy ((sqDist_eq_zero x y').mp h0))
    have hd_pos : 0 < euclidDist x y' := Real.sqrt_pos.mpr hsq_pos
    have hd_ne : euclidDist x y' ≠ 0 := ne_of_gt hd_pos
    have hunit_true : configNormSq (gradDistTrue x y') = 1 := by
      unfold gradDistTrue configNormSq configDot configSmul configSub dot3
      have hfactor : ∑ i : Fin N, ∑ k : Fin 3,
          ((euclidDist x y')⁻¹ * (x i k - y' i k)) * ((euclidDist x y')⁻¹ * (x i k - y' i k)) =
          ((euclidDist x y')⁻¹) ^ 2 * sqDist x y' := by
        unfold sqDist normSq3 dot3 sub3
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hfactor]
      have hsq : euclidDist x y' ^ 2 = sqDist x y' := Real.sq_sqrt (sqDist_nonneg x y')
      rw [← hsq]
      field_simp [hd_ne]
    have hunit_pr : configNormSq (gradDistPrinted x y') = 1 := by
      unfold gradDistPrinted configNormSq configDot configSmul configSub dot3
      have hfactor : ∑ i : Fin N, ∑ k : Fin 3,
          ((euclidDist x y')⁻¹ * (y' i k - x i k)) * ((euclidDist x y')⁻¹ * (y' i k - x i k)) =
          ((euclidDist x y')⁻¹) ^ 2 * sqDist x y' := by
        unfold sqDist normSq3 dot3 sub3
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hfactor]
      have hsq : euclidDist x y' ^ 2 = sqDist x y' := Real.sq_sqrt (sqDist_nonneg x y')
      rw [← hsq]
      field_simp [hd_ne]
    constructor
    · ext i k
      rw [hunit_true, div_one]
      simp only [configSmul, gradDistTrue, configSub, condVectorField]
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith)
      field_simp [hd_ne, h1t]
      ring
    · ext i k
      rw [hunit_pr, div_one]
      simp only [configSmul, gradDistPrinted, configSub, condVectorField]
      have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith)
      field_simp [hd_ne, h1t]
  · intro N x0' x1 t ht0 ht1 halign0
    have hxt_align : IsKabschAligned (linearInterpolant x0' x1 t) x1 SE3.id := by
      intro h
      have hsplit : ∀ g : SE3,
          sqDist (g.act x1) (linearInterpolant x0' x1 t) =
            (1 - t) * sqDist (g.act x1) x0' + t * sqDist (g.act x1) x1 -
              t * (1 - t) * sqDist x1 x0' := by
        intro g
        unfold sqDist linearInterpolant normSq3 dot3 sub3
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsplit SE3.id, hsplit h]
      have h1 : sqDist (SE3.id.act x1) x0' ≤ sqDist (h.act x1) x0' := halign0 h
      have h2 : sqDist (SE3.id.act x1) x1 = 0 := by
        rw [se3_act_id]
        exact (sqDist_eq_zero x1 x1).mpr rfl
      have h3 : 0 ≤ sqDist (h.act x1) x1 := sqDist_nonneg _ _
      nlinarith
    refine ⟨hxt_align, ?_⟩
    have hsq_lin : se3SqDist (linearInterpolant x0' x1 t) x1 = (1 - t) ^ 2 * se3SqDist x0' x1 := by
      have h_lhs : se3SqDist (linearInterpolant x0' x1 t) x1 =
          sqDist (SE3.id.act x1) (linearInterpolant x0' x1 t) := by
        apply le_antisymm
        · exact se3SqDist_le _ _ SE3.id
        · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer (linearInterpolant x0' x1 t) x1
          rw [hEq]
          exact hxt_align g
      have h_rhs : se3SqDist x0' x1 = sqDist (SE3.id.act x1) x0' := by
        apply le_antisymm
        · exact se3SqDist_le _ _ SE3.id
        · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer x0' x1
          rw [hEq]
          exact halign0 g
      rw [h_lhs, h_rhs, se3_act_id]
      unfold sqDist linearInterpolant normSq3 dot3 sub3
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    unfold se3Dist
    rw [hsq_lin, Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq (by linarith : 0 ≤ 1 - t)]
  · intro N hN x0' x1 t i0 i1 ht0 ht1 hnc halign0 g hg
    have hsplit : ∀ h : SE3,
        sqDist (h.act x1) (linearInterpolant x0' x1 t) =
          (1 - t) * sqDist (h.act x1) x0' + t * sqDist (h.act x1) x1 -
            t * (1 - t) * sqDist x1 x0' := by
      intro h
      unfold sqDist linearInterpolant normSq3 dot3 sub3
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have hle := hg SE3.id
    rw [hsplit g, hsplit SE3.id] at hle
    have h1 : sqDist (SE3.id.act x1) x0' ≤ sqDist (g.act x1) x0' := halign0 g
    have h2 : sqDist (SE3.id.act x1) x1 = 0 := by
      rw [se3_act_id]; exact (sqDist_eq_zero x1 x1).mpr rfl
    have h3 : 0 ≤ sqDist (g.act x1) x1 := sqDist_nonneg _ _
    have hgx1_zero : sqDist (g.act x1) x1 = 0 := by nlinarith
    have hpyth := pythagorean_centroid_decomp hN g.R g.t x1 x1
    have hcenter_zero : sqDist (g.R.act (centerConfig x1)) (centerConfig x1) = 0 ∧
        normSq3 (sub3 g.t (sub3 (centroid x1) (g.R.M.mulVec (centroid x1)))) = 0 := by
      have h0 : sqDist (SE3.act ⟨g.R, g.t⟩ x1) x1 = 0 := hgx1_zero
      rw [hpyth] at h0
      have ha : 0 ≤ sqDist (g.R.act (centerConfig x1)) (centerConfig x1) := sqDist_nonneg _ _
      have hb : 0 ≤ normSq3 (sub3 g.t (sub3 (centroid x1) (g.R.M.mulVec (centroid x1)))) :=
        normSq3_nonneg _
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      constructor <;> nlinarith
    have hfix : g.R.act (centerConfig x1) = centerConfig x1 :=
      (sqDist_eq_zero _ _).mp hcenter_zero.1
    have hR1 : g.R.M = 1 :=
      so3_eq_one_of_fixes_noncollinear g.R (centerConfig x1 i0) (centerConfig x1 i1) hnc
        (congrFun hfix i0) (congrFun hfix i1)
    have ht0_vec : g.t = 0 := by
      have hsub0 := (normSq3_eq_zero _).mp hcenter_zero.2
      ext k
      have hk := congrFun hsub0 k
      simp [sub3, hR1] at hk
      exact hk
    exact ⟨hR1, ht0_vec⟩
  · intro N x0' x1 t i k ht
    have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith)
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * x0' i k) (-x0' i k) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (x0' i k)
    have h2 : HasDerivAt (fun s : ℝ => s * x1 i k) (x1 i k) t := by
      simpa using (hasDerivAt_id t).mul_const (x1 i k)
    have hd : HasDerivAt (fun s : ℝ => linearInterpolant x0' x1 s i k) (x1 i k - x0' i k) t := by
      change HasDerivAt (fun s : ℝ => (1 - s) * x0' i k + s * x1 i k) (x1 i k - x0' i k) t
      have hadd := h1.fun_add h2
      have hval : -x0' i k + x1 i k = x1 i k - x0' i k := by ring
      rwa [hval] at hadd
    have hvf : x1 i k - x0' i k = condVectorField (linearInterpolant x0' x1 t) x1 t i k := by
      unfold condVectorField linearInterpolant
      field_simp [h1t]
      ring
    rwa [hvf] at hd
  · intro N x0' x1 t0 t1 ht0
    have h1t0 : 1 - t0 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht0)
    constructor
    · ext i k
      unfold eulerStep linearInterpolant
      field_simp [h1t0]
      ring
    · ext i k
      unfold eulerStep
      field_simp [h1t0]
      ring
  · intro N g x x1 t t0 t1
    constructor
    · ext i k
      simp only [condVectorField, SE3.act, SO3.act, O3.act, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    · ext i k
      simp only [eulerStep, SE3.act, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

/-! ### Theorem Suite 4: CFM-vs-FM Gradient Equivalence & Published Errata 1-2 -/

/-- **Suite 4 (Squared-`L^2` CFM-FM Gradient Equivalence & Published Errata 1, 2a, 2b)**:
    Formalizes Section 3.2 (Eqs. 1-2 & inline `L_FM`) and audits three verbatim errors:
    (1) **Repaired Bias-Variance Identity & Exact Gradient Equivalence (Lipman et al. 2022 Thm. 2)**:
        For any discrete conditional distribution `{(w_k, u_k)}` with `sum w_k = 1`,
        `cfmLossSq w u v = fmLossSq w u v + condFieldVar w u`,
        so for every differentiable parameterization `theta |-> v(theta)`,
        `d/dtheta cfmLossSq w u (v theta) = d/dtheta fmLossSq w u (v theta)`,
    (2) **Published Erratum 2a (Unsquared Norm Falsifies Gradient Equivalence!)**:
        For Section 3.2 Eq. (2)'s verbatim unsquared norm `||v - u||`:
        - Asymmetric conditional law `w = (2/3, 1/3)`, `u = (0, 3)` (mean `1`, median `0`):
          at `theta = 1/2`, `d/dtheta L_CFM = +1/3` while `d/dtheta L_FM = -1` (opposite signs!),
          and `L_CFM(0) = 1 < 4/3 = L_CFM(1)` while `L_FM(1) = 0 < 1 = L_FM(0)`,
        - Symmetric conditional law `w = (1/2, 1/2)`, `u = (-1, 1)` (mean `0`):
          at `theta = 1/2`, `d/dtheta L_CFM = 0` (flat plateau!) while `d/dtheta L_FM = +1 != 0`,
    (3) **Published Erratum 2b (Wrong Sampling Distribution `p_data(x)` vs `p_t(x)` in Sec. 3.2)**:
        Even with squared losses, evaluating `L_FM` at `p_data` instead of `p_t` breaks gradient
        equivalence (explicit 2-state witness giving derivative `2` under `p_t` vs `6` under `p_data`),
    (4) **Published Erratum 1 (Pushforward Eq. 1 Missing Absolute Value)**:
        For any positive prior density `p0 > 0` and improper reflection `refNegI = -I_3`,
        true pushforward `pushforwardLinearTrue p0 (-1) x = p0 (-x) > 0`, whereas verbatim Eq. (1)
        `pushforwardLinearPrinted p0 (-1) x = -p0 (-x) < 0` (strictly negative density!). -/
theorem solution_cfm_fm_gradient_equivalence_and_errata1_2 :
    (∀ {N m : ℕ} (w : Fin m → ℝ) (u : Fin m → ComplexConfig N) (v : ComplexConfig N),
      (∑ k : Fin m, w k = 1) →
      cfmLossSq w u v = fmLossSq w u v + condFieldVar w u) ∧
    (∀ {N m : ℕ} (w : Fin m → ℝ) (u : Fin m → ComplexConfig N)
      (v : ℝ → ComplexConfig N) (dv : ComplexConfig N) (θ : ℝ),
      (∑ k : Fin m, w k = 1) →
      (∀ i c, HasDerivAt (fun s => v s i c) (dv i c) θ) →
      HasDerivAt (fun s => cfmLossSq w u (v s)) (2 * configDot (configSub (v θ) (marginalField w u)) dv) θ ∧
      HasDerivAt (fun s => fmLossSq w u (v s)) (2 * configDot (configSub (v θ) (marginalField w u)) dv) θ) ∧
    (let wA : Fin 2 → ℝ := ![2 / 3, 1 / 3]
     let uA : Fin 2 → ℝ := ![0, 3]
     (∑ k : Fin 2, wA k = 1) ∧
     (∑ k : Fin 2, wA k * uA k = 1) ∧
     HasDerivAt (fun θ : ℝ => cfmLossUnsq1D wA uA θ) (1 / 3) (1 / 2) ∧
     HasDerivAt (fun θ : ℝ => fmLossUnsq1D wA uA θ) (-1) (1 / 2) ∧
     cfmLossUnsq1D wA uA 0 < cfmLossUnsq1D wA uA 1 ∧
     fmLossUnsq1D wA uA 1 < fmLossUnsq1D wA uA 0) ∧
    (let wS : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let uS : Fin 2 → ℝ := ![-1, 1]
     HasDerivAt (fun θ : ℝ => cfmLossUnsq1D wS uS θ) 0 (1 / 2) ∧
     HasDerivAt (fun θ : ℝ => fmLossUnsq1D wS uS θ) 1 (1 / 2)) ∧
    (HasDerivAt (fun θ : ℝ => (θ - 0) ^ 2) 2 1 ∧
     HasDerivAt (fun θ : ℝ => (θ - (-2)) ^ 2) 6 1) ∧
    (∀ (p0 : Vec3 → ℝ) (x : Vec3), 0 < p0 (refNegI.M.mulVec x) →
      0 < pushforwardLinearTrue p0 refNegI.M x ∧
      pushforwardLinearPrinted p0 refNegI.M x < 0 ∧
      pushforwardLinearPrinted p0 refNegI.M x = -pushforwardLinearTrue p0 refNegI.M x) ∧
    (∀ (p0 : Vec3 → ℝ) (R : SO3) (x : Vec3),
      pushforwardLinearPrinted p0 R.M x = pushforwardLinearTrue p0 R.M x) := by
  have hbias : ∀ {N m : ℕ} (w : Fin m → ℝ) (u : Fin m → ComplexConfig N) (v : ComplexConfig N),
      (∑ k : Fin m, w k = 1) → cfmLossSq w u v = fmLossSq w u v + condFieldVar w u := by
    intro N m w u v hw
    unfold cfmLossSq fmLossSq condFieldVar sqDist normSq3 dot3 sub3
    have hpoint : ∀ i : Fin N, ∀ c : Fin 3,
        ∑ k : Fin m, w k * ((v i c - u k i c) * (v i c - u k i c)) =
          (v i c - marginalField w u i c) * (v i c - marginalField w u i c) +
          ∑ k : Fin m, w k * ((u k i c - marginalField w u i c) * (u k i c - marginalField w u i c)) := by
      intro i c
      set μ := marginalField w u i c
      have hsum_u : ∑ k : Fin m, w k * u k i c = μ := rfl
      have hcross : ∑ k : Fin m, w k * (u k i c - μ) = 0 := by
        calc
          ∑ k : Fin m, w k * (u k i c - μ) =
              (∑ k : Fin m, w k * u k i c) - (∑ k : Fin m, w k) * μ := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          _ = μ - 1 * μ := by rw [hsum_u, hw]
          _ = 0 := by ring
      calc
        ∑ k : Fin m, w k * ((v i c - u k i c) * (v i c - u k i c))
          = ∑ k : Fin m, (w k * ((v i c - μ) * (v i c - μ)) -
              2 * (v i c - μ) * (w k * (u k i c - μ)) +
              w k * ((u k i c - μ) * (u k i c - μ))) := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin m, w k) * ((v i c - μ) * (v i c - μ)) -
              2 * (v i c - μ) * (∑ k : Fin m, w k * (u k i c - μ)) +
              ∑ k : Fin m, w k * ((u k i c - μ) * (u k i c - μ)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                ← Finset.mul_sum]
        _ = (v i c - μ) * (v i c - μ) +
              ∑ k : Fin m, w k * ((u k i c - μ) * (u k i c - μ)) := by
              rw [hw, hcross]; ring
    calc
      ∑ k : Fin m, w k * ∑ i : Fin N, ∑ c : Fin 3, (v i c - u k i c) * (v i c - u k i c)
        = ∑ i : Fin N, ∑ c : Fin 3, ∑ k : Fin m, w k * ((v i c - u k i c) * (v i c - u k i c)) := by
            trans ∑ k : Fin m, ∑ i : Fin N, ∑ c : Fin 3, w k * ((v i c - u k i c) * (v i c - u k i c))
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ c : Fin 3,
            ((v i c - marginalField w u i c) * (v i c - marginalField w u i c) +
              ∑ k : Fin m, w k * ((u k i c - marginalField w u i c) * (u k i c - marginalField w u i c))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => hpoint i c
      _ = (∑ i : Fin N, ∑ c : Fin 3,
              (v i c - marginalField w u i c) * (v i c - marginalField w u i c)) +
          ∑ k : Fin m, w k * ∑ i : Fin N, ∑ c : Fin 3,
              (u k i c - marginalField w u i c) * (u k i c - marginalField w u i c) := by
            simp only [Finset.sum_add_distrib]
            congr 1
            trans ∑ k : Fin m, ∑ i : Fin N, ∑ c : Fin 3,
                w k * ((u k i c - marginalField w u i c) * (u k i c - marginalField w u i c))
            · trans ∑ i : Fin N, ∑ k : Fin m, ∑ c : Fin 3,
                  w k * ((u k i c - marginalField w u i c) * (u k i c - marginalField w u i c))
              · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              exact Finset.sum_comm
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.mul_sum]
  refine ⟨hbias, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N m w u v dv θ hw hdv
    have hfm : HasDerivAt (fun s => fmLossSq w u (v s))
        (2 * configDot (configSub (v θ) (marginalField w u)) dv) θ := by
      have hterm : ∀ i : Fin N, ∀ c : Fin 3,
          HasDerivAt (fun s => (v s i c - marginalField w u i c) * (v s i c - marginalField w u i c))
            (2 * ((v θ i c - marginalField w u i c) * dv i c)) θ := by
        intro i c
        have hsub : HasDerivAt (fun s => v s i c - marginalField w u i c) (dv i c) θ :=
          (hdv i c).sub_const _
        have hmul := hsub.fun_mul hsub
        have hval : dv i c * (v θ i c - marginalField w u i c) +
            (v θ i c - marginalField w u i c) * dv i c =
            2 * ((v θ i c - marginalField w u i c) * dv i c) := by ring
        rwa [hval] at hmul
      have hsum : HasDerivAt
          (fun s => ∑ i : Fin N, ∑ c : Fin 3,
            (v s i c - marginalField w u i c) * (v s i c - marginalField w u i c))
          (∑ i : Fin N, ∑ c : Fin 3, 2 * ((v θ i c - marginalField w u i c) * dv i c)) θ :=
        HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun c _ => hterm i c
      have hval : (∑ i : Fin N, ∑ c : Fin 3, 2 * ((v θ i c - marginalField w u i c) * dv i c)) =
          2 * configDot (configSub (v θ) (marginalField w u)) dv := by
        unfold configDot configSub dot3
        simp only [Finset.mul_sum]
      rw [hval] at hsum
      exact hsum
    have hcfm : HasDerivAt (fun s => cfmLossSq w u (v s))
        (2 * configDot (configSub (v θ) (marginalField w u)) dv) θ := by
      have heq : (fun s => cfmLossSq w u (v s)) = fun s => fmLossSq w u (v s) + condFieldVar w u :=
        funext fun s => hbias w u (v s) hw
      rw [heq]
      exact hfm.add_const (condFieldVar w u)
    exact ⟨hcfm, hfm⟩
  · dsimp only
    have hsumw : ∑ k : Fin 2, (![(2 : ℝ) / 3, 1 / 3] : Fin 2 → ℝ) k = 1 := by
      simp [Fin.sum_univ_two]; norm_num
    have hmean : ∑ k : Fin 2, (![(2 : ℝ) / 3, 1 / 3] : Fin 2 → ℝ) k *
        (![(0 : ℝ), 3] : Fin 2 → ℝ) k = 1 := by
      simp [Fin.sum_univ_two]
    refine ⟨hsumw, hmean, ?_, ?_, ?_, ?_⟩
    · have hloc : (fun θ : ℝ => cfmLossUnsq1D ![2 / 3, 1 / 3] ![0, 3] θ) =ᶠ[nhds (1 / 2 : ℝ)]
          fun θ : ℝ => 1 + (1 / 3 : ℝ) * θ := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3)]
          with θ hθ
        simp only [cfmLossUnsq1D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_zero]
        rw [abs_of_pos hθ.1, abs_of_neg (by linarith [hθ.2])]
        ring
      have hd : HasDerivAt (fun θ : ℝ => 1 + (1 / 3 : ℝ) * θ) (1 / 3) (1 / 2) := by
        have hmul : HasDerivAt (fun θ : ℝ => (1 / 3 : ℝ) * θ) (1 / 3) (1 / 2) := by
          simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (1 / 3 : ℝ)
        exact hmul.const_add (1 : ℝ)
      exact hd.congr_of_eventuallyEq hloc
    · have hloc : (fun θ : ℝ => fmLossUnsq1D ![2 / 3, 1 / 3] ![0, 3] θ) =ᶠ[nhds (1 / 2 : ℝ)]
          fun θ : ℝ => 1 - θ := by
        filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with θ hθ
        have hlt : θ < 1 := Set.mem_Iio.mp hθ
        simp only [fmLossUnsq1D, hmean]
        rw [abs_of_neg (by linarith)]
        ring
      have hd : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) (1 / 2) := by
        simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
      exact hd.congr_of_eventuallyEq hloc
    · simp [cfmLossUnsq1D, Fin.sum_univ_two]; norm_num
    · simp [fmLossUnsq1D, Fin.sum_univ_two]
  · dsimp only
    constructor
    · have hloc : (fun θ : ℝ => cfmLossUnsq1D ![1 / 2, 1 / 2] ![-1, 1] θ) =ᶠ[nhds (1 / 2 : ℝ)]
          fun _ : ℝ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
          with θ hθ
        simp only [cfmLossUnsq1D, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_of_pos (by linarith [hθ.1]), abs_of_neg (by linarith [hθ.2])]
        ring
      exact (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hloc
    · have hmeanS : ∑ k : Fin 2, (![(1 : ℝ) / 2, 1 / 2] : Fin 2 → ℝ) k *
          (![(-1 : ℝ), 1] : Fin 2 → ℝ) k = 0 := by
        simp [Fin.sum_univ_two]
      have hloc : (fun θ : ℝ => fmLossUnsq1D ![1 / 2, 1 / 2] ![-1, 1] θ) =ᶠ[nhds (1 / 2 : ℝ)]
          fun θ : ℝ => θ := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with θ hθ
        simp only [fmLossUnsq1D, hmeanS, sub_zero]
        exact abs_of_pos (Set.mem_Ioi.mp hθ)
      exact (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq hloc
  · constructor
    · have h1 := ((hasDerivAt_id (1 : ℝ)).sub_const (0 : ℝ)).fun_pow 2
      have hval : ↑(2 : ℕ) * (id (1 : ℝ) - 0) ^ (2 - 1) * 1 = 2 := by norm_num
      rwa [hval] at h1
    · have h2 := ((hasDerivAt_id (1 : ℝ)).sub_const (-2 : ℝ)).fun_pow 2
      have hval : ↑(2 : ℕ) * (id (1 : ℝ) - (-2)) ^ (2 - 1) * 1 = 6 := by norm_num
      rwa [hval] at h2
  · intro p0 x hp
    have hdet : refNegI.M.det = -1 := by
      simp [refNegI, Matrix.det_fin_three]
    unfold pushforwardLinearTrue pushforwardLinearPrinted
    rw [hdet]
    refine ⟨?_, ?_, ?_⟩
    · simpa using hp
    · linarith
    · norm_num
  · intro p0 R x
    unfold pushforwardLinearTrue pushforwardLinearPrinted
    rw [R.det_one]
    norm_num

/-! ### Theorem Suite 5: CFM-to-FAPE Substitution, Proposition 2 & Published Erratum 4 -/

/-- **Suite 5 (Repaired Proposition 2, Jensen Bound & Published Erratum 4 on Printed Line-82 FAPE)**:
    Formalizes Section 4.4 (Eq. 9) and Appendix A.4 (Proposition 2):
    (1) **Exact Jensen Bound**: `fapePrinted T THat xHat x1 <= fapeTrue T THat xHat x1` for all
        `N >= 1`,
    (2) **Exact `SE(3)`-Invariance of Repaired FAPE**: Transforming `(xHat, THat_i)` by `g1 in SE(3)`
        and `(x1, T_i)` by `g2 in SE(3)` leaves `fapeTrue` strictly invariant,
    (3) **Repaired Proposition 2 (Exact Zero-Loss Characterization)**:
        - Forward: if `g . xHat = x1` and all token frames are globally consistent
          (`T_i o THat_i^{-1} = g`), then `se3Dist xHat x1 = 0` AND `fapeTrue = 0`,
        - Converse: for `N >= 1`, `fapeTrue T THat xHat x1 = 0` implies every frame alignment
          recovers `x1`, hence `se3Dist xHat x1 = 0` (`exists g in SE(3), g . xHat = x1`),
    (4) **Published Erratum 4 (Verbatim Line-82 Norm-Outside-Sum FAPE Falsifies Proposition 2!)**:
        On the rational 2-atom witness (`fapeCounterX1` bond length `6`, `fapeCounterXHat` wrong
        bond length `10`, opposing Pythagorean `(3/5, +-4/5)` frames `fapeCounterTHat`):
        `fapePrinted = 0` IDENTICALLY while `se3SqDist = 8 > 0`, `se3Dist = 2 sqrt(2) > 0`, and
        `fapeTrue = 4 sqrt(2) > 0`, directly disproving Proposition 2 for the printed formula,
    (5) **Objective Non-Equivalence Away from Zero Loss**: Even for repaired `fapeTrue`, when
        `xHat = x1` (`se3Dist = 0`) with perturbed frame `THat_0 = rotPythMinus`, `fapeTrue > 0`,
        proving Section 4.4's claim that substituting FAPE does not change the training objective
        overstates zero-loss equivalence. -/
theorem solution_fape_substitution_proposition2_and_erratum4 :
    (∀ {N : ℕ}, 0 < N → ∀ (T THat : Fin N → SE3) (xHat x1 : ComplexConfig N),
      fapePrinted T THat xHat x1 ≤ fapeTrue T THat xHat x1) ∧
    (∀ {N : ℕ} (g1 g2 : SE3) (T THat : Fin N → SE3) (xHat x1 : ComplexConfig N),
      fapeTrue (fun i => g2.comp (T i)) (fun i => g1.comp (THat i)) (g1.act xHat) (g2.act x1) =
        fapeTrue T THat xHat x1) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (T THat : Fin N → SE3) (xHat x1 : ComplexConfig N) (g : SE3),
      g.act xHat = x1 → (∀ i, SE3.comp (T i) (SE3.inv (THat i)) = g) →
      se3Dist xHat x1 = 0 ∧ fapeTrue T THat xHat x1 = 0) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (T THat : Fin N → SE3) (xHat x1 : ComplexConfig N),
      fapeTrue T THat xHat x1 = 0 →
      (∀ i, alignToTokenFrame (T i) (THat i) xHat = x1) ∧ se3Dist xHat x1 = 0) ∧
    (fapePrinted fapeCounterT fapeCounterTHat fapeCounterXHat fapeCounterX1 = 0 ∧
      se3SqDist fapeCounterX1 fapeCounterXHat = 8 ∧
      se3Dist fapeCounterX1 fapeCounterXHat = 2 * Real.sqrt 2 ∧
      fapeTrue fapeCounterT fapeCounterTHat fapeCounterXHat fapeCounterX1 = 4 * Real.sqrt 2) ∧
    (se3Dist fapeCounterX1 fapeCounterX1 = 0 ∧
      0 < fapeTrue fapeCounterT fapeCounterTHat fapeCounterX1 fapeCounterX1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN T THat xHat x1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    unfold fapePrinted fapeTrue
    rw [le_div_iff₀ hNpos]
    let d_i : Fin N → ComplexConfig N :=
      fun i => configSub (alignToTokenFrame (T i) (THat i) xHat) x1
    have havg_eq : sqDist
        (fun j k => (∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ)) x1 *
        (N : ℝ) ^ 2 =
        configNormSq (fun j k => ∑ i : Fin N, d_i i j k) := by
      unfold sqDist configNormSq configDot normSq3 dot3 sub3 d_i configSub
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiff : ((∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ) - x1 j k) *
          (N : ℝ) = ∑ i : Fin N, (alignToTokenFrame (T i) (THat i) xHat j k - x1 j k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNne]
      calc
        ((∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ) - x1 j k) *
            ((∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ) - x1 j k) *
            (N : ℝ) ^ 2
          = (((∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ) - x1 j k) *
              (N : ℝ)) *
            (((∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ) - x1 j k) *
              (N : ℝ)) := by ring
        _ = (∑ i : Fin N, (alignToTokenFrame (T i) (THat i) xHat j k - x1 j k)) *
            (∑ i : Fin N, (alignToTokenFrame (T i) (THat i) xHat j k - x1 j k)) := by rw [hdiff]
    have htri_sq : configNormSq (fun j k => ∑ i : Fin N, d_i i j k) ≤
        (∑ i : Fin N, Real.sqrt (configNormSq (d_i i))) ^ 2 := by
      have hexp : configNormSq (fun j k => ∑ i : Fin N, d_i i j k) =
          ∑ i1 : Fin N, ∑ i2 : Fin N, configDot (d_i i1) (d_i i2) := by
        unfold configNormSq configDot dot3
        calc
          ∑ j : Fin N, ∑ k : Fin 3, (∑ i1 : Fin N, d_i i1 j k) * (∑ i2 : Fin N, d_i i2 j k)
            = ∑ j : Fin N, ∑ k : Fin 3, ∑ i1 : Fin N, ∑ i2 : Fin N, d_i i1 j k * d_i i2 j k := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i1 _ => Finset.mul_sum _ _ _
          _ = ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin N, ∑ k : Fin 3, d_i i1 j k * d_i i2 j k := by
                trans ∑ j : Fin N, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ k : Fin 3, d_i i1 j k * d_i i2 j k
                · refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
      rw [hexp, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i2 _ => ?_
      have hcs := configDot_sq_le (d_i i1) (d_i i2)
      have hsq : (configDot (d_i i1) (d_i i2)) ^ 2 ≤
          (Real.sqrt (configNormSq (d_i i1)) * Real.sqrt (configNormSq (d_i i2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (configNormSq_nonneg _), Real.sq_sqrt (configNormSq_nonneg _)]
        exact hcs
      have hprod : 0 ≤ Real.sqrt (configNormSq (d_i i1)) * Real.sqrt (configNormSq (d_i i2)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, euclidDist (alignToTokenFrame (T i) (THat i) xHat) x1 :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have hmul_eq : euclidDist
        (fun j k => (∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ)) x1 *
        (N : ℝ) =
        Real.sqrt (sqDist
          (fun j k => (∑ i : Fin N, alignToTokenFrame (T i) (THat i) xHat j k) / (N : ℝ)) x1 *
          (N : ℝ) ^ 2) := by
      unfold euclidDist
      rw [Real.sqrt_mul (sqDist_nonneg _ _), Real.sqrt_sq (le_of_lt hNpos)]
    rw [hmul_eq, havg_eq, ← Real.sqrt_sq hsum_nonneg]
    exact Real.sqrt_le_sqrt htri_sq
  · intro N g1 g2 T THat xHat x1
    unfold fapeTrue
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold alignToTokenFrame euclidDist
    congr 1
    have hclean :
        SE3.act (SE3.comp (g2.comp (T i)) (SE3.inv (g1.comp (THat i)))) (g1.act xHat) =
          g2.act (SE3.act (SE3.comp (T i) (SE3.inv (THat i))) xHat) := by
      have hinv : (g1.comp (THat i)).inv.act (g1.act xHat) = (THat i).inv.act xHat := by
        have h1 : (g1.comp (THat i)).act ((THat i).inv.act xHat) = g1.act xHat := by
          rw [← se3_act_comp, se3_act_inv_right]
        rw [← h1, se3_act_inv_left]
      rw [← se3_act_comp, hinv, ← se3_act_comp, ← se3_act_comp]
    rw [hclean, sqDist_se3_inv g2]
  · intro N hN T THat xHat x1 g hg hframe
    constructor
    · exact (solution_quotient_metric_and_chiral_cut_locus_erratum.2.1 xHat x1).mpr
        ⟨g.inv, by rw [← hg, se3_act_inv_left]⟩
    · unfold fapeTrue
      have hzero : ∀ i : Fin N, euclidDist (alignToTokenFrame (T i) (THat i) xHat) x1 = 0 := by
        intro i
        unfold alignToTokenFrame euclidDist
        rw [hframe i, hg, (sqDist_eq_zero x1 x1).mpr rfl, Real.sqrt_zero]
      simp [hzero]
  · intro N hN T THat xHat x1 hfape
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    unfold fapeTrue at hfape
    have hsum0 : ∑ i : Fin N, euclidDist (alignToTokenFrame (T i) (THat i) xHat) x1 = 0 :=
      (div_eq_zero_iff.mp hfape).resolve_right (ne_of_gt hNpos)
    have hall : ∀ i : Fin N, alignToTokenFrame (T i) (THat i) xHat = x1 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.sqrt_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      exact (sqDist_eq_zero _ _).mp ((Real.sqrt_eq_zero (sqDist_nonneg _ _)).mp hi)
    refine ⟨hall, ?_⟩
    have hi0 : Fin N := ⟨0, hN⟩
    have hact := hall hi0
    unfold alignToTokenFrame at hact
    have hsym := (solution_quotient_metric_and_chiral_cut_locus_erratum.2.1 x1 xHat).mpr
      ⟨SE3.comp (T hi0) (SE3.inv (THat hi0)), hact⟩
    rw [solution_quotient_metric_and_chiral_cut_locus_erratum.2.2.1 xHat x1]
    exact hsym
  · have halign0 : alignToTokenFrame (fapeCounterT 0) (fapeCounterTHat 0) fapeCounterXHat =
        rotPythPlus.act fapeCounterXHat := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [alignToTokenFrame, fapeCounterT, fapeCounterTHat, fapeCounterXHat,
          SE3.act, SE3.comp, SE3.inv, SE3.id, SO3.act, SO3.comp, SO3.inv, SO3.id,
          O3.act, O3.comp, O3.inv, O3.id, rotPythPlus, rotPythMinus,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have halign1 : alignToTokenFrame (fapeCounterT 1) (fapeCounterTHat 1) fapeCounterXHat =
        rotPythMinus.act fapeCounterXHat := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [alignToTokenFrame, fapeCounterT, fapeCounterTHat, fapeCounterXHat,
          SE3.act, SE3.comp, SE3.inv, SE3.id, SO3.act, SO3.comp, SO3.inv, SO3.id,
          O3.act, O3.comp, O3.inv, O3.id, rotPythPlus, rotPythMinus,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hprinted : fapePrinted fapeCounterT fapeCounterTHat fapeCounterXHat fapeCounterX1 = 0 := by
      unfold fapePrinted euclidDist
      have hsq : sqDist
          (fun j k => (∑ i : Fin 2, alignToTokenFrame (fapeCounterT i) (fapeCounterTHat i)
            fapeCounterXHat j k) / (2 : ℝ)) fapeCounterX1 = 0 := by
        simp only [Fin.sum_univ_two, halign0, halign1]
        simp [sqDist, normSq3, dot3, sub3, SO3.act, O3.act, rotPythPlus, rotPythMinus,
          fapeCounterXHat, fapeCounterX1, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_three]
      rw [Nat.cast_ofNat, hsq, Real.sqrt_zero]
    have hse3sq : se3SqDist fapeCounterX1 fapeCounterXHat = 8 := by
      apply le_antisymm
      · have hle := se3SqDist_le fapeCounterX1 fapeCounterXHat SE3.id
        have hid : sqDist (SE3.id.act fapeCounterXHat) fapeCounterX1 = 8 := by
          rw [se3_act_id]
          simp [sqDist, normSq3, dot3, sub3, fapeCounterXHat, fapeCounterX1,
            Fin.sum_univ_two, Fin.sum_univ_three]
          norm_num
        linarith
      · obtain ⟨g, _, hEq⟩ := exists_kabsch_minimizer fapeCounterX1 fapeCounterXHat
        rw [hEq, pythagorean_centroid_decomp (by decide : 0 < 2) g.R g.t fapeCounterX1 fapeCounterXHat]
        have hc1 : centerConfig fapeCounterX1 = fapeCounterX1 := by
          ext i k
          fin_cases k <;> simp [centerConfig, centroid, fapeCounterX1, Fin.sum_univ_two]
        have hcH : centerConfig fapeCounterXHat = fapeCounterXHat := by
          ext i k
          fin_cases k <;> simp [centerConfig, centroid, fapeCounterXHat, Fin.sum_univ_two]
        rw [hc1, hcH, kabsch_trace_identity g.R fapeCounterX1 fapeCounterXHat]
        have hn1 : configNormSq fapeCounterX1 = 18 := by
          simp [configNormSq, configDot, dot3, fapeCounterX1, Fin.sum_univ_two, Fin.sum_univ_three]
          norm_num
        have hnH : configNormSq fapeCounterXHat = 50 := by
          simp [configNormSq, configDot, dot3, fapeCounterXHat, Fin.sum_univ_two, Fin.sum_univ_three]
          norm_num
        have htr : Matrix.trace (g.R.M * kabschCrossCov fapeCounterX1 fapeCounterXHat) =
            30 * g.R.M 0 0 := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, kabschCrossCov,
            fapeCounterX1, fapeCounterXHat, Fin.sum_univ_two, Fin.sum_univ_three]
          ring
        have hR00_le : g.R.M 0 0 ≤ 1 := by
          have hc0 := so3_col_norm_sq g.R 0
          nlinarith [sq_nonneg (g.R.M 1 0), sq_nonneg (g.R.M 2 0)]
        have hpen : 0 ≤ (2 : ℝ) * normSq3 (sub3 g.t (sub3 (centroid fapeCounterX1)
            (g.R.M.mulVec (centroid fapeCounterXHat)))) :=
          mul_nonneg (by norm_num) (normSq3_nonneg _)
        rw [hn1, hnH, htr]
        push_cast
        linarith
    have hse3d : se3Dist fapeCounterX1 fapeCounterXHat = 2 * Real.sqrt 2 := by
      unfold se3Dist
      rw [hse3sq]
      have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hftrue : fapeTrue fapeCounterT fapeCounterTHat fapeCounterXHat fapeCounterX1 =
        4 * Real.sqrt 2 := by
      unfold fapeTrue euclidDist
      simp only [Fin.sum_univ_two, halign0, halign1, Nat.cast_ofNat]
      have h0 : sqDist (rotPythPlus.act fapeCounterXHat) fapeCounterX1 = 32 := by
        simp [sqDist, normSq3, dot3, sub3, SO3.act, O3.act, rotPythPlus, fapeCounterXHat,
          fapeCounterX1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
        norm_num
      have h1 : sqDist (rotPythMinus.act fapeCounterXHat) fapeCounterX1 = 32 := by
        simp [sqDist, normSq3, dot3, sub3, SO3.act, O3.act, rotPythMinus, fapeCounterXHat,
          fapeCounterX1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
        norm_num
      rw [h0, h1]
      have h32 : (32 : ℝ) = 4 ^ 2 * 2 := by norm_num
      rw [h32, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    exact ⟨hprinted, hse3sq, hse3d, hftrue⟩
  · constructor
    · exact (solution_quotient_metric_and_chiral_cut_locus_erratum.2.1 fapeCounterX1 fapeCounterX1).mpr
        ⟨SE3.id, se3_act_id _⟩
    · unfold fapeTrue euclidDist
      simp only [Fin.sum_univ_two, Nat.cast_ofNat]
      have hsq0 : sqDist (alignToTokenFrame (fapeCounterT 0) (fapeCounterTHat 0) fapeCounterX1)
          fapeCounterX1 = 72 / 5 := by
        simp [alignToTokenFrame, fapeCounterT, fapeCounterTHat, fapeCounterX1,
          SE3.act, SE3.comp, SE3.inv, SE3.id, SO3.comp, SO3.inv, SO3.id,
          O3.comp, O3.inv, O3.id, rotPythMinus, sqDist, normSq3, dot3, sub3,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
        norm_num
      have hpos0 : 0 < Real.sqrt (sqDist (alignToTokenFrame (fapeCounterT 0) (fapeCounterTHat 0)
          fapeCounterX1) fapeCounterX1) := by
        rw [hsq0]
        exact Real.sqrt_pos.mpr (by norm_num)
      have hnonneg1 : 0 ≤ Real.sqrt (sqDist (alignToTokenFrame (fapeCounterT 1) (fapeCounterTHat 1)
          fapeCounterX1) fapeCounterX1) := Real.sqrt_nonneg _
      linarith

/-! ### Theorem Suite 6: Protein/Ligand Local Frames, Gram-Schmidt Equivariance & Published Erratum 5 -/

/-- **Suite 6 (Protein Backbone Local Frames, Gram-Schmidt `SO(3)` Proof & Published Erratum 5)**:
    Audits Appendix A.1 (`7-appendix.tex` line 4 vs Figure 5 caption) and Appendix A.2:
    (1) **Published Erratum 5 (Appendix A.1 Raw Axis Frame Fails Orthogonality & `SO(3)`)**:
        For any two non-collinear bond vectors `v1 = pN - pCa`, `v2 = pC - pCa` with normalized
        directions `e1, u2`:
        - `(M_raw^T M_raw) 0 1 = <e1, u2> = cos(theta)` and `det(M_raw) = 1 - <e1, u2>^2 = sin^2(theta)`,
        - Thus `M_raw` is orthogonal (`M_raw^T M_raw = 1`) **iff** `<e1, u2> = 0` (`theta = 90 deg`),
        - On the concrete tetrahedral `sp^3` peptide witness (`peptideN = (1,1,1)`,
          `peptideCa = (0,0,0)`, `peptideC = (1,-1,-1)`, `cos theta = -1/3`, `theta ~ 109.47 deg`):
          `(M_raw^T M_raw) 0 1 = -1/3 != 0` and `det(M_raw) = 8/9 < 1`, so `M_raw` is NOT in `SO(3)`,
    (2) **Repaired Gram-Schmidt Frame Theorem (`gramSchmidtFrameMat` in `SO(3)`)**:
        For ANY three non-collinear atoms `(pN, pCa, pC)` (`cross3 (pN - pCa) (pC - pCa) != 0`),
        `R = gramSchmidtFrameMat pN pCa pC` satisfies `R^T * R = 1` AND `det R = 1`,
    (3) **Global `SE(3)`-Equivariance (and Chirality Sensitivity)**:
        For any proper rigid motion `g = (Q, t) in SE(3)`,
        `gramSchmidtFrameMat (g pN) (g pCa) (g pC) = Q.M * gramSchmidtFrameMat pN pCa pC`,
        whereas improper reflection `refNegI = -I_3` inverts the cross-product third axis
        (`cross3 (-e1) (-e2) = +(e1 x e2) != -(e1 x e2)`), reversing handedness. -/
theorem solution_protein_frame_gram_schmidt_and_erratum5 :
    (∀ pN pCa pC : Vec3, pN ≠ pCa → pC ≠ pCa →
      let e1 := smul3 ((norm3 (sub3 pN pCa))⁻¹) (sub3 pN pCa)
      let u2 := smul3 ((norm3 (sub3 pC pCa))⁻¹) (sub3 pC pCa)
      let M := rawProteinFrameMat pN pCa pC
      (Mᵀ * M) 0 1 = dot3 e1 u2 ∧
      M.det = 1 - (dot3 e1 u2) ^ 2 ∧
      (Mᵀ * M = 1 ↔ dot3 e1 u2 = 0)) ∧
    ((rawProteinFrameMat peptideN peptideCa peptideC)ᵀ *
        rawProteinFrameMat peptideN peptideCa peptideC) 0 1 = -(1 / 3) ∧
    (rawProteinFrameMat peptideN peptideCa peptideC).det = 8 / 9 ∧
    (∀ pN pCa pC : Vec3, cross3 (sub3 pN pCa) (sub3 pC pCa) ≠ 0 →
      (gramSchmidtFrameMat pN pCa pC)ᵀ * gramSchmidtFrameMat pN pCa pC = 1 ∧
      (gramSchmidtFrameMat pN pCa pC).det = 1) ∧
    (∀ (g : SE3) (pN pCa pC : Vec3), cross3 (sub3 pN pCa) (sub3 pC pCa) ≠ 0 →
      gramSchmidtFrameMat (add3 (g.R.M.mulVec pN) g.t)
        (add3 (g.R.M.mulVec pCa) g.t) (add3 (g.R.M.mulVec pC) g.t) =
        g.R.M * gramSchmidtFrameMat pN pCa pC) ∧
    (∀ u v : Vec3, cross3 (refNegI.M.mulVec u) (refNegI.M.mulVec v) = cross3 u v ∧
      refNegI.M.mulVec (cross3 u v) = smul3 (-1) (cross3 u v)) := by
  have hunit : ∀ v : Vec3, v ≠ 0 → normSq3 (smul3 ((norm3 v)⁻¹) v) = 1 := by
    intro v hv
    have hpos : 0 < normSq3 v :=
      lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm fun h0 => hv ((normSq3_eq_zero v).mp h0))
    have hne : norm3 v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsq : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)
    unfold normSq3 dot3 smul3
    have hfac : ∑ k : Fin 3, ((norm3 v)⁻¹ * v k) * ((norm3 v)⁻¹ * v k) =
        ((norm3 v)⁻¹) ^ 2 * normSq3 v := by
      unfold normSq3 dot3
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfac, ← hsq]
    field_simp [hne]
  have hraw_props : ∀ pN pCa pC : Vec3, pN ≠ pCa → pC ≠ pCa →
      let e1 := smul3 ((norm3 (sub3 pN pCa))⁻¹) (sub3 pN pCa)
      let u2 := smul3 ((norm3 (sub3 pC pCa))⁻¹) (sub3 pC pCa)
      let M := rawProteinFrameMat pN pCa pC
      (Mᵀ * M) 0 1 = dot3 e1 u2 ∧
      M.det = 1 - (dot3 e1 u2) ^ 2 ∧
      (Mᵀ * M = 1 ↔ dot3 e1 u2 = 0) := by
    intro pN pCa pC hN hC
    dsimp only
    have hv1 : sub3 pN pCa ≠ 0 := fun h0 =>
      hN (by ext k; have hk := congrFun h0 k; simp [sub3] at hk; linarith)
    have hv2 : sub3 pC pCa ≠ 0 := fun h0 =>
      hC (by ext k; have hk := congrFun h0 k; simp [sub3] at hk; linarith)
    let e1 := smul3 ((norm3 (sub3 pN pCa))⁻¹) (sub3 pN pCa)
    let u2 := smul3 ((norm3 (sub3 pC pCa))⁻¹) (sub3 pC pCa)
    have hM_eq : rawProteinFrameMat pN pCa pC = matFromCols e1 u2 (cross3 e1 u2) := rfl
    have he1 : normSq3 e1 = 1 := hunit _ hv1
    have hu2 : normSq3 u2 = 1 := hunit _ hv2
    have h01 : ((rawProteinFrameMat pN pCa pC)ᵀ * rawProteinFrameMat pN pCa pC) 0 1 = dot3 e1 u2 := by
      rw [hM_eq]
      simp [matFromCols, Matrix.mul_apply, Matrix.transpose_apply, dot3, Fin.sum_univ_three]
    have hdet : (rawProteinFrameMat pN pCa pC).det = 1 - (dot3 e1 u2) ^ 2 := by
      rw [hM_eq, matFromCols_det_cross]
      have hlag := lagrange_identity3 e1 u2
      rw [he1, hu2, one_mul] at hlag
      linarith
    refine ⟨h01, hdet, ?_⟩
    constructor
    · intro horth
      have h := congrFun (congrFun horth 0) 1
      rw [h01] at h
      simpa using h
    · intro hperp
      rw [hM_eq]
      exact matFromCols_ortho_of_orthonormal e1 u2 he1 hu2 hperp
  have hpepN : peptideN ≠ peptideCa := by
    intro h
    have h0 := congrFun h 0
    simp [peptideN, peptideCa] at h0
  have hpepC : peptideC ≠ peptideCa := by
    intro h
    have h0 := congrFun h 0
    simp [peptideC, peptideCa] at h0
  have hpep_dot : dot3 (smul3 ((norm3 (sub3 peptideN peptideCa))⁻¹) (sub3 peptideN peptideCa))
      (smul3 ((norm3 (sub3 peptideC peptideCa))⁻¹) (sub3 peptideC peptideCa)) = -(1 / 3) := by
    have hn1 : norm3 (sub3 peptideN peptideCa) = Real.sqrt 3 := by
      unfold norm3
      rw [nonvacuous.2.2.2.2.2.2.1]
    have hn2 : norm3 (sub3 peptideC peptideCa) = Real.sqrt 3 := by
      unfold norm3
      rw [nonvacuous.2.2.2.2.2.2.2.1]
    rw [hn1, hn2]
    have hpull : dot3 (smul3 ((Real.sqrt 3)⁻¹) (sub3 peptideN peptideCa))
        (smul3 ((Real.sqrt 3)⁻¹) (sub3 peptideC peptideCa)) =
        ((Real.sqrt 3)⁻¹) ^ 2 * dot3 (sub3 peptideN peptideCa) (sub3 peptideC peptideCa) := by
      unfold dot3 smul3
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, nonvacuous.2.2.2.2.2.1]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne3]
    rw [hsq3]
  refine ⟨hraw_props, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hraw_props peptideN peptideCa peptideC hpepN hpepC).1, hpep_dot]
  · rw [(hraw_props peptideN peptideCa peptideC hpepN hpepC).2.1, hpep_dot]
    norm_num
  · intro pN pCa pC hnc
    let v1 := sub3 pN pCa
    let v2 := sub3 pC pCa
    have hv1_ne : v1 ≠ 0 := by
      intro h0
      apply hnc
      ext k
      change cross3 v1 v2 k = 0
      rw [h0]
      fin_cases k <;> simp [cross3]
    let e1 := smul3 ((norm3 v1)⁻¹) v1
    have he1_unit : normSq3 e1 = 1 := hunit v1 hv1_ne
    let w2 := sub3 v2 (smul3 (dot3 e1 v2) e1)
    have hw2_perp : dot3 e1 w2 = 0 := by
      have hexp : dot3 e1 w2 = dot3 e1 v2 - dot3 e1 v2 * normSq3 e1 := by
        dsimp only [w2]
        simp only [dot3, normSq3, sub3, smul3, Fin.sum_univ_three]
        ring
      rw [hexp, he1_unit]
      ring
    have hw2_ne : w2 ≠ 0 := by
      intro h0
      apply hnc
      have hv2_eq : v2 = smul3 (dot3 e1 v2) e1 := by
        ext k
        have hk : v2 k - dot3 e1 v2 * e1 k = 0 := congrFun h0 k
        change v2 k = dot3 e1 v2 * e1 k
        linarith
      ext k
      have hv1_eq : v1 = smul3 (norm3 v1) e1 := by
        have hpos : 0 < normSq3 v1 :=
          lt_of_le_of_ne (normSq3_nonneg v1) (Ne.symm fun h => hv1_ne ((normSq3_eq_zero v1).mp h))
        have hne : norm3 v1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        ext j
        change v1 j = norm3 v1 * ((norm3 v1)⁻¹ * v1 j)
        field_simp [hne]
      change cross3 v1 v2 k = 0
      rw [hv1_eq, hv2_eq]
      fin_cases k <;> simp [cross3, smul3] <;> ring
    let e2 := smul3 ((norm3 w2)⁻¹) w2
    have he2_unit : normSq3 e2 = 1 := hunit w2 hw2_ne
    have he12_perp : dot3 e1 e2 = 0 := by
      have hexp : dot3 e1 e2 = (norm3 w2)⁻¹ * dot3 e1 w2 := by
        unfold e2 dot3 smul3
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, hw2_perp, mul_zero]
    have hGS_eq : gramSchmidtFrameMat pN pCa pC = matFromCols e1 e2 (cross3 e1 e2) := rfl
    rw [hGS_eq]
    refine ⟨matFromCols_ortho_of_orthonormal e1 e2 he1_unit he2_unit he12_perp, ?_⟩
    rw [matFromCols_det_cross]
    have hlag := lagrange_identity3 e1 e2
    rw [he1_unit, he2_unit, he12_perp] at hlag
    linarith
  · intro g pN pCa pC _hnc
    let v1 := sub3 pN pCa
    let v2 := sub3 pC pCa
    have hgv1 : sub3 (add3 (g.R.M.mulVec pN) g.t) (add3 (g.R.M.mulVec pCa) g.t) = g.R.M.mulVec v1 := by
      ext k; simp [sub3, add3, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hgv2 : sub3 (add3 (g.R.M.mulVec pC) g.t) (add3 (g.R.M.mulVec pCa) g.t) = g.R.M.mulVec v2 := by
      ext k; simp [sub3, add3, v2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hnorm_v1 : norm3 (g.R.M.mulVec v1) = norm3 v1 := by
      unfold norm3; rw [o3_normSq3_mulVec g.R.toO3 v1]
    let e1 := smul3 ((norm3 v1)⁻¹) v1
    have hge1 : smul3 ((norm3 (g.R.M.mulVec v1))⁻¹) (g.R.M.mulVec v1) = g.R.M.mulVec e1 := by
      rw [hnorm_v1]
      ext k
      simp [e1, smul3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hdot_eq : dot3 (g.R.M.mulVec e1) (g.R.M.mulVec v2) = dot3 e1 v2 :=
      o3_dot3_mulVec g.R.toO3 e1 v2
    let w2 := sub3 v2 (smul3 (dot3 e1 v2) e1)
    have hgw2 : sub3 (g.R.M.mulVec v2) (smul3 (dot3 (g.R.M.mulVec e1) (g.R.M.mulVec v2)) (g.R.M.mulVec e1)) =
        g.R.M.mulVec w2 := by
      rw [hdot_eq]
      ext k
      simp [w2, sub3, smul3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hnorm_w2 : norm3 (g.R.M.mulVec w2) = norm3 w2 := by
      unfold norm3; rw [o3_normSq3_mulVec g.R.toO3 w2]
    let e2 := smul3 ((norm3 w2)⁻¹) w2
    have hge2 : smul3 ((norm3 (g.R.M.mulVec w2))⁻¹) (g.R.M.mulVec w2) = g.R.M.mulVec e2 := by
      rw [hnorm_w2]
      ext k
      simp [e2, smul3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hge3 : cross3 (g.R.M.mulVec e1) (g.R.M.mulVec e2) = g.R.M.mulVec (cross3 e1 e2) :=
      (so3_cross3_mulVec g.R e1 e2).symm
    have hlhs : gramSchmidtFrameMat (add3 (g.R.M.mulVec pN) g.t)
        (add3 (g.R.M.mulVec pCa) g.t) (add3 (g.R.M.mulVec pC) g.t) =
        matFromCols (g.R.M.mulVec e1) (g.R.M.mulVec e2) (g.R.M.mulVec (cross3 e1 e2)) := by
      unfold gramSchmidtFrameMat
      dsimp only
      rw [hgv1, hgv2, hge1, hgw2, hge2, hge3]
    have hrhs : gramSchmidtFrameMat pN pCa pC = matFromCols e1 e2 (cross3 e1 e2) := rfl
    rw [hlhs, hrhs]
    ext r c
    fin_cases c <;> simp [matFromCols, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro u v
    constructor
    · ext k
      fin_cases k <;> simp [cross3, refNegI, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext k
      fin_cases k <;> simp [cross3, refNegI, smul3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Theorem Suite 7: Gaussian Continuity Equation, Multi-Scale Biotoken FAPE & Table 1 Audit -/

/-- **Suite 7 (Exact Gaussian Continuity Equation, Multi-Scale Biotoken FAPE & Table 1 Audit)**:
    Formalizes the probabilistic flow dynamics, multi-scale biotoken loss (Section 4.4 Eq. 10),
    and empirical Table 1 benchmark metrics (Section 5.2, Appendix A.5):
    (1) **Exact Continuity Equation PDE**: For every `sigma0 > 0`, `x1, x in R`, and `t < 1`,
        the conditional Gaussian path `p_t(x | x1)` (`sigma_t = (1 - t) sigma0`, `sigma_data = 10`)
        and conditional velocity `u_t(x | x1) = (x1 - x)/(1 - t)` satisfy
        `d_t p_t(x | x1) + d_x (p_t(x | x1) * u_t(x | x1)) = 0` identically (with `HasDerivAt`),
        plus strictly positive density and quadratic variance contraction `(1 - t)^2 * 100`,
    (2) **Multi-Scale Biotoken Pair Decomposition & Relative Scale Boost**:
        Exact pair count `N^2 = N_p^2 + 2 N_p N_m + N_m^2` (on luminespib `2GJ` with `N_p = 200`,
        `N_m = 33`, `N_p^2 = 40000 > 36 * 1089 = 36 * N_m^2`), exact ligand-vs-protein sensitivity
        amplification `Z_pp / Z_ll > 1` when `0 < Z_ll < Z_pp`, and two-stage training loss
        monotonicity (`stage2 >= stage1` for `(0.5, 0.5, 0.5, 0.3)` vs `(0.5, 0, 0, 0.3)`),
    (3) **Table 1 Evaluation Benchmark Audit (`SAM, FAD, IAI, OQO`)**:
        Exact macro-averages `AtomFlow-H = 57/100`, `AtomFlow-N = 50/100`,
        `RFDiffusionAA = 52/100`, `RFDiffusion = 13/40 = 325/1000` (rounding to `0.33`), plus
        strict out-of-distribution generalization advantage on unseen ligands (`IAI, OQO`):
        `AtomFlow-H (66/100) > AtomFlow-N (56/100) > RFDiffusionAA (45/100) > RFDiffusion (38/100)`. -/
theorem solution_multiscale_loss_continuity_and_benchmark_audit :
    (∀ (sigma0 x1 t x : ℝ), 0 < sigma0 → t < 1 →
      0 < condGauss1D sigma0 x1 t x ∧
      ∃ dt dx : ℝ,
        HasDerivAt (fun s : ℝ => condGauss1D sigma0 x1 s x) dt t ∧
        HasDerivAt (fun y : ℝ => condGauss1D sigma0 x1 t y * condVel1D x1 t y) dx x ∧
        dt + dx = 0) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      ((1 - t) * atomFlowSigmaData) ^ 2 = 100 * (1 - t) ^ 2 ∧
      ((1 - t) * atomFlowSigmaData) ^ 2 ≤ 100) ∧
    (∀ Np Nm : ℕ, (Np + Nm) ^ 2 = Np ^ 2 + 2 * Np * Nm + Nm ^ 2) ∧
    ((200 : ℕ) ^ 2 > 36 * (33 : ℕ) ^ 2) ∧
    (∀ (e Zpp Zll : ℝ), 0 < e → 0 < Zll → Zll < Zpp →
      scaledFapeBlock e Zll / scaledFapeBlock e Zpp = Zpp / Zll ∧
      1 < scaledFapeBlock e Zll / scaledFapeBlock e Zpp) ∧
    (∀ (Lpp Lpl Lll Laux : ℝ), 0 ≤ Lpp → 0 ≤ Lpl → 0 ≤ Lll → 0 ≤ Laux →
      atomFlowTotalLoss (1 / 2) 0 0 (3 / 10) Lpp Lpl Lll Laux ≤
        atomFlowTotalLoss (1 / 2) (1 / 2) (1 / 2) (3 / 10) Lpp Lpl Lll Laux) ∧
    (evalMacroAvg (60 / 100) (36 / 100) (58 / 100) (74 / 100) = 57 / 100 ∧
      evalMacroAvg (50 / 100) (38 / 100) (58 / 100) (54 / 100) = 50 / 100 ∧
      evalMacroAvg (60 / 100) (58 / 100) (48 / 100) (42 / 100) = 52 / 100 ∧
      evalMacroAvg (4 / 100) (50 / 100) (44 / 100) (32 / 100) = 13 / 40 ∧
      unseenAvg (58 / 100) (74 / 100) = 66 / 100 ∧
      unseenAvg (58 / 100) (54 / 100) = 56 / 100 ∧
      unseenAvg (48 / 100) (42 / 100) = 45 / 100 ∧
      unseenAvg (44 / 100) (32 / 100) = 38 / 100) := by
  refine ⟨?_, ?_, fun Np Nm => by ring, by norm_num, ?_, ?_, ?_⟩
  · intro sigma0 x1 t x hsig ht
    have h1t_pos : 0 < 1 - t := by linarith
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
    have hsig_ne : sigma0 ≠ 0 := ne_of_gt hsig
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt h2pi_pos
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0) := by positivity
    have hden_ne : Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0) ≠ 0 := ne_of_gt hden_pos
    have hpos : 0 < condGauss1D sigma0 x1 t x := by
      unfold condGauss1D
      exact mul_pos (inv_pos.mpr hden_pos) (Real.exp_pos _)
    refine ⟨hpos, ?_⟩
    let p : ℝ := condGauss1D sigma0 x1 t x
    let dt : ℝ := p * (1 / (1 - t) + (x - t * x1) * (x1 - x) / (sigma0 ^ 2 * (1 - t) ^ 3))
    let dx : ℝ := -dt
    refine ⟨dt, dx, ?_, ?_, by ring⟩
    · -- Time derivative `d/ds condGauss1D sigma0 x1 s x` at `s = t`
      have hA : HasDerivAt (fun s : ℝ => (Real.sqrt (2 * Real.pi) * ((1 - s) * sigma0))⁻¹)
          ((Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0))⁻¹ * (1 / (1 - t))) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * sigma0) (-sigma0) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const sigma0
        have hlin : HasDerivAt (fun s : ℝ => Real.sqrt (2 * Real.pi) * ((1 - s) * sigma0))
            (-(Real.sqrt (2 * Real.pi) * sigma0)) t := by
          have hcm := h1.const_mul (Real.sqrt (2 * Real.pi))
          have hval : Real.sqrt (2 * Real.pi) * -sigma0 = -(Real.sqrt (2 * Real.pi) * sigma0) := by ring
          rwa [hval] at hcm
        have hinv := hlin.inv hden_ne
        have hval : -(-(Real.sqrt (2 * Real.pi) * sigma0)) /
            (Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0)) ^ 2 =
            (Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0))⁻¹ * (1 / (1 - t)) := by
          field_simp [h2pi_ne, h1t_ne, hsig_ne]
        rwa [hval] at hinv
      have hq : HasDerivAt (fun s : ℝ => -((x - s * x1) ^ 2) / (2 * ((1 - s) * sigma0) ^ 2))
          ((x - t * x1) * (x1 - x) / (sigma0 ^ 2 * (1 - t) ^ 3)) t := by
        have hnum : HasDerivAt (fun s : ℝ => x - s * x1) (-x1) t := by
          simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).mul_const x1)
        have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have hr : HasDerivAt (fun s : ℝ => (x - s * x1) / (1 - s))
            ((x - x1) / (1 - t) ^ 2) t := by
          have hd := hnum.fun_div hden h1t_ne
          have hval : (-x1 * (1 - t) - (x - t * x1) * -1) / (1 - t) ^ 2 =
              (x - x1) / (1 - t) ^ 2 := by ring
          rwa [hval] at hd
        have hsq := hr.fun_pow 2
        have hscale := hsq.const_mul (-(1 / (2 * sigma0 ^ 2)))
        have heq : (fun s : ℝ => -(1 / (2 * sigma0 ^ 2)) * ((x - s * x1) / (1 - s)) ^ 2) =ᶠ[nhds t]
            fun s : ℝ => -((x - s * x1) ^ 2) / (2 * ((1 - s) * sigma0) ^ 2) := by
          filter_upwards [Iio_mem_nhds ht] with s hs
          have h1s : 1 - s ≠ 0 := ne_of_gt (by linarith [Set.mem_Iio.mp hs])
          field_simp [h1s, hsig_ne]
        have hcongr := hscale.congr_of_eventuallyEq heq.symm
        have hval : -(1 / (2 * sigma0 ^ 2)) *
            (↑(2 : ℕ) * ((x - t * x1) / (1 - t)) ^ (2 - 1) * ((x - x1) / (1 - t) ^ 2)) =
            (x - t * x1) * (x1 - x) / (sigma0 ^ 2 * (1 - t) ^ 3) := by
          norm_num
          field_simp [h1t_ne, hsig_ne]
          ring
        rwa [hval] at hcongr
      have hE := hq.exp
      have hprod := hA.fun_mul hE
      have hval : (Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0))⁻¹ * (1 / (1 - t)) *
          Real.exp (-((x - t * x1) ^ 2) / (2 * ((1 - t) * sigma0) ^ 2)) +
          (Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0))⁻¹ *
            (Real.exp (-((x - t * x1) ^ 2) / (2 * ((1 - t) * sigma0) ^ 2)) *
              ((x - t * x1) * (x1 - x) / (sigma0 ^ 2 * (1 - t) ^ 3))) = dt := by
        dsimp only [dt, p, condGauss1D]
        ring
      rwa [hval] at hprod
    · -- Spatial derivative `d/dy (condGauss1D sigma0 x1 t y * condVel1D x1 t y)` at `y = x`
      have hp_x : HasDerivAt (fun y : ℝ => condGauss1D sigma0 x1 t y)
          (p * (-(x - t * x1) / (sigma0 ^ 2 * (1 - t) ^ 2))) x := by
        have hsq : HasDerivAt (fun y : ℝ => (y - t * x1) ^ 2) (2 * (x - t * x1)) x := by
          have h0 := ((hasDerivAt_id x).sub_const (t * x1)).fun_pow 2
          have hval : ↑(2 : ℕ) * (id x - t * x1) ^ (2 - 1) * 1 = 2 * (x - t * x1) := by
            simp
          rwa [hval] at h0
        have hq : HasDerivAt (fun y : ℝ => -((y - t * x1) ^ 2) / (2 * ((1 - t) * sigma0) ^ 2))
            (-(x - t * x1) / (sigma0 ^ 2 * (1 - t) ^ 2)) x := by
          have hd := hsq.fun_neg.div_const (2 * ((1 - t) * sigma0) ^ 2)
          have hval : -(2 * (x - t * x1)) / (2 * ((1 - t) * sigma0) ^ 2) =
              -(x - t * x1) / (sigma0 ^ 2 * (1 - t) ^ 2) := by
            field_simp [h1t_ne, hsig_ne]
          rwa [hval] at hd
        have hexp := (hq.exp).const_mul ((Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0))⁻¹)
        have hval : (Real.sqrt (2 * Real.pi) * ((1 - t) * sigma0))⁻¹ *
            (Real.exp (-((x - t * x1) ^ 2) / (2 * ((1 - t) * sigma0) ^ 2)) *
              (-(x - t * x1) / (sigma0 ^ 2 * (1 - t) ^ 2))) =
            p * (-(x - t * x1) / (sigma0 ^ 2 * (1 - t) ^ 2)) := by
          dsimp only [p, condGauss1D]
          ring
        rwa [hval] at hexp
      have hu_x : HasDerivAt (fun y : ℝ => condVel1D x1 t y) (-(1 / (1 - t))) x := by
        unfold condVel1D
        have hnum : HasDerivAt (fun y : ℝ => x1 - y) (-1) x := by
          simpa using (hasDerivAt_const x x1).fun_sub (hasDerivAt_id x)
        have hd := hnum.div_const (1 - t)
        have hval : (-1 : ℝ) / (1 - t) = -(1 / (1 - t)) := by ring
        rwa [hval] at hd
      have hprod := hp_x.fun_mul hu_x
      have hval : p * (-(x - t * x1) / (sigma0 ^ 2 * (1 - t) ^ 2)) * condVel1D x1 t x +
          condGauss1D sigma0 x1 t x * -(1 / (1 - t)) = dx := by
        dsimp only [dx, dt, condVel1D, p]
        field_simp [h1t_ne, hsig_ne]
        ring
      rwa [hval] at hprod
  · intro t ht0 ht1
    unfold atomFlowSigmaData
    constructor
    · ring
    · nlinarith
  · intro e Zpp Zll he hZll hlt
    have hZpp : 0 < Zpp := lt_trans hZll hlt
    have hratio : scaledFapeBlock e Zll / scaledFapeBlock e Zpp = Zpp / Zll := by
      unfold scaledFapeBlock
      field_simp [ne_of_gt he, ne_of_gt hZll, ne_of_gt hZpp]
    rw [hratio]
    exact ⟨rfl, (one_lt_div hZll).mpr hlt⟩
  · intro Lpp Lpl Lll Laux _ hLpl hLll _
    unfold atomFlowTotalLoss
    linarith
  · unfold evalMacroAvg unseenAvg
    norm_num

end

end BioProblems.AtomicFlowLigandBinderDesign
