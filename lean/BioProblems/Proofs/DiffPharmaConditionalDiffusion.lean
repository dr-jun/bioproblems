import BioProblems.Statements.DiffPharmaConditionalDiffusion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formal Proofs for DiffPharma: Interaction-Constrained 3D Molecular Generation

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and auditing
M. Sako, N. Yasuo & M. Sekijima (2026), *npj Drug Discovery* 3, PMC13267100, PMID:42380254,
DOI:10.1038/s44386-026-00040-x (Methods Eqs. 1–17, Table 1, Fig. 9):

1. `solution_egcl_se3_equivariance_and_e3_reflection_erratum`
2. `solution_map_egnn_tribranch_fusion_and_eq2_erratum`
3. `solution_forward_diffusion_markov_chain_and_eq4_eq5_errata`
4. `solution_gaussian_posterior_and_eq7_sigma_erratum`
5. `solution_elbo_kl_snr_decomposition_and_eq11_sign_erratum`
6. `solution_training_loss_bayes_optimality_and_pharmacophore_guidance`
7. `solution_se3_reverse_kernel_symmetry_and_centering_theorem`
-/

namespace BioProblems.DiffPharmaConditionalDiffusion

noncomputable section

open Matrix Finset

/-! ### Helper lemmas for 3D Euclidean geometry, `O(3)`, `SO(3)`, and cross products -/

private lemma normSq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma normSq3_eq_zero_iff (u : Vec3) : normSq3 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq3 dot3 at h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    funext k
    fin_cases k <;> assumption
  · rintro rfl
    unfold normSq3 dot3
    simp

private lemma normSq3_pos_iff (u : Vec3) : 0 < normSq3 u ↔ u ≠ 0 := by
  constructor
  · intro h hu
    rw [hu, (normSq3_eq_zero_iff 0).mpr rfl] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (normSq3_nonneg u) (fun heq => h ((normSq3_eq_zero_iff u).mp heq.symm))

private lemma normSq3_smul (c : ℝ) (u : Vec3) : normSq3 (c • u) = c ^ 2 * normSq3 u := by
  unfold normSq3 dot3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm3_smul (c : ℝ) (u : Vec3) : norm3 (c • u) = |c| * norm3 u := by
  unfold norm3
  rw [normSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma normSq3_neg (u : Vec3) : normSq3 (-u) = normSq3 u := by
  unfold normSq3 dot3
  simp only [Pi.neg_apply]
  ring

private lemma norm3_neg (u : Vec3) : norm3 (-u) = norm3 u := by
  unfold norm3
  rw [normSq3_neg]

private lemma dot3_mulVec_left (A : Mat3) (u v : Vec3) :
    dot3 (A.mulVec u) v = dot3 u (Aᵀ.mulVec v) := by
  unfold dot3
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

private lemma orthogonal_dot3 (A : Mat3) (hA : IsOrthogonal3 A) (u v : Vec3) :
    dot3 (A.mulVec u) (A.mulVec v) = dot3 u v := by
  rw [dot3_mulVec_left, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

private lemma orthogonal_normSq3 (A : Mat3) (hA : IsOrthogonal3 A) (u : Vec3) :
    normSq3 (A.mulVec u) = normSq3 u :=
  orthogonal_dot3 A hA u u

private lemma orthogonal_norm3 (A : Mat3) (hA : IsOrthogonal3 A) (u : Vec3) :
    norm3 (A.mulVec u) = norm3 u := by
  unfold norm3
  rw [orthogonal_normSq3 A hA]

private lemma rigidAct_sub (A : Mat3) (b x y : Vec3) :
    rigidAct A b x - rigidAct A b y = A.mulVec (x - y) := by
  unfold rigidAct
  rw [Matrix.mulVec_sub]
  abel

private lemma orthogonal_dist3 (A : Mat3) (hA : IsOrthogonal3 A) (b x y : Vec3) :
    dist3 (rigidAct A b x) (rigidAct A b y) = dist3 x y := by
  unfold dist3
  rw [rigidAct_sub, orthogonal_norm3 A hA]

private lemma orthogonal_det_sq (A : Mat3) (hA : IsOrthogonal3 A) : A.det ^ 2 = 1 := by
  have h1 : (Aᵀ * A).det = (1 : Mat3).det := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  nlinarith

private lemma orthogonal_mul_transpose (A : Mat3) (hA : IsOrthogonal3 A) : A * Aᵀ = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have hsq := orthogonal_det_sq A hA
    rw [h0] at hsq
    norm_num at hsq
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hAT : Aᵀ = A⁻¹ := by
    calc Aᵀ = Aᵀ * 1 := (Matrix.mul_one Aᵀ).symm
      _ = Aᵀ * (A * A⁻¹) := by rw [hinv]
      _ = (Aᵀ * A) * A⁻¹ := (Matrix.mul_assoc Aᵀ A A⁻¹).symm
      _ = 1 * A⁻¹ := by rw [hA]
      _ = A⁻¹ := Matrix.one_mul A⁻¹
  rw [hAT, hinv]

private lemma orthogonal_abs_det (A : Mat3) (hA : IsOrthogonal3 A) : |A.det| = 1 := by
  have hcases : A.det = 1 ∨ A.det = -1 := sq_eq_one_iff.mp (orthogonal_det_sq A hA)
  rcases hcases with h | h <;> simp [h]

/-- Exact cofactor/determinant identity holding for every `3 x 3` matrix `A`:
    `A^T ((A u) x (A v)) = det(A) (u x v)`. -/
private lemma transpose_mulVec_cross3 (A : Mat3) (u v : Vec3) :
    Aᵀ.mulVec (cross3 (A.mulVec u) (A.mulVec v)) = A.det • cross3 u v := by
  funext k
  match k with
  | 0 =>
    simp only [cross3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.det_fin_three,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul]
    ring
  | 1 =>
    simp only [cross3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.det_fin_three,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul]
    ring
  | 2 =>
    simp only [cross3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.det_fin_three,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- For every orthogonal `3 x 3` matrix `A in O(3)`,
    `(A u) x (A v) = det(A) * A (u x v)`. -/
private lemma orthogonal_cross3 (A : Mat3) (hA : IsOrthogonal3 A) (u v : Vec3) :
    cross3 (A.mulVec u) (A.mulVec v) = A.det • A.mulVec (cross3 u v) := by
  have h := congrArg A.mulVec (transpose_mulVec_cross3 A u v)
  rw [Matrix.mulVec_mulVec, orthogonal_mul_transpose A hA, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
  exact h

private lemma orthogonal_cross3_norm (A : Mat3) (hA : IsOrthogonal3 A) (u v : Vec3) :
    norm3 (cross3 (A.mulVec u) (A.mulVec v)) = norm3 (cross3 u v) := by
  rw [orthogonal_cross3 A hA, norm3_smul, orthogonal_abs_det A hA, one_mul,
      orthogonal_norm3 A hA]

private lemma cross3_antisymm (u v : Vec3) : cross3 u v = -cross3 v u := by
  funext k
  fin_cases k <;> simp [cross3] <;> ring

private lemma mulVec_sum {ι : Type*} (s : Finset ι) (A : Mat3) (f : ι → Vec3) :
    A.mulVec (∑ i ∈ s, f i) = ∑ i ∈ s, A.mulVec (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Matrix.mulVec_zero]
  | cons a s ha ih => simp [Finset.sum_cons, Matrix.mulVec_add, ih]

private lemma centroid3_rigidAct {n : ℕ} (hn : n ≠ 0) (A : Mat3) (b : Vec3) (x : Fin n → Vec3) :
    centroid3 (fun k => rigidAct A b (x k)) = rigidAct A b (centroid3 x) := by
  unfold centroid3 rigidAct
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n b, smul_add, smul_smul, inv_mul_cancel₀ hnR, one_smul,
      ← mulVec_sum, Matrix.mulVec_smul]

private lemma mirrorZ_isReflection : IsReflection3 mirrorZ := by
  constructor
  · unfold IsOrthogonal3 mirrorZ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · unfold mirrorZ
    simp [Matrix.det_fin_three]

private lemma sum_erase_antisymm {n : ℕ} (f : Fin n → Fin n → Vec3)
    (hanti : ∀ i j, f i j = -f j i) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j = 0 := by
  have hdiag : ∀ i : Fin n, f i i = 0 := by
    intro i
    have h := hanti i i
    funext k
    have hk := congrFun h k
    simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linarith
  have hfull : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadd := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n))) (f := f i)
      (Finset.mem_univ i)
    rw [hdiag i, zero_add] at hadd
    exact hadd
  rw [hfull]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, f i j = -(∑ i : Fin n, ∑ j : Fin n, f i j) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, f i j
          = ∑ i : Fin n, ∑ j : Fin n, (-f j i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
      _ = -(∑ i : Fin n, ∑ j : Fin n, f j i) := by
              simp [Finset.sum_neg_distrib]
      _ = -(∑ j : Fin n, ∑ i : Fin n, f j i) := by
              rw [Finset.sum_comm]
  funext k
  have hk := congrFun hswap k
  simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
  linarith

private lemma egclRadialTerm_equivariant {n : ℕ} {H E M : Type*} (w : EGCLWeights H E M)
    (x : Fin n → Vec3) (h : Fin n → H) (a : Fin n → Fin n → E) (A : Mat3) (hA : IsOrthogonal3 A)
    (b : Vec3) (i : Fin n) :
    egclRadialTerm w (fun k => rigidAct A b (x k)) h a i =
      A.mulVec (egclRadialTerm w x h a i) := by
  unfold egclRadialTerm
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rigidAct_sub, orthogonal_normSq3 A hA, orthogonal_dist3 A hA, Matrix.mulVec_smul]

private lemma egclCrossTerm_o3_transform {n : ℕ} {H E M : Type*} (w : EGCLWeights H E M)
    (x : Fin n → Vec3) (h : Fin n → H) (a : Fin n → Fin n → E) (xBar : Vec3)
    (A : Mat3) (hA : IsOrthogonal3 A) (b : Vec3) (i : Fin n) :
    egclCrossTerm w (fun k => rigidAct A b (x k)) h a (rigidAct A b xBar) i =
      A.det • A.mulVec (egclCrossTerm w x h a xBar i) := by
  unfold egclCrossTerm
  rw [mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rigidAct_sub, rigidAct_sub, rigidAct_sub, orthogonal_normSq3 A hA,
      orthogonal_cross3_norm A hA, orthogonal_cross3 A hA, Matrix.mulVec_smul, smul_comm]

/-! ### Theorem 1: EGCL `SE(3)`-equivariance, `E(3)` reflection-breaking erratum, CoM conservation & interaction particles -/

theorem solution_egcl_se3_equivariance_and_e3_reflection_erratum :
    -- (1) Exact E(3)-invariance of Eqs. (14)-(16) (messages, attention, node features) and centroid equivariance
    (∀ {n : ℕ} {H E M : Type*} [AddCommMonoid M] [Module ℝ M]
      (w : EGCLWeights H E M) (x : Fin n → Vec3) (h : Fin n → H) (a : Fin n → Fin n → E)
      (A : Mat3) (_hA : IsOrthogonal3 A) (b : Vec3) (i j : Fin n),
      egclMsg w (fun k => rigidAct A b (x k)) h a i j = egclMsg w x h a i j ∧
      egclAtt w (fun k => rigidAct A b (x k)) h a i j = egclAtt w x h a i j ∧
      egclNodeUpdate w (fun k => rigidAct A b (x k)) h a i = egclNodeUpdate w x h a i ∧
      (n ≠ 0 → centroid3 (fun k => rigidAct A b (x k)) = rigidAct A b (centroid3 x))) ∧
    -- (2) Exact SE(3)-equivariance of Eq. (17) for all proper rotations A in SO(3) and translations b
    (∀ {n : ℕ} {H E M : Type*} (w : EGCLWeights H E M) (isLigand : Fin n → Bool)
      (x : Fin n → Vec3) (h : Fin n → H) (a : Fin n → Fin n → E) (xBar : Vec3)
      (A : Mat3) (_hA : IsRotation3 A) (b : Vec3) (i : Fin n),
      egclCoordUpdate w isLigand (fun k => rigidAct A b (x k)) h a (rigidAct A b xBar) i =
        rigidAct A b (egclCoordUpdate w isLigand x h a xBar i)) ∧
    -- (3) Exact reflection-equivariance defect formula for all improper A in O(3) \ SO(3) (Erratum 6)
    (∀ {n : ℕ} {H E M : Type*} (w : EGCLWeights H E M) (isLigand : Fin n → Bool)
      (x : Fin n → Vec3) (h : Fin n → H) (a : Fin n → Fin n → E) (xBar : Vec3)
      (A : Mat3) (_hA : IsReflection3 A) (b : Vec3) (i : Fin n) (_hLig : isLigand i = true),
      egclCoordUpdate w isLigand (fun k => rigidAct A b (x k)) h a (rigidAct A b xBar) i -
        rigidAct A b (egclCoordUpdate w isLigand x h a xBar i) =
      (-2 : ℝ) • A.mulVec (egclCrossTerm w x h a xBar i)) ∧
    -- (4) Concrete 3-atom reflection counterexample under mirrorZ (det = -1) refuting E(3)-equivariance
    (IsReflection3 mirrorZ ∧
      egclCoordUpdate witnessEGCLWeights (fun _ => true)
        (fun k => rigidAct mirrorZ 0 (witnessAtoms3 k)) (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ))
        (centroid3 (fun k => rigidAct mirrorZ 0 (witnessAtoms3 k))) 0 ≠
      rigidAct mirrorZ 0 (egclCoordUpdate witnessEGCLWeights (fun _ => true)
        witnessAtoms3 (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) (centroid3 witnessAtoms3) 0)) ∧
    -- (5) Exact E(3)-equivariance recovery when phiXCross = 0, plus ligand CoM conservation for
    --     symmetric all-ligand updates
    (∀ {n : ℕ} {H E M : Type*} (w : EGCLWeights H E M)
      (x : Fin n → Vec3) (h : Fin n → H) (a : Fin n → Fin n → E) (xBar : Vec3),
      ((∀ h1 h2 d2 e, w.phiXCross h1 h2 d2 e = 0) →
        ∀ (isLigand : Fin n → Bool) (A : Mat3), IsOrthogonal3 A → ∀ (b : Vec3) (i : Fin n),
          egclCoordUpdate w isLigand (fun k => rigidAct A b (x k)) h a (rigidAct A b xBar) i =
            rigidAct A b (egclCoordUpdate w isLigand x h a xBar i)) ∧
      ((∀ i j, w.phiRd (h i) (h j) (normSq3 (x i - x j)) (a i j) =
               w.phiRd (h j) (h i) (normSq3 (x j - x i)) (a j i)) →
       (∀ i j, w.phiXCross (h i) (h j) (normSq3 (x i - x j)) (a i j) =
               w.phiXCross (h j) (h i) (normSq3 (x j - x i)) (a j i)) →
       ∑ i : Fin n, egclCoordUpdate w (fun _ => true) x h a xBar i = ∑ i : Fin n, x i)) ∧
    -- (6) Interaction-particle affine E(3)-equivariance, distance scaling, and exact ray reconstruction
    (∀ (A : Mat3) (_hA : IsOrthogonal3 A) (b xP xL : Vec3) (lam1 lam2 : ℝ),
      interpParticle lam1 (rigidAct A b xP) (rigidAct A b xL) =
        rigidAct A b (interpParticle lam1 xP xL) ∧
      dist3 (interpParticle lam1 xP xL) (interpParticle lam2 xP xL) =
        |lam1 - lam2| * dist3 xP xL ∧
      (4 : ℝ) • hbondAnchor xP xL - (3 : ℝ) • xP = xL ∧
      (2 : ℝ) • hbondFuncNear xP xL - hbondFuncMid xP xL = xL ∧
      (3 : ℝ) • hydrophAnchor xP xL - (2 : ℝ) • xP = xL ∧
      (2 : ℝ) • hydrophFunc xP xL - hydrophAnchor xP xL = xL) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n H E M _ _ w x h a A hA b i j
    have hm : ∀ i' j', egclMsg w (fun k => rigidAct A b (x k)) h a i' j' = egclMsg w x h a i' j' := by
      intro i' j'
      unfold egclMsg
      rw [rigidAct_sub, orthogonal_normSq3 A hA]
    have ha : ∀ i' j', egclAtt w (fun k => rigidAct A b (x k)) h a i' j' = egclAtt w x h a i' j' := by
      intro i' j'
      unfold egclAtt
      rw [hm]
    refine ⟨hm i j, ha i j, ?_, fun hn => centroid3_rigidAct hn A b x⟩
    unfold egclNodeUpdate
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha, hm]
  · intro n H E M w isLigand x h a xBar A hA b i
    unfold egclCoordUpdate
    by_cases hL : isLigand i = true
    · simp only [hL, ↓reduceIte]
      rw [egclRadialTerm_equivariant w x h a A hA.1 b i,
          egclCrossTerm_o3_transform w x h a xBar A hA.1 b i, hA.2, one_smul]
      unfold rigidAct
      rw [Matrix.mulVec_add, Matrix.mulVec_add]
      abel
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]
  · intro n H E M w isLigand x h a xBar A hA b i hLig
    unfold egclCoordUpdate
    simp only [hLig, ↓reduceIte]
    rw [egclRadialTerm_equivariant w x h a A hA.1 b i,
        egclCrossTerm_o3_transform w x h a xBar A hA.1 b i, hA.2]
    unfold rigidAct
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine ⟨mirrorZ_isReflection, ?_⟩
    have hcent : centroid3 witnessAtoms3 = 0 := by
      unfold centroid3 witnessAtoms3
      funext k
      fin_cases k <;> simp [Fin.sum_univ_three]
    have hfix : ∀ k : Fin 3, rigidAct mirrorZ 0 (witnessAtoms3 k) = witnessAtoms3 k := by
      intro k
      fin_cases k <;>
        (funext j; fin_cases j <;> simp [rigidAct, mirrorZ, witnessAtoms3])
    have hfun : (fun k => rigidAct mirrorZ 0 (witnessAtoms3 k)) = witnessAtoms3 := funext hfix
    rw [hfun, hcent]
    intro heq
    have hz := congrFun heq 2
    have hval : egclCoordUpdate witnessEGCLWeights (fun _ => true)
        witnessAtoms3 (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) 0 0 2 = -(3 / 2 : ℝ) := by
      unfold egclCoordUpdate egclRadialTerm egclCrossTerm witnessEGCLWeights witnessAtoms3
      have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [herase]
      simp only [↓reduceIte, zero_div, zero_smul, add_zero,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), sub_zero]
      have hc01 : norm3 (cross3 ![1, 0, 0] ![0, 1, 0]) = 1 := by
        simp [norm3, normSq3, dot3, cross3]
      have hc02 : norm3 (cross3 ![1, 0, 0] ![-1, -1, 0]) = 1 := by
        simp [norm3, normSq3, dot3, cross3]
      have hd01 : normSq3 (![1, 0, 0] - ![0, 1, 0]) = 2 := by
        simp [normSq3, dot3]; norm_num
      have hd02 : normSq3 (![1, 0, 0] - ![-1, -1, 0]) = 5 := by
        simp [normSq3, dot3]; norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hd01, hd02, hc01, hc02]
      simp [cross3]
      norm_num
    have hrhs : rigidAct mirrorZ 0 (egclCoordUpdate witnessEGCLWeights (fun _ => true)
        witnessAtoms3 (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) 0 0) 2 =
        -(egclCoordUpdate witnessEGCLWeights (fun _ => true)
        witnessAtoms3 (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) 0 0 2) := by
      unfold rigidAct mirrorZ
      simp [dotProduct, Fin.sum_univ_three]
    rw [hrhs, hval] at hz
    norm_num at hz
  · intro n H E M w x h a xBar
    constructor
    · intro hzero isLigand A hA b i
      unfold egclCoordUpdate
      by_cases hL : isLigand i = true
      · simp only [hL, ↓reduceIte]
        have hc1 : egclCrossTerm w (fun k => rigidAct A b (x k)) h a (rigidAct A b xBar) i = 0 := by
          unfold egclCrossTerm
          simp [hzero]
        have hc2 : egclCrossTerm w x h a xBar i = 0 := by
          unfold egclCrossTerm
          simp [hzero]
        rw [hc1, hc2, add_zero, add_zero, egclRadialTerm_equivariant w x h a A hA b i]
        unfold rigidAct
        rw [Matrix.mulVec_add]
        abel
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
    · intro hsymR hsymC
      unfold egclCoordUpdate
      simp only [↓reduceIte, Finset.sum_add_distrib]
      have hR0 : ∑ i : Fin n, egclRadialTerm w x h a i = 0 := by
        unfold egclRadialTerm
        refine sum_erase_antisymm _ fun i j => ?_
        have hdist : dist3 (x i) (x j) = dist3 (x j) (x i) := by
          unfold dist3
          rw [← neg_sub (x j) (x i), norm3_neg]
        rw [hsymR i j, hdist, ← neg_sub (x j) (x i), smul_neg]
      have hC0 : ∑ i : Fin n, egclCrossTerm w x h a xBar i = 0 := by
        unfold egclCrossTerm
        refine sum_erase_antisymm _ fun i j => ?_
        have hcn : norm3 (cross3 (x i - xBar) (x j - xBar)) =
            norm3 (cross3 (x j - xBar) (x i - xBar)) := by
          rw [cross3_antisymm (x i - xBar) (x j - xBar), norm3_neg]
        rw [hsymC i j, hcn, cross3_antisymm (x i - xBar) (x j - xBar), smul_neg]
      rw [hR0, hC0, add_zero, add_zero]
  · intro A _ b xP xL lam1 lam2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold interpParticle rigidAct
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · unfold dist3 interpParticle
      have hsub : ((1 - lam1) • xP + lam1 • xL) - ((1 - lam2) • xP + lam2 • xL) =
          (lam1 - lam2) • (xL - xP) := by
        funext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub, norm3_smul, ← neg_sub xP xL, norm3_neg]
    · unfold hbondAnchor interpParticle
      funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · unfold hbondFuncNear hbondFuncMid interpParticle
      funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · unfold hydrophAnchor interpParticle
      funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · unfold hydrophFunc hydrophAnchor interpParticle
      funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Theorem 2: MAP-EGNN tri-branch biased/uniform fusion & Eq. (2) index-collision erratum -/

private lemma convex_rigidAct {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∑ k ∈ s, w k = 1)
    (A : Mat3) (b : Vec3) (x : ι → Vec3) :
    ∑ k ∈ s, w k • rigidAct A b (x k) = rigidAct A b (∑ k ∈ s, w k • x k) := by
  unfold rigidAct
  have h1 : ∑ k ∈ s, w k • (A.mulVec (x k) + b) =
      (∑ k ∈ s, w k • A.mulVec (x k)) + (∑ k ∈ s, w k • b) := by
    simp only [smul_add, Finset.sum_add_distrib]
  rw [h1, ← Finset.sum_smul, hw, one_smul, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul]

private lemma biasedMixMat_pow_eq (L : ℕ) : biasedMixMat ^ L = biasedMixMatPow L := by
  induction L with
  | zero =>
    unfold biasedMixMatPow
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ L ih =>
    rw [pow_succ, ih]
    unfold biasedMixMatPow biasedMixMat
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem solution_map_egnn_tribranch_fusion_and_eq2_erratum :
    -- (1) General affine convex-combination equivariance (covers Eq. 1 biased & Eq. 2 uniform)
    (∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ), ∑ k ∈ s, w k = 1 →
      ∀ (A : Mat3) (b : Vec3) (x : ι → Vec3),
        ∑ k ∈ s, w k • rigidAct A b (x k) = rigidAct A b (∑ k ∈ s, w k • x k)) ∧
    -- (2) Exact equivariance of Biased Fusion Eq. (1) and S3-symmetry + equivariance of Uniform Fusion Eq. (2)
    (∀ (A : Mat3) (b xP xH xHP : Vec3),
      (biasedFusionCoord (rigidAct A b xP) (rigidAct A b xH) (rigidAct A b xHP) =
        let res := biasedFusionCoord xP xH xHP
        (rigidAct A b res.1, rigidAct A b res.2.1, rigidAct A b res.2.2)) ∧
      uniformFusionCoord (rigidAct A b xP) (rigidAct A b xH) (rigidAct A b xHP) =
        rigidAct A b (uniformFusionCoord xP xH xHP) ∧
      uniformFusionCoord xP xH xHP = uniformFusionCoord xH xP xHP ∧
      uniformFusionCoord xP xH xHP = uniformFusionCoord xH xHP xP) ∧
    -- (3) Exact closed-form L-layer biased mixing matrix B^L, row-stochasticity, uniform projection,
    --     idempotence U^2 = U, consensus absorption B U = U, and pocket-prior dominance
    (∀ L : ℕ,
      biasedMixMat ^ L = biasedMixMatPow L ∧
      (∀ i : Fin 3, ∑ j : Fin 3, biasedMixMatPow L i j = 1) ∧
      (∀ i : Fin 3,
        (uniformMixMat * biasedMixMat ^ L) i 0 = 1 - (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ L ∧
        (uniformMixMat * biasedMixMat ^ L) i 1 = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ L ∧
        (uniformMixMat * biasedMixMat ^ L) i 2 = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ L) ∧
      (1 ≤ L → (uniformMixMat * biasedMixMat ^ L) 0 1 < (uniformMixMat * biasedMixMat ^ L) 0 0)) ∧
    (uniformMixMat * uniformMixMat = uniformMixMat ∧
      biasedMixMat * uniformMixMat = uniformMixMat) ∧
    -- (4) Published Eq. (2) branch/layer index-collision refutation (Erratum 1)
    (∃ (F : Fin 3 → ℕ → Vec3) (m : ℕ), eq2PublishedCollided F ≠ eq2Repaired F m) := by
  refine ⟨fun s w hw A b x => convex_rigidAct s w hw A b x, ?_, ?_, ?_, ?_⟩
  · intro A b xP xH xHP
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold biasedFusionCoord rigidAct
      simp only [Prod.mk.injEq]
      refine ⟨trivial, ?_, ?_⟩
      · funext k; simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
      · funext k; simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
    · unfold uniformFusionCoord rigidAct
      funext k
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      ring
    · unfold uniformFusionCoord
      funext k; simp; ring
    · unfold uniformFusionCoord
      funext k; simp; ring
  · intro L
    have hpow := biasedMixMat_pow_eq L
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, biasedMixMatPow L i j = 1 := by
      intro i
      fin_cases i <;> simp [biasedMixMatPow, Fin.sum_univ_three]
    have hUB : ∀ i : Fin 3,
        (uniformMixMat * biasedMixMat ^ L) i 0 = 1 - (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ L ∧
        (uniformMixMat * biasedMixMat ^ L) i 1 = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ L ∧
        (uniformMixMat * biasedMixMat ^ L) i 2 = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ L := by
      rw [hpow]
      intro i
      fin_cases i <;>
        refine ⟨by simp [uniformMixMat, biasedMixMatPow, Matrix.mul_apply, Fin.sum_univ_three]; ring,
                by simp [uniformMixMat, biasedMixMatPow, Matrix.mul_apply, Fin.sum_univ_three],
                by simp [uniformMixMat, biasedMixMatPow, Matrix.mul_apply, Fin.sum_univ_three]⟩
    refine ⟨hpow, hrow, hUB, ?_⟩
    intro hL
    rw [(hUB 0).1, (hUB 0).2.1]
    have hlt : (1 / 2 : ℝ) ^ L ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
        _ = 1 / 2 := pow_one _
    linarith
  · constructor
    · unfold uniformMixMat
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · unfold biasedMixMat uniformMixMat
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨fun _ m => (m : ℝ) • ![1, 0, 0], 5, ?_⟩
    intro heq
    have h0 := congrFun heq 0
    unfold eq2PublishedCollided eq2Repaired at h0
    simp [Fin.sum_univ_three] at h0
    norm_num at h0

/-! ### Helper lemmas for Forward Diffusion Markov Chain & Schedule (Eqs. 3–5) -/

private lemma alphaProd_zero (sch : NoiseSchedule) : alphaProd sch 0 = 1 := by
  unfold alphaProd
  simp

private lemma alphaProd_succ (sch : NoiseSchedule) (t : ℕ) :
    alphaProd sch (t + 1) = (1 - sch.beta (t + 1)) * alphaProd sch t := by
  unfold alphaProd
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc, not_and, not_le]
    omega
  rw [hIcc, Finset.prod_insert hnotmem]

private lemma alphaProd_pos (sch : NoiseSchedule) (t : ℕ) : 0 < alphaProd sch t := by
  induction t with
  | zero => rw [alphaProd_zero]; norm_num
  | succ t ih =>
    rw [alphaProd_succ]
    exact mul_pos (sub_pos.mpr (sch.hbeta_lt_one (t + 1))) ih

private lemma alphaProd_strictAnti (sch : NoiseSchedule) : StrictAnti (alphaProd sch) := by
  refine strictAnti_nat_of_succ_lt fun t => ?_
  rw [alphaProd_succ]
  have hpos := alphaProd_pos sch t
  have hb := sch.hbeta_pos (t + 1)
  nlinarith

private lemma alphaProd_lt_one (sch : NoiseSchedule) {t : ℕ} (ht : 1 ≤ t) :
    alphaProd sch t < 1 := by
  rw [← alphaProd_zero sch]
  exact alphaProd_strictAnti sch ht

private lemma sigmaSqCum_pos (sch : NoiseSchedule) {t : ℕ} (ht : 1 ≤ t) :
    0 < sigmaSqCum sch t := by
  unfold sigmaSqCum
  linarith [alphaProd_lt_one sch ht]

private lemma alphaCum_pos (sch : NoiseSchedule) (t : ℕ) : 0 < alphaCum sch t :=
  Real.sqrt_pos.mpr (alphaProd_pos sch t)

private lemma alphaCum_sq (sch : NoiseSchedule) (t : ℕ) :
    (alphaCum sch t) ^ 2 = alphaProd sch t :=
  Real.sq_sqrt (alphaProd_pos sch t).le

/-! ### Theorem 3: Forward VP diffusion Markov chain & Eqs. (4)–(5) errata -/

theorem solution_forward_diffusion_markov_chain_and_eq4_eq5_errata :
    -- (1) Exact per-step and multi-step recursive-to-closed-form VP equivalence (Eq. 3 -> Repaired Eq. 5)
    (∀ (sch : NoiseSchedule) (x : Vec3) (t : ℕ),
      (alphaBarStep sch t) ^ 2 + sch.beta t = 1 ∧
      fwdMeanRec sch x t = alphaCum sch t • x ∧
      fwdVarRec sch t = sigmaSqCum sch t ∧
      (alphaCum sch t) ^ 2 + sigmaSqCum sch t = 1) ∧
    -- (2) Strict monotonicity of alpha_t, sigma_t^2, SNR(t), and exact multi-step semigroup law
    (∀ (sch : NoiseSchedule) (s t : ℕ), s < t →
      alphaCum sch t < alphaCum sch s ∧
      sigmaSqCum sch s < sigmaSqCum sch t ∧
      (1 ≤ s → snrVal (alphaProd sch t) (sigmaSqCum sch t) <
        snrVal (alphaProd sch s) (sigmaSqCum sch s)) ∧
      alphaRel (alphaCum sch s) (alphaCum sch t) * alphaCum sch s = alphaCum sch t ∧
      sigmaSqRel (alphaCum sch s) (alphaCum sch t) (sigmaSqCum sch s) (sigmaSqCum sch t) =
        1 - alphaProd sch t / alphaProd sch s ∧
      0 < sigmaSqRel (alphaCum sch s) (alphaCum sch t) (sigmaSqCum sch s) (sigmaSqCum sch t) ∧
      (alphaRel (alphaCum sch s) (alphaCum sch t)) ^ 2 * sigmaSqCum sch s +
        sigmaSqRel (alphaCum sch s) (alphaCum sch t) (sigmaSqCum sch s) (sigmaSqCum sch t) =
        sigmaSqCum sch t) ∧
    -- (3) Published Erratum 2 (Eq. 4 Markov-chain index/limit defect: evaluates to q0 * qStep(tFixed)^N)
    ((∀ (q0 : ℝ) (qStep : ℕ → ℝ) (N tFixed : ℕ),
        eq4PublishedProd q0 qStep N tFixed = q0 * (qStep tFixed) ^ N) ∧
      ∃ (q0 : ℝ) (qStep : ℕ → ℝ) (T N tFixed : ℕ),
        eq4RepairedProd q0 qStep T ≠ eq4PublishedProd q0 qStep N tFixed) ∧
    -- (4) Published Erratum 3 (Eq. 5 double error: constant upper limit T collapses Eq. 12 to 0,
    --     and even fixing T -> t still omits sqrt, strictly underestimating alpha_t and violating Eq. 3 at t=1)
    (∀ (sch : NoiseSchedule) (T s t : ℕ), 1 ≤ T →
      alphaPubConst sch T s = alphaPubConst sch T t ∧
      snrVal ((alphaPubConst sch T s) ^ 2) (1 - (alphaPubConst sch T s) ^ 2) /
        snrVal ((alphaPubConst sch T t) ^ 2) (1 - (alphaPubConst sch T t) ^ 2) - 1 = 0 ∧
      (1 ≤ t →
        alphaPubNoSqrt sch t = (alphaCum sch t) ^ 2 ∧
        alphaPubNoSqrt sch t < alphaCum sch t) ∧
      alphaPubNoSqrt sch 1 = 1 - sch.beta 1 ∧
      alphaPubNoSqrt sch 1 < alphaBarStep sch 1 ∧
      sigmaSqPubNoSqrt sch 1 = sch.beta 1 * (2 - sch.beta 1) ∧
      sch.beta 1 < sigmaSqPubNoSqrt sch 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sch x t
    have hstep : (alphaBarStep sch t) ^ 2 + sch.beta t = 1 := by
      unfold alphaBarStep
      rw [Real.sq_sqrt (by linarith [sch.hbeta_lt_one t])]
      ring
    have hmean : ∀ k, fwdMeanRec sch x k = alphaCum sch k • x := by
      intro k
      induction k with
      | zero =>
        simp [fwdMeanRec, alphaCum, alphaProd_zero]
      | succ k ih =>
        simp only [fwdMeanRec, ih, smul_smul]
        congr 1
        unfold alphaBarStep alphaCum
        rw [alphaProd_succ, Real.sqrt_mul (by linarith [sch.hbeta_lt_one (k + 1)])]
    have hvar : ∀ k, fwdVarRec sch k = sigmaSqCum sch k := by
      intro k
      induction k with
      | zero =>
        simp [fwdVarRec, sigmaSqCum, alphaProd_zero]
      | succ k ih =>
        simp only [fwdVarRec, ih]
        unfold alphaBarStep sigmaSqCum
        rw [Real.sq_sqrt (by linarith [sch.hbeta_lt_one (k + 1)]), alphaProd_succ]
        ring
    refine ⟨hstep, hmean t, hvar t, ?_⟩
    rw [alphaCum_sq]
    unfold sigmaSqCum
    ring
  · intro sch s t hst
    have hprod_lt : alphaProd sch t < alphaProd sch s := alphaProd_strictAnti sch hst
    have hps : 0 < alphaProd sch s := alphaProd_pos sch s
    have hpt : 0 < alphaProd sch t := alphaProd_pos sch t
    have hacs : 0 < alphaCum sch s := alphaCum_pos sch s
    have hrel_sq : (alphaRel (alphaCum sch s) (alphaCum sch t)) ^ 2 =
        alphaProd sch t / alphaProd sch s := by
      unfold alphaRel
      rw [div_pow, alphaCum_sq, alphaCum_sq]
    have hsig_rel : sigmaSqRel (alphaCum sch s) (alphaCum sch t) (sigmaSqCum sch s) (sigmaSqCum sch t) =
        1 - alphaProd sch t / alphaProd sch s := by
      unfold sigmaSqRel sigmaSqCum
      rw [hrel_sq]
      field_simp [hps.ne']
      ring
    refine ⟨?_, ?_, ?_, ?_, hsig_rel, ?_, ?_⟩
    · unfold alphaCum
      exact Real.sqrt_lt_sqrt hpt.le hprod_lt
    · unfold sigmaSqCum
      linarith
    · intro hs1
      have hss : 0 < sigmaSqCum sch s := sigmaSqCum_pos sch hs1
      have hst_pos : 0 < sigmaSqCum sch t := sigmaSqCum_pos sch (by omega)
      unfold snrVal
      rw [div_lt_div_iff₀ hst_pos hss]
      unfold sigmaSqCum
      nlinarith
    · unfold alphaRel
      exact div_mul_cancel₀ _ hacs.ne'
    · rw [hsig_rel, sub_pos, div_lt_one hps]
      exact hprod_lt
    · unfold sigmaSqRel
      ring
  · constructor
    · intro q0 qStep N tFixed
      unfold eq4PublishedProd
      rw [Finset.prod_const, Nat.card_Icc]
      have hcard : N + 1 - 1 = N := by omega
      rw [hcard]
    · refine ⟨1, fun k => if k = 1 then (1 / 2 : ℝ) else (1 / 3 : ℝ), 2, 2, 1, ?_⟩
      unfold eq4RepairedProd eq4PublishedProd
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      norm_num
  · intro sch T s t hT
    have hprodT_pos : 0 < alphaProd sch T := alphaProd_pos sch T
    have hprodT_lt : alphaProd sch T < 1 := alphaProd_lt_one sch hT
    have hden_pos : 0 < 1 - (alphaProd sch T) ^ 2 := by nlinarith
    have hsnr_pos : 0 < snrVal ((alphaProd sch T) ^ 2) (1 - (alphaProd sch T) ^ 2) :=
      div_pos (sq_pos_of_pos hprodT_pos) hden_pos
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold alphaPubConst
      rw [div_self hsnr_pos.ne']
      ring
    · intro ht1
      have hpt_pos : 0 < alphaProd sch t := alphaProd_pos sch t
      have hpt_lt : alphaProd sch t < 1 := alphaProd_lt_one sch ht1
      have hsq : alphaPubNoSqrt sch t = (alphaCum sch t) ^ 2 := by
        unfold alphaPubNoSqrt
        exact (alphaCum_sq sch t).symm
      refine ⟨hsq, ?_⟩
      rw [hsq]
      have h1 : alphaCum sch t < 1 := by
        unfold alphaCum
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt hpt_pos.le hpt_lt
      nlinarith [alphaCum_pos sch t]
    · unfold alphaPubNoSqrt alphaProd
      simp [Finset.Icc_self]
    · have h1 : alphaPubNoSqrt sch 1 = 1 - sch.beta 1 := by
        unfold alphaPubNoSqrt alphaProd; simp [Finset.Icc_self]
      rw [h1]
      unfold alphaBarStep
      have hb0 := sch.hbeta_pos 1
      have hb1 := sch.hbeta_lt_one 1
      have hlt : (1 - sch.beta 1) ^ 2 < 1 - sch.beta 1 := by nlinarith
      calc 1 - sch.beta 1 = Real.sqrt ((1 - sch.beta 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (1 - sch.beta 1) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    · have h1 : alphaPubNoSqrt sch 1 = 1 - sch.beta 1 := by
        unfold alphaPubNoSqrt alphaProd; simp [Finset.Icc_self]
      unfold sigmaSqPubNoSqrt
      rw [h1]
      ring
    · have h1 : alphaPubNoSqrt sch 1 = 1 - sch.beta 1 := by
        unfold alphaPubNoSqrt alphaProd; simp [Finset.Icc_self]
      unfold sigmaSqPubNoSqrt
      rw [h1]
      have hb0 := sch.hbeta_pos 1
      have hb1 := sch.hbeta_lt_one 1
      nlinarith

/-! ### Theorem 4: Exact Gaussian Bayes posterior & Eq. (7) missing-square erratum -/

theorem solution_gaussian_posterior_and_eq7_sigma_erratum :
    -- (1) Exact 3D Bayesian completing-the-square factorization, Law of Total Expectation,
    --     Law of Total Variance, precision additivity, and strict posterior variance contraction
    (∀ (alphaS alphaT sigmaSqS sigmaSqT : ℝ) (x zs zt : Vec3),
      0 < alphaS → 0 < alphaT → 0 < sigmaSqS → 0 < sigmaSqT →
      0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT →
      let v := sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT
      let pVar := postVar alphaS alphaT sigmaSqS sigmaSqT
      let pMean := postMean alphaS alphaT sigmaSqS sigmaSqT x zt
      v * sigmaSqS = pVar * sigmaSqT ∧
      normSq3 (zt - alphaRel alphaS alphaT • zs) / (2 * v) +
        normSq3 (zs - alphaS • x) / (2 * sigmaSqS) =
        normSq3 (zs - pMean) / (2 * pVar) + normSq3 (zt - alphaT • x) / (2 * sigmaSqT) ∧
      postMean alphaS alphaT sigmaSqS sigmaSqT x (alphaT • x) = alphaS • x ∧
      (alphaRel alphaS alphaT * sigmaSqS / sigmaSqT) ^ 2 * sigmaSqT + pVar = sigmaSqS ∧
      1 / pVar = 1 / sigmaSqS + (alphaRel alphaS alphaT) ^ 2 / v ∧
      0 < pVar ∧ pVar < sigmaSqS ∧ (sigmaSqS < sigmaSqT → pVar < v)) ∧
    -- (2) Published Erratum 4: missing square on LHS of sigma_{t|s} = sigma_t^2 - alpha_{t|s}^2 sigma_s^2
    --     shrinks BOTH marginal mean and marginal variance by 1 - v(1-v)/sigma_t^2 < 1 for every VP pair s < t
    (∀ (alphaS alphaT sigmaSqS sigmaSqT : ℝ) (x : Vec3),
      0 < alphaT → alphaT < alphaS → alphaS ≤ 1 →
      alphaS ^ 2 + sigmaSqS = 1 → alphaT ^ 2 + sigmaSqT = 1 →
      0 < sigmaSqS →
      let v := sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT
      v = 1 - (alphaT / alphaS) ^ 2 ∧
      0 < v ∧ v < 1 ∧
      postMeanPub alphaS alphaT sigmaSqS sigmaSqT x (alphaT • x) =
        (1 - v * (1 - v) / sigmaSqT) • (alphaS • x) ∧
      (alphaRel alphaS alphaT * sigmaSqS / sigmaSqT) ^ 2 * sigmaSqT +
        postVarPub alphaS alphaT sigmaSqS sigmaSqT =
        (1 - v * (1 - v) / sigmaSqT) * sigmaSqS ∧
      1 - v * (1 - v) / sigmaSqT < 1 ∧
      (x ≠ 0 → postMeanPub alphaS alphaT sigmaSqS sigmaSqT x (alphaT • x) ≠ alphaS • x)) ∧
    -- (3) Explicit rational VP witness (alpha_s^2 = 3/4, alpha_t^2 = 1/2): v = 1/3, shrinkage factor = 5/9
    (let aS := Real.sqrt (3 / 4 : ℝ)
     let aT := Real.sqrt (1 / 2 : ℝ)
     sigmaSqRel aS aT (1 / 4) (1 / 2) = 1 / 3 ∧
     1 - (1 / 3 : ℝ) * (1 - 1 / 3) / (1 / 2) = 5 / 9 ∧
     postMeanPub aS aT (1 / 4) (1 / 2) ![1, 0, 0] (aT • ![1, 0, 0]) = (5 / 9 : ℝ) • (aS • ![1, 0, 0])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro alphaS alphaT sigmaSqS sigmaSqT x zs zt hAS hAT hSS hST hv
    dsimp only
    have hpVar_pos : 0 < postVar alphaS alphaT sigmaSqS sigmaSqT := by
      unfold postVar
      exact div_pos (mul_pos hv hSS) hST
    have hrel_pos : 0 < (alphaRel alphaS alphaT) ^ 2 :=
      sq_pos_of_pos (div_pos hAT hAS)
    have hv_lt_ST : sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT < sigmaSqT := by
      unfold sigmaSqRel
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, hpVar_pos, ?_, ?_⟩
    · unfold postVar
      field_simp [hST.ne']
    · unfold normSq3 dot3 postMean postVar sigmaSqRel alphaRel
      have hv' : sigmaSqT - (alphaT / alphaS) ^ 2 * sigmaSqS ≠ 0 := hv.ne'
      have hv2 : sigmaSqT * alphaS ^ 2 - alphaT ^ 2 * sigmaSqS ≠ 0 := by
        have hpos : 0 < sigmaSqT * alphaS ^ 2 - alphaT ^ 2 * sigmaSqS := by
          unfold sigmaSqRel alphaRel at hv
          have hmul := mul_pos hv (sq_pos_of_pos hAS)
          have hrew : (sigmaSqT - (alphaT / alphaS) ^ 2 * sigmaSqS) * alphaS ^ 2 =
              sigmaSqT * alphaS ^ 2 - alphaT ^ 2 * sigmaSqS := by
            field_simp [hAS.ne']
          linarith
        exact hpos.ne'
      have hAS' : alphaS ≠ 0 := hAS.ne'
      have hSS' : sigmaSqS ≠ 0 := hSS.ne'
      have hST' : sigmaSqT ≠ 0 := hST.ne'
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hv', hv2, hAS', hSS', hST']
      field_simp [hv2]
      ring
    · unfold postMean sigmaSqRel alphaRel
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hAS.ne', hST.ne']
      ring
    · unfold postVar sigmaSqRel alphaRel
      field_simp [hAS.ne', hST.ne']
      ring
    · unfold postVar sigmaSqRel alphaRel
      have hv' : sigmaSqT - (alphaT / alphaS) ^ 2 * sigmaSqS ≠ 0 := hv.ne'
      have hv2 : sigmaSqT * alphaS ^ 2 - alphaT ^ 2 * sigmaSqS ≠ 0 := by
        have hpos : 0 < sigmaSqT * alphaS ^ 2 - alphaT ^ 2 * sigmaSqS := by
          unfold sigmaSqRel alphaRel at hv
          have hmul := mul_pos hv (sq_pos_of_pos hAS)
          have hrew : (sigmaSqT - (alphaT / alphaS) ^ 2 * sigmaSqS) * alphaS ^ 2 =
              sigmaSqT * alphaS ^ 2 - alphaT ^ 2 * sigmaSqS := by
            field_simp [hAS.ne']
          linarith
        exact hpos.ne'
      field_simp [hv', hv2, hAS.ne', hSS.ne', hST.ne']
      ring
    · unfold postVar
      rw [div_lt_iff₀ hST]
      nlinarith
    · intro hSS_lt_ST
      unfold postVar
      rw [div_lt_iff₀ hST]
      nlinarith
  · intro alphaS alphaT sigmaSqS sigmaSqT x hAT hAT_lt hAS_le hvpS hvpT hSS
    dsimp only
    have hAS : 0 < alphaS := lt_trans hAT hAT_lt
    have hST : 0 < sigmaSqT := by nlinarith
    have hratio_pos : 0 < (alphaT / alphaS) ^ 2 := sq_pos_of_pos (div_pos hAT hAS)
    have hratio_lt : (alphaT / alphaS) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hAS)]
      nlinarith
    have hv_eq : sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT = 1 - (alphaT / alphaS) ^ 2 := by
      unfold sigmaSqRel alphaRel
      have hS : sigmaSqS = 1 - alphaS ^ 2 := by linarith
      have hT : sigmaSqT = 1 - alphaT ^ 2 := by linarith
      rw [hS, hT]
      field_simp [hAS.ne']
      ring
    have hv_pos : 0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT := by linarith
    have hv_lt1 : sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT < 1 := by linarith
    have hmean_pub : postMeanPub alphaS alphaT sigmaSqS sigmaSqT x (alphaT • x) =
        (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT *
          (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT) / sigmaSqT) • (alphaS • x) := by
      unfold postMeanPub sigmaSqRel alphaRel
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hAS.ne', hST.ne']
      ring
    have hvar_pub : (alphaRel alphaS alphaT * sigmaSqS / sigmaSqT) ^ 2 * sigmaSqT +
        postVarPub alphaS alphaT sigmaSqS sigmaSqT =
        (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT *
          (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT) / sigmaSqT) * sigmaSqS := by
      unfold postVarPub sigmaSqRel alphaRel
      field_simp [hAS.ne', hST.ne']
      ring
    have hshrink_lt1 : 1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT *
        (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT) / sigmaSqT < 1 := by
      have hpos : 0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT *
          (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT) / sigmaSqT :=
        div_pos (mul_pos hv_pos (sub_pos.mpr hv_lt1)) hST
      linarith
    refine ⟨hv_eq, hv_pos, hv_lt1, hmean_pub, hvar_pub, hshrink_lt1, ?_⟩
    intro hx heq
    rw [hmean_pub] at heq
    have hsub : (sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT *
        (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT) / sigmaSqT * alphaS) • x = 0 := by
      funext k
      have hk := congrFun heq k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      linarith
    have hcoeff_pos : 0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT *
        (1 - sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT) / sigmaSqT * alphaS :=
      mul_pos (div_pos (mul_pos hv_pos (sub_pos.mpr hv_lt1)) hST) hAS
    have hx0 : x = 0 := by
      funext k
      have hk := congrFun hsub k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hcoeff_pos.ne'
    exact hx hx0
  · dsimp only
    have hsq : (Real.sqrt (1 / 2 : ℝ) / Real.sqrt (3 / 4 : ℝ)) ^ 2 = 2 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hv : sigmaSqRel (Real.sqrt (3 / 4 : ℝ)) (Real.sqrt (1 / 2 : ℝ)) (1 / 4) (1 / 2) = 1 / 3 := by
      unfold sigmaSqRel alphaRel
      rw [hsq]
      norm_num
    refine ⟨hv, by norm_num, ?_⟩
    unfold postMeanPub
    rw [hv]
    unfold alphaRel
    have haS : (Real.sqrt (3 / 4 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmul : (Real.sqrt (1 / 2 : ℝ) / Real.sqrt (3 / 4 : ℝ)) * Real.sqrt (1 / 2 : ℝ) =
        (2 / 3 : ℝ) * Real.sqrt (3 / 4 : ℝ) := by
      have h1 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
        Real.mul_self_sqrt (by norm_num)
      have h2 : Real.sqrt (3 / 4 : ℝ) * Real.sqrt (3 / 4 : ℝ) = 3 / 4 :=
        Real.mul_self_sqrt (by norm_num)
      field_simp [haS]
      nlinarith
    funext k
    match k with
    | 0 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      calc (Real.sqrt (1 / 2 : ℝ) / Real.sqrt (3 / 4 : ℝ) * (1 / 4) / (1 / 2)) *
              (Real.sqrt (1 / 2 : ℝ) * 1) +
            Real.sqrt (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ 2 / (1 / 2) * 1
          = (1 / 2 : ℝ) * ((Real.sqrt (1 / 2 : ℝ) / Real.sqrt (3 / 4 : ℝ)) *
              Real.sqrt (1 / 2 : ℝ)) + (2 / 9 : ℝ) * Real.sqrt (3 / 4 : ℝ) := by ring
        _ = (1 / 2 : ℝ) * ((2 / 3 : ℝ) * Real.sqrt (3 / 4 : ℝ)) +
              (2 / 9 : ℝ) * Real.sqrt (3 / 4 : ℝ) := by rw [hmul]
        _ = (5 / 9 : ℝ) * (Real.sqrt (3 / 4 : ℝ) * 1) := by ring
    | 1 => simp
    | 2 => simp

/-! ### Helper lemmas for VLB Telescoping & Prior KL Nonnegativity (Eqs. 10–12) -/

private lemma vlb_log_telescope (T : ℕ) (q0 pT p0 : ℝ) (qMarg qStep qPost pRev : ℕ → ℝ)
    (_hq0 : 0 < q0) (hpT : 0 < pT) (hp0 : 0 < p0)
    (hqMarg0 : qMarg 0 = q0)
    (hqMarg_pos : ∀ k ≤ T, 0 < qMarg k)
    (hqStep_pos : ∀ k ∈ Finset.Icc 1 T, 0 < qStep k)
    (hqPost_pos : ∀ k ∈ Finset.Icc 1 T, 0 < qPost k)
    (hpRev_pos : ∀ k ∈ Finset.Icc 1 T, 0 < pRev k)
    (hBayes : ∀ k ∈ Finset.Icc 1 T, qStep k * qMarg (k - 1) = qPost k * qMarg k) :
    Real.log (q0 * ∏ t ∈ Finset.Icc 1 T, qStep t) -
      Real.log (pT * (∏ t ∈ Finset.Icc 1 T, pRev t) * p0) =
    Real.log (qMarg T / pT) + (∑ t ∈ Finset.Icc 1 T, Real.log (qPost t / pRev t)) -
      Real.log p0 := by
  have hprod_chain : q0 * ∏ t ∈ Finset.Icc 1 T, qStep t =
      qMarg T * ∏ t ∈ Finset.Icc 1 T, qPost t := by
    clear pT p0 pRev hpT hp0 hpRev_pos
    induction T with
    | zero =>
      simp [hqMarg0]
    | succ T ih =>
      have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : T + 1 ∉ Finset.Icc 1 T := by
        simp only [Finset.mem_Icc, not_and, not_le]; omega
      have hmem : T + 1 ∈ Finset.Icc 1 (T + 1) := by simp
      have hB := hBayes (T + 1) hmem
      simp only [Nat.add_sub_cancel] at hB
      have hsub := ih (fun k hk => hqMarg_pos k (by omega))
        (fun k hk => hqStep_pos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩))
        (fun k hk => hqPost_pos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩))
        (fun k hk => hBayes k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩))
      rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot]
      calc q0 * (qStep (T + 1) * ∏ t ∈ Finset.Icc 1 T, qStep t)
          = qStep (T + 1) * (q0 * ∏ t ∈ Finset.Icc 1 T, qStep t) := by ring
        _ = qStep (T + 1) * (qMarg T * ∏ t ∈ Finset.Icc 1 T, qPost t) := by rw [hsub]
        _ = (qStep (T + 1) * qMarg T) * ∏ t ∈ Finset.Icc 1 T, qPost t := by ring
        _ = (qPost (T + 1) * qMarg (T + 1)) * ∏ t ∈ Finset.Icc 1 T, qPost t := by rw [hB]
        _ = qMarg (T + 1) * (qPost (T + 1) * ∏ t ∈ Finset.Icc 1 T, qPost t) := by ring
  rw [hprod_chain]
  have hqMT : 0 < qMarg T := hqMarg_pos T le_rfl
  have hprodQ_pos : 0 < ∏ t ∈ Finset.Icc 1 T, qPost t := Finset.prod_pos hqPost_pos
  have hprodP_pos : 0 < ∏ t ∈ Finset.Icc 1 T, pRev t := Finset.prod_pos hpRev_pos
  rw [Real.log_mul hqMT.ne' hprodQ_pos.ne',
      Real.log_mul (mul_pos hpT hprodP_pos).ne' hp0.ne',
      Real.log_mul hpT.ne' hprodP_pos.ne',
      Real.log_div hqMT.ne' hpT.ne',
      Real.log_prod (fun t ht => (hqPost_pos t ht).ne'),
      Real.log_prod (fun t ht => (hpRev_pos t ht).ne')]
  have hsum_div : ∑ t ∈ Finset.Icc 1 T, Real.log (qPost t / pRev t) =
      (∑ t ∈ Finset.Icc 1 T, Real.log (qPost t)) - ∑ t ∈ Finset.Icc 1 T, Real.log (pRev t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact Real.log_div (hqPost_pos t ht).ne' (hpRev_pos t ht).ne'
  rw [hsum_div]
  ring

private lemma sub_one_sub_log_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h
  linarith

private lemma sub_one_sub_log_pos {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    0 < u - 1 - Real.log u := by
  have hlog : Real.log u ≠ 0 := by
    intro h0
    have hexp := congrArg Real.exp h0
    rw [Real.exp_log hu, Real.exp_zero] at hexp
    exact hne hexp
  have h := Real.add_one_lt_exp hlog
  rw [Real.exp_log hu] at h
  linarith

/-! ### Theorem 5: ELBO / KL-to-SNR decomposition, prediction equivalence & Eq. (11) sign erratum -/

theorem solution_elbo_kl_snr_decomposition_and_eq11_sign_erratum :
    -- (1) Exact x_hat / eps_hat / score / reverse-mean equivalence (Eqs. 8-9) and
    --     exact KL-to-SNR identity (Repaired Eq. 11 = Eq. 12)
    (∀ (alphaS alphaT sigmaSqS sigmaSqT : ℝ) (x eps epsHat : Vec3),
      0 < alphaS → 0 < alphaT → 0 < sigmaSqS → 0 < sigmaSqT →
      0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT →
      let sigmaT := Real.sqrt sigmaSqT
      let zt := alphaT • x + sigmaT • eps
      let xHat := xHatFromEps alphaT sigmaT zt epsHat
      let v := sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT
      x - xHat = (sigmaT / alphaT) • (epsHat - eps) ∧
      normSq3 (x - xHat) = normSq3 (eps - epsHat) / snrVal (alphaT ^ 2) sigmaSqT ∧
      postMean alphaS alphaT sigmaSqS sigmaSqT xHat zt =
        (1 / alphaRel alphaS alphaT) • (zt - (v / sigmaT) • epsHat) ∧
      postMean alphaS alphaT sigmaSqS sigmaSqT xHat zt =
        (1 / alphaRel alphaS alphaT) • (zt + v • scoreFromEps sigmaT epsHat) ∧
      ltRepaired alphaS alphaT sigmaSqS sigmaSqT x xHat zt =
        ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat ∧
      0 ≤ ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat) ∧
    -- (2) Exact VP SNR weight identity: SNR(t-1)/SNR(t) - 1 = beta_t / ((1 - beta_t) sigma_{t-1}^2) > 0
    (∀ (sch : NoiseSchedule) (t : ℕ), 1 ≤ t →
      snrVal (alphaProd sch t) (sigmaSqCum sch t) /
        snrVal (alphaProd sch (t + 1)) (sigmaSqCum sch (t + 1)) - 1 =
      sch.beta (t + 1) / ((1 - sch.beta (t + 1)) * sigmaSqCum sch t) ∧
      0 < sch.beta (t + 1) / ((1 - sch.beta (t + 1)) * sigmaSqCum sch t)) ∧
    -- (3) Exact Eq. (10) VLB log-ratio telescoping and L_T prior-matching KL nonnegativity
    (∀ (T : ℕ) (q0 pT p0 : ℝ) (qMarg qStep qPost pRev : ℕ → ℝ),
      0 < q0 → 0 < pT → 0 < p0 → qMarg 0 = q0 →
      (∀ k ≤ T, 0 < qMarg k) →
      (∀ k ∈ Finset.Icc 1 T, 0 < qStep k) →
      (∀ k ∈ Finset.Icc 1 T, 0 < qPost k) →
      (∀ k ∈ Finset.Icc 1 T, 0 < pRev k) →
      (∀ k ∈ Finset.Icc 1 T, qStep k * qMarg (k - 1) = qPost k * qMarg k) →
      Real.log (q0 * ∏ t ∈ Finset.Icc 1 T, qStep t) -
        Real.log (pT * (∏ t ∈ Finset.Icc 1 T, pRev t) * p0) =
      Real.log (qMarg T / pT) + (∑ t ∈ Finset.Icc 1 T, Real.log (qPost t / pRev t)) -
        Real.log p0) ∧
    (∀ (alphaT sigmaSqT : ℝ) (x : Vec3), 0 < sigmaSqT →
      0 ≤ priorKL3 alphaT sigmaSqT x ∧
      (priorKL3 alphaT sigmaSqT x = 0 ↔ alphaT • x = 0 ∧ sigmaSqT = 1)) ∧
    -- (4) Published Erratum 5 (Eq. 11 opposite-sign defect): Lt_pub = -Lt_Eq12 < 0 < Lt_Eq12
    --     for all epsHat != eps, and Lt_pub is unbounded below (breaks Eq. 10 VLB upper bound)
    (∀ (alphaS alphaT sigmaSqS sigmaSqT : ℝ) (x eps epsHat : Vec3),
      0 < alphaS → 0 < alphaT → 0 < sigmaSqS → 0 < sigmaSqT →
      0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT →
      let sigmaT := Real.sqrt sigmaSqT
      let zt := alphaT • x + sigmaT • eps
      let xHat := xHatFromEps alphaT sigmaT zt epsHat
      ltPublished alphaS alphaT sigmaSqS sigmaSqT x xHat zt =
        -ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat ∧
      (epsHat ≠ eps →
        ltPublished alphaS alphaT sigmaSqS sigmaSqT x xHat zt < 0 ∧
        0 < ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat ∧
        ltPublished alphaS alphaT sigmaSqS sigmaSqT x xHat zt ≠
          ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat) ∧
      (∀ B : ℝ, ∃ epsBad : Vec3,
        ltPublished alphaS alphaT sigmaSqS sigmaSqT x
          (xHatFromEps alphaT sigmaT zt epsBad) zt < B)) := by
  have hcore : ∀ (alphaS alphaT sigmaSqS sigmaSqT : ℝ) (x eps epsHat : Vec3),
      0 < alphaS → 0 < alphaT → 0 < sigmaSqS → 0 < sigmaSqT →
      0 < sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT →
      let sigmaT := Real.sqrt sigmaSqT
      let zt := alphaT • x + sigmaT • eps
      let xHat := xHatFromEps alphaT sigmaT zt epsHat
      let v := sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT
      x - xHat = (sigmaT / alphaT) • (epsHat - eps) ∧
      normSq3 (x - xHat) = normSq3 (eps - epsHat) / snrVal (alphaT ^ 2) sigmaSqT ∧
      postMean alphaS alphaT sigmaSqS sigmaSqT xHat zt =
        (1 / alphaRel alphaS alphaT) • (zt - (v / sigmaT) • epsHat) ∧
      postMean alphaS alphaT sigmaSqS sigmaSqT xHat zt =
        (1 / alphaRel alphaS alphaT) • (zt + v • scoreFromEps sigmaT epsHat) ∧
      ltRepaired alphaS alphaT sigmaSqS sigmaSqT x xHat zt =
        ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat ∧
      0 < snrVal (alphaS ^ 2) sigmaSqS / snrVal (alphaT ^ 2) sigmaSqT - 1 := by
    intro alphaS alphaT sigmaSqS sigmaSqT x eps epsHat hAS hAT hSS hST hv
    dsimp only
    have hsigT_pos : 0 < Real.sqrt sigmaSqT := Real.sqrt_pos.mpr hST
    have hsigT_sq : (Real.sqrt sigmaSqT) ^ 2 = sigmaSqT := Real.sq_sqrt hST.le
    have hxsub : x - xHatFromEps alphaT (Real.sqrt sigmaSqT)
        (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat =
        (Real.sqrt sigmaSqT / alphaT) • (epsHat - eps) := by
      unfold xHatFromEps
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hAT.ne']
      ring
    have hnsq : normSq3 (x - xHatFromEps alphaT (Real.sqrt sigmaSqT)
        (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat) =
        normSq3 (eps - epsHat) / snrVal (alphaT ^ 2) sigmaSqT := by
      rw [hxsub, normSq3_smul, div_pow, hsigT_sq]
      have hflip : normSq3 (epsHat - eps) = normSq3 (eps - epsHat) := by
        rw [← neg_sub eps epsHat, normSq3_neg]
      rw [hflip]
      unfold snrVal
      field_simp [hAT.ne', hST.ne']
    have hrev : postMean alphaS alphaT sigmaSqS sigmaSqT
        (xHatFromEps alphaT (Real.sqrt sigmaSqT) (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat)
        (alphaT • x + Real.sqrt sigmaSqT • eps) =
        (1 / alphaRel alphaS alphaT) •
          ((alphaT • x + Real.sqrt sigmaSqT • eps) -
            (sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT / Real.sqrt sigmaSqT) • epsHat) := by
      set sT := Real.sqrt sigmaSqT
      have hsT_sq : sigmaSqT = sT ^ 2 := hsigT_sq.symm
      unfold postMean xHatFromEps sigmaSqRel alphaRel
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsT_sq]
      field_simp [hAS.ne', hAT.ne', hsigT_pos.ne']
      ring
    have hrev_score : postMean alphaS alphaT sigmaSqS sigmaSqT
        (xHatFromEps alphaT (Real.sqrt sigmaSqT) (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat)
        (alphaT • x + Real.sqrt sigmaSqT • eps) =
        (1 / alphaRel alphaS alphaT) •
          ((alphaT • x + Real.sqrt sigmaSqT • eps) +
            sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT •
              scoreFromEps (Real.sqrt sigmaSqT) epsHat) := by
      rw [hrev]
      unfold scoreFromEps
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hsnr_diff : snrVal (alphaS ^ 2) sigmaSqS / snrVal (alphaT ^ 2) sigmaSqT - 1 =
        alphaS ^ 2 * sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT / (alphaT ^ 2 * sigmaSqS) := by
      unfold snrVal sigmaSqRel alphaRel
      field_simp [hAS.ne', hAT.ne', hSS.ne', hST.ne']
    have hsnr_pos : 0 < snrVal (alphaS ^ 2) sigmaSqS / snrVal (alphaT ^ 2) sigmaSqT - 1 := by
      rw [hsnr_diff]
      exact div_pos (mul_pos (sq_pos_of_pos hAS) hv) (mul_pos (sq_pos_of_pos hAT) hSS)
    have hlt_eq : ltRepaired alphaS alphaT sigmaSqS sigmaSqT x
        (xHatFromEps alphaT (Real.sqrt sigmaSqT) (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat)
        (alphaT • x + Real.sqrt sigmaSqT • eps) =
        ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat := by
      unfold ltRepaired isoGaussKL3 postMean ltEq12
      have hmdiff :
          ((alphaRel alphaS alphaT * sigmaSqS / sigmaSqT) • (alphaT • x + Real.sqrt sigmaSqT • eps) +
            (alphaS * sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT / sigmaSqT) • x) -
          ((alphaRel alphaS alphaT * sigmaSqS / sigmaSqT) • (alphaT • x + Real.sqrt sigmaSqT • eps) +
            (alphaS * sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT / sigmaSqT) •
              xHatFromEps alphaT (Real.sqrt sigmaSqT) (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat) =
          (alphaS * sigmaSqRel alphaS alphaT sigmaSqS sigmaSqT / sigmaSqT) •
            (x - xHatFromEps alphaT (Real.sqrt sigmaSqT) (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat) := by
        funext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmdiff, normSq3_smul, hnsq, hsnr_diff]
      unfold postVar snrVal
      field_simp [hAS.ne', hAT.ne', hSS.ne', hST.ne', hv.ne']
    exact ⟨hxsub, hnsq, hrev, hrev_score, hlt_eq, hsnr_pos⟩
  refine ⟨?_, ?_, vlb_log_telescope, ?_, ?_⟩
  · intro alphaS alphaT sigmaSqS sigmaSqT x eps epsHat hAS hAT hSS hST hv
    obtain ⟨h1, h2, h3, h4, h5, hsnr⟩ := hcore alphaS alphaT sigmaSqS sigmaSqT x eps epsHat hAS hAT hSS hST hv
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    unfold ltEq12
    exact mul_nonneg (mul_nonneg (by norm_num) hsnr.le) (normSq3_nonneg _)
  · intro sch t ht
    have hpt : 0 < alphaProd sch t := alphaProd_pos sch t
    have hpt1 : 0 < alphaProd sch (t + 1) := alphaProd_pos sch (t + 1)
    have hst : 0 < sigmaSqCum sch t := sigmaSqCum_pos sch ht
    have hst1 : 0 < sigmaSqCum sch (t + 1) := sigmaSqCum_pos sch (by omega)
    have h1mb : 0 < 1 - sch.beta (t + 1) := sub_pos.mpr (sch.hbeta_lt_one (t + 1))
    constructor
    · unfold snrVal sigmaSqCum
      rw [alphaProd_succ]
      have hst' : 1 - alphaProd sch t ≠ 0 := hst.ne'
      have hst1' : 1 - (1 - sch.beta (t + 1)) * alphaProd sch t ≠ 0 := by
        rw [← alphaProd_succ]; exact hst1.ne'
      field_simp [hpt.ne', h1mb.ne', hst', hst1']
      ring
    · exact div_pos (sch.hbeta_pos (t + 1)) (mul_pos h1mb hst)
  · intro alphaT sigmaSqT x hST
    have hlog := sub_one_sub_log_nonneg hST
    have hnx := normSq3_nonneg x
    constructor
    · unfold priorKL3
      have h1 : 0 ≤ alphaT ^ 2 * normSq3 x := mul_nonneg (sq_nonneg alphaT) hnx
      linarith
    · constructor
      · intro hzero
        unfold priorKL3 at hzero
        have h1 : 0 ≤ alphaT ^ 2 * normSq3 x := mul_nonneg (sq_nonneg alphaT) hnx
        have ha0 : alphaT ^ 2 * normSq3 x = 0 := by linarith
        have hl0 : sigmaSqT - 1 - Real.log sigmaSqT = 0 := by linarith
        have hax : alphaT • x = 0 := by
          rw [← normSq3_eq_zero_iff, normSq3_smul]
          exact ha0
        have hs1 : sigmaSqT = 1 := by
          by_contra hne
          have hpos := sub_one_sub_log_pos hST hne
          linarith
        exact ⟨hax, hs1⟩
      · rintro ⟨hax, rfl⟩
        unfold priorKL3
        have ha0 : alphaT ^ 2 * normSq3 x = 0 := by
          rw [← normSq3_smul, hax, (normSq3_eq_zero_iff 0).mpr rfl]
        rw [ha0, Real.log_one]
        ring
  · intro alphaS alphaT sigmaSqS sigmaSqT x eps epsHat hAS hAT hSS hST hv
    obtain ⟨_, _, _, _, h5, hsnr⟩ := hcore alphaS alphaT sigmaSqS sigmaSqT x eps epsHat hAS hAT hSS hST hv
    have hpub : ltPublished alphaS alphaT sigmaSqS sigmaSqT x
        (xHatFromEps alphaT (Real.sqrt sigmaSqT) (alphaT • x + Real.sqrt sigmaSqT • eps) epsHat)
        (alphaT • x + Real.sqrt sigmaSqT • eps) =
        -ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat := by
      unfold ltPublished
      rw [h5]
    refine ⟨hpub, ?_, ?_⟩
    · intro hne
      have hsub_ne : eps - epsHat ≠ 0 := sub_ne_zero.mpr hne.symm
      have hnsq_pos : 0 < normSq3 (eps - epsHat) := (normSq3_pos_iff _).mpr hsub_ne
      have hpos : 0 < ltEq12 alphaS alphaT sigmaSqS sigmaSqT eps epsHat := by
        unfold ltEq12
        exact mul_pos (mul_pos (by norm_num) hsnr) hnsq_pos
      rw [hpub]
      exact ⟨by linarith, hpos, by linarith⟩
    · intro B
      set c := (1 / 2 : ℝ) * (snrVal (alphaS ^ 2) sigmaSqS / snrVal (alphaT ^ 2) sigmaSqT - 1)
      have hc : 0 < c := mul_pos (by norm_num) hsnr
      set r : ℝ := max 1 ((|B| + 1) / c)
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      refine ⟨eps + ![r, 0, 0], ?_⟩
      obtain ⟨_, _, _, _, h5b, _⟩ := hcore alphaS alphaT sigmaSqS sigmaSqT x eps (eps + ![r, 0, 0])
        hAS hAT hSS hST hv
      unfold ltPublished
      rw [h5b]
      unfold ltEq12
      have hnsq : normSq3 (eps - (eps + ![r, 0, 0])) = r ^ 2 := by
        rw [sub_add_cancel_left, normSq3_neg]
        unfold normSq3 dot3
        simp
        ring
      rw [hnsq]
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr2 : (|B| + 1) / c ≤ r := le_max_right _ _
      have hcr : |B| + 1 ≤ c * r := by linarith [(div_le_iff₀ hc).mp hr2]
      have hr_sq : r ≤ r ^ 2 := by nlinarith
      have hcr2 : |B| + 1 ≤ c * r ^ 2 := by nlinarith
      have hB : -|B| ≤ B := neg_abs_le B
      change -(c * r ^ 2) < B
      linarith

/-! ### Helper lemmas for Cosine Similarity & Cauchy-Schwarz (Results Fig. 2) -/

private lemma dotN_nonneg_self {n : ℕ} (u : Fin n → ℝ) : 0 ≤ dotN u u := by
  unfold dotN
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma cauchy_schwarz_dotN {n : ℕ} (u v : Fin n → ℝ) (hu : 0 < dotN u u) :
    (dotN u v) ^ 2 ≤ dotN u u * dotN v v ∧
    ((dotN u v) ^ 2 = dotN u u * dotN v v ↔
      v = (dotN u v / dotN u u) • u) := by
  set t := dotN u v / dotN u u
  have hquad : ∑ i : Fin n, (t * u i - v i) ^ 2 =
      dotN v v - (dotN u v) ^ 2 / dotN u u := by
    have hexp : ∑ i : Fin n, (t * u i - v i) ^ 2 =
        t ^ 2 * dotN u u - 2 * t * dotN u v + dotN v v := by
      unfold dotN
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexp]
    change (dotN u v / dotN u u) ^ 2 * dotN u u - 2 * (dotN u v / dotN u u) * dotN u v + dotN v v =
      dotN v v - (dotN u v) ^ 2 / dotN u u
    field_simp [hu.ne']
    ring
  have hnonneg : 0 ≤ ∑ i : Fin n, (t * u i - v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hineq : (dotN u v) ^ 2 ≤ dotN u u * dotN v v := by
    rw [hquad] at hnonneg
    have hdiv : (dotN u v) ^ 2 / dotN u u ≤ dotN v v := by linarith
    have hmul := (div_le_iff₀ hu).mp hdiv
    linarith
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin n, (t * u i - v i) ^ 2 = 0 := by
      rw [hquad, heq]
      field_simp [hu.ne']
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (t * u i - v i))).mp hsum0
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hsub : t * u i - v i = 0 := sq_eq_zero_iff.mp hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · intro hv
    rw [hv]
    have h1 : dotN u (t • u) = t * dotN u u := by
      unfold dotN
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : dotN (t • u) (t • u) = t ^ 2 * dotN u u := by
      unfold dotN
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    ring

/-! ### Theorem 6: Training loss Bayes optimality, pharmacophore-conditioned guidance & cosine similarity -/

theorem solution_training_loss_bayes_optimality_and_pharmacophore_guidance :
    -- (1) Pythagorean risk decomposition & shared unique Bayes-optimal denoiser for Eq. (12) and Eq. (13)
    (∀ {m : ℕ} (w : Fin m → ℝ) (eps : Fin m → Vec3) (epsHat : Vec3) (cW : ℝ),
      (∀ i, 0 ≤ w i) → (∑ i : Fin m, w i = 1) → 0 < cW →
      let epsBar : Vec3 := ∑ i : Fin m, w i • eps i
      ∑ i : Fin m, w i * lTrain (eps i) epsHat =
        (∑ i : Fin m, w i * lTrain (eps i) epsBar) + lTrain epsBar epsHat ∧
      ∑ i : Fin m, w i * (cW * lTrain (eps i) epsBar) ≤
        ∑ i : Fin m, w i * (cW * lTrain (eps i) epsHat) ∧
      (∑ i : Fin m, w i * (cW * lTrain (eps i) epsBar) =
        ∑ i : Fin m, w i * (cW * lTrain (eps i) epsHat) ↔ epsHat = epsBar)) ∧
    -- (2) Exact Gaussian pharmacophore posterior, Tweedie consistency with Eq. (9), and score equivalence
    (∀ (alphaT sigmaT tauSq : ℝ) (pStar x zt : Vec3),
      0 < alphaT → 0 < sigmaT → 0 < tauSq →
      let sigmaSqT := sigmaT ^ 2
      normSq3 (zt - alphaT • x) / (2 * sigmaSqT) + normSq3 (x - pStar) / (2 * tauSq) =
        normSq3 (x - pharmaPostMean alphaT sigmaSqT tauSq pStar zt) /
          (2 * pharmaPostVar alphaT sigmaSqT tauSq) +
        normSq3 (zt - alphaT • pStar) / (2 * (alphaT ^ 2 * tauSq + sigmaSqT)) ∧
      xHatFromEps alphaT sigmaT zt (pharmaBayesEps alphaT sigmaT tauSq pStar zt) =
        pharmaPostMean alphaT sigmaSqT tauSq pStar zt ∧
      pharmaBayesEps alphaT sigmaT tauSq pStar zt =
        (-sigmaT) • pharmaCondScore alphaT sigmaSqT tauSq pStar zt) ∧
    -- (3) Strict monotone spatial localization under tightened pharmacophore constraint (Mpro GLU+ vs. GLU-)
    (∀ (alphaT sigmaSqT tauSqPlus tauSqMinus : ℝ) (pStar zt : Vec3),
      0 < alphaT → 0 < sigmaSqT → 0 < tauSqPlus → tauSqPlus < tauSqMinus →
      pharmaPullWeight alphaT sigmaSqT tauSqMinus < pharmaPullWeight alphaT sigmaSqT tauSqPlus ∧
      pharmaPostVar alphaT sigmaSqT tauSqPlus < pharmaPostVar alphaT sigmaSqT tauSqMinus ∧
      (zt ≠ alphaT • pStar →
        normSq3 (pharmaPostMean alphaT sigmaSqT tauSqPlus pStar zt - pStar) <
          normSq3 (pharmaPostMean alphaT sigmaSqT tauSqMinus pStar zt - pStar))) ∧
    -- (4) Exact residue-level interaction cosine similarity bounds [0, 1] and binary exact-match characterization
    (∀ {n : ℕ} (u v : Fin n → ℝ),
      (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 < dotN u u → 0 < dotN v v →
      0 ≤ cosineSim u v ∧ cosineSim u v ≤ 1 ∧ cosineSim u u = 1 ∧
      (cosineSim u v = 1 ↔ ∃ c : ℝ, 0 < c ∧ v = c • u) ∧
      ((∀ i, u i = 0 ∨ u i = 1) → (∀ i, v i = 0 ∨ v i = 1) → (cosineSim u v = 1 ↔ u = v))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m w eps epsHat cW hw hsum hcW
    dsimp only
    set epsBar : Vec3 := ∑ i : Fin m, w i • eps i
    have hpyth : ∑ i : Fin m, w i * lTrain (eps i) epsHat =
        (∑ i : Fin m, w i * lTrain (eps i) epsBar) + lTrain epsBar epsHat := by
      unfold lTrain normSq3 dot3
      have hcoord : ∀ k : Fin 3, ∑ i : Fin m, w i * (eps i k - epsBar k) = 0 := by
        intro k
        have h1 : ∑ i : Fin m, w i * (eps i k - epsBar k) =
            (∑ i : Fin m, w i * eps i k) - (∑ i : Fin m, w i) * epsBar k := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hbar : epsBar k = ∑ i : Fin m, w i * eps i k := by
          simp [epsBar, Finset.sum_apply]
        rw [h1, hsum, one_mul, hbar, sub_self]
      have hexp : ∀ i : Fin m,
          w i * ((1 / 2 : ℝ) * ((eps i 0 - epsHat 0) * (eps i 0 - epsHat 0) +
            (eps i 1 - epsHat 1) * (eps i 1 - epsHat 1) +
            (eps i 2 - epsHat 2) * (eps i 2 - epsHat 2))) =
          w i * ((1 / 2 : ℝ) * ((eps i 0 - epsBar 0) * (eps i 0 - epsBar 0) +
            (eps i 1 - epsBar 1) * (eps i 1 - epsBar 1) +
            (eps i 2 - epsBar 2) * (eps i 2 - epsBar 2))) +
          w i * ((1 / 2 : ℝ) * ((epsBar 0 - epsHat 0) * (epsBar 0 - epsHat 0) +
            (epsBar 1 - epsHat 1) * (epsBar 1 - epsHat 1) +
            (epsBar 2 - epsHat 2) * (epsBar 2 - epsHat 2))) +
          ((epsBar 0 - epsHat 0) * (w i * (eps i 0 - epsBar 0)) +
           (epsBar 1 - epsHat 1) * (w i * (eps i 1 - epsBar 1)) +
           (epsBar 2 - epsHat 2) * (w i * (eps i 2 - epsBar 2))) := by
        intro i; ring
      simp_rw [Pi.sub_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hsum, one_mul, hcoord 0, hcoord 1, hcoord 2]
      ring
    have hscale : ∀ e : Vec3, ∑ i : Fin m, w i * (cW * lTrain (eps i) e) =
        cW * ∑ i : Fin m, w i * lTrain (eps i) e := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlt_nonneg : 0 ≤ lTrain epsBar epsHat := by
      unfold lTrain
      exact mul_nonneg (by norm_num) (normSq3_nonneg _)
    refine ⟨hpyth, ?_, ?_⟩
    · rw [hscale, hscale, hpyth]
      nlinarith
    · rw [hscale, hscale, hpyth]
      constructor
      · intro heq
        have hl0 : lTrain epsBar epsHat = 0 := by nlinarith
        unfold lTrain at hl0
        have hn0 : normSq3 (epsBar - epsHat) = 0 := by linarith
        have hsub0 : epsBar - epsHat = 0 := (normSq3_eq_zero_iff _).mp hn0
        exact (sub_eq_zero.mp hsub0).symm
      · rintro rfl
        unfold lTrain
        rw [sub_self, (normSq3_eq_zero_iff 0).mpr rfl]
        ring
  · intro alphaT sigmaT tauSq pStar x zt hAT hST hTau
    dsimp only
    have hden : 0 < alphaT ^ 2 * tauSq + sigmaT ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold normSq3 dot3 pharmaPostMean pharmaPostVar pharmaPullWeight
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hST.ne', hTau.ne', hden.ne']
      ring
    · unfold xHatFromEps pharmaBayesEps pharmaPostMean pharmaPullWeight
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hAT.ne', hden.ne']
      ring
    · unfold pharmaBayesEps pharmaCondScore
      funext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · intro alphaT sigmaSqT tauSqPlus tauSqMinus pStar zt hAT hSS hTauP hTauLt
    have hTauM : 0 < tauSqMinus := lt_trans hTauP hTauLt
    have hdP : 0 < alphaT ^ 2 * tauSqPlus + sigmaSqT := by positivity
    have hdM : 0 < alphaT ^ 2 * tauSqMinus + sigmaSqT := by positivity
    have hpull : pharmaPullWeight alphaT sigmaSqT tauSqMinus <
        pharmaPullWeight alphaT sigmaSqT tauSqPlus := by
      unfold pharmaPullWeight
      rw [div_lt_div_iff₀ hdM hdP]
      have hpos : 0 < alphaT ^ 2 * sigmaSqT * (tauSqMinus - tauSqPlus) := by
        have hdt : 0 < tauSqMinus - tauSqPlus := sub_pos.mpr hTauLt
        positivity
      nlinarith
    have hvar : pharmaPostVar alphaT sigmaSqT tauSqPlus <
        pharmaPostVar alphaT sigmaSqT tauSqMinus := by
      unfold pharmaPostVar
      rw [div_lt_div_iff₀ hdP hdM]
      have hpos : 0 < sigmaSqT ^ 2 * (tauSqMinus - tauSqPlus) := by
        have hdt : 0 < tauSqMinus - tauSqPlus := sub_pos.mpr hTauLt
        positivity
      nlinarith
    refine ⟨hpull, hvar, ?_⟩
    intro hne
    have hdiff_id : ∀ tau : ℝ, 0 < alphaT ^ 2 * tau + sigmaSqT →
        pharmaPostMean alphaT sigmaSqT tau pStar zt - pStar =
        (alphaT * tau / (alphaT ^ 2 * tau + sigmaSqT)) • (zt - alphaT • pStar) := by
      intro tau hd
      unfold pharmaPostMean pharmaPullWeight
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hd.ne']
      ring
    rw [hdiff_id tauSqPlus hdP, hdiff_id tauSqMinus hdM, normSq3_smul, normSq3_smul]
    have hnsq_pos : 0 < normSq3 (zt - alphaT • pStar) :=
      (normSq3_pos_iff _).mpr (sub_ne_zero.mpr hne)
    have hcoeff_pos : 0 < alphaT * tauSqPlus / (alphaT ^ 2 * tauSqPlus + sigmaSqT) :=
      div_pos (mul_pos hAT hTauP) hdP
    have hcoeff_lt : alphaT * tauSqPlus / (alphaT ^ 2 * tauSqPlus + sigmaSqT) <
        alphaT * tauSqMinus / (alphaT ^ 2 * tauSqMinus + sigmaSqT) := by
      rw [div_lt_div_iff₀ hdP hdM]
      have hpos : 0 < alphaT * sigmaSqT * (tauSqMinus - tauSqPlus) := by
        have hdt : 0 < tauSqMinus - tauSqPlus := sub_pos.mpr hTauLt
        positivity
      nlinarith
    have hsq_lt : (alphaT * tauSqPlus / (alphaT ^ 2 * tauSqPlus + sigmaSqT)) ^ 2 <
        (alphaT * tauSqMinus / (alphaT ^ 2 * tauSqMinus + sigmaSqT)) ^ 2 := by
      nlinarith
    exact mul_lt_mul_of_pos_right hsq_lt hnsq_pos
  · intro n u v hu_nn hv_nn hu_pos hv_pos
    have hnu : 0 < normN u := Real.sqrt_pos.mpr hu_pos
    have hnv : 0 < normN v := Real.sqrt_pos.mpr hv_pos
    have hprod_pos : 0 < normN u * normN v := mul_pos hnu hnv
    have hdot_nn : 0 ≤ dotN u v := Finset.sum_nonneg fun i _ => mul_nonneg (hu_nn i) (hv_nn i)
    obtain ⟨hcs, hcs_eq⟩ := cauchy_schwarz_dotN u v hu_pos
    have hdot_le : dotN u v ≤ normN u * normN v := by
      unfold normN
      rw [← Real.sqrt_mul hu_pos.le]
      calc dotN u v = Real.sqrt ((dotN u v) ^ 2) := (Real.sqrt_sq hdot_nn).symm
        _ ≤ Real.sqrt (dotN u u * dotN v v) := Real.sqrt_le_sqrt hcs
    have hcos_nn : 0 ≤ cosineSim u v := div_nonneg hdot_nn hprod_pos.le
    have hcos_le : cosineSim u v ≤ 1 := (div_le_one hprod_pos).mpr hdot_le
    have hcos_self : cosineSim u u = 1 := by
      unfold cosineSim normN
      rw [Real.mul_self_sqrt hu_pos.le, div_self hu_pos.ne']
    have hcol : cosineSim u v = 1 ↔ ∃ c : ℝ, 0 < c ∧ v = c • u := by
      constructor
      · intro h1
        have hdot_eq : dotN u v = normN u * normN v := by
          unfold cosineSim at h1
          exact (div_eq_one_iff_eq hprod_pos.ne').mp h1
        have hsq_eq : (dotN u v) ^ 2 = dotN u u * dotN v v := by
          rw [hdot_eq, mul_pow]
          unfold normN
          rw [Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le]
        have hv_eq := hcs_eq.mp hsq_eq
        refine ⟨dotN u v / dotN u u, ?_, hv_eq⟩
        exact div_pos (hdot_eq ▸ hprod_pos) hu_pos
      · rintro ⟨c, hc, rfl⟩
        unfold cosineSim normN
        have h1 : dotN u (c • u) = c * dotN u u := by
          unfold dotN; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp; ring
        have h2 : dotN (c • u) (c • u) = c ^ 2 * dotN u u := by
          unfold dotN; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp; ring
        rw [h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
        have hmul : Real.sqrt (dotN u u) * (c * Real.sqrt (dotN u u)) = c * dotN u u := by
          calc Real.sqrt (dotN u u) * (c * Real.sqrt (dotN u u))
              = c * (Real.sqrt (dotN u u) * Real.sqrt (dotN u u)) := by ring
            _ = c * dotN u u := by rw [Real.mul_self_sqrt hu_pos.le]
        rw [hmul, div_self (mul_pos hc hu_pos).ne']
    refine ⟨hcos_nn, hcos_le, hcos_self, hcol, ?_⟩
    intro hu_bin hv_bin
    constructor
    · intro h1
      obtain ⟨c, hc, hv_eq⟩ := hcol.mp h1
      have hne0 : ∃ i : Fin n, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : dotN u u = 0 := by
          unfold dotN
          exact Finset.sum_eq_zero fun i _ => by simp [hall i]
        linarith
      obtain ⟨i0, hi0⟩ := hne0
      have hui0 : u i0 = 1 := (hu_bin i0).resolve_left hi0
      have hvi0 : v i0 = c := by
        have := congrFun hv_eq i0
        simp [hui0] at this
        exact this
      have hc1 : c = 1 := by
        rcases hv_bin i0 with h0 | h1v
        · linarith
        · linarith
      rw [hv_eq, hc1, one_smul]
    · rintro rfl
      exact hcos_self

/-! ### Theorem 7: Unified `SE(3)` reverse-kernel symmetry & necessity of pocket centering -/

private lemma revMeanFromMap_rot {C : Type*} (phiX : Vec3 → C → Vec3) (rotC : Mat3 → C → C)
    (shiftC : Vec3 → C → C) (alphaS alphaT sigmaSqS sigmaSqT : ℝ)
    (hphi : ∀ (R : Mat3), IsRotation3 R → ∀ (b zt : Vec3) (c : C),
      phiX (rigidAct R b zt) (shiftC b (rotC R c)) = rigidAct R b (phiX zt c))
    (hsh0 : ∀ c : C, shiftC 0 c = c)
    (R : Mat3) (hR : IsRotation3 R) (zt : Vec3) (c : C) :
    revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT (R.mulVec zt) (rotC R c) =
      R.mulVec (revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT zt c) := by
  have hphi0 : phiX (R.mulVec zt) (rotC R c) = R.mulVec (phiX zt c) := by
    have h := hphi R hR 0 zt c
    simpa [rigidAct, hsh0] using h
  have heps : epsFromMapEgnn phiX (R.mulVec zt) (rotC R c) =
      R.mulVec (epsFromMapEgnn phiX zt c) := by
    unfold epsFromMapEgnn
    rw [hphi0, Matrix.mulVec_sub]
  unfold revMeanFromMap postMean xHatFromEps
  rw [heps, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem solution_se3_reverse_kernel_symmetry_and_centering_theorem :
    -- (1) Residual noise eps_hat = Phi_x(z_t, c) - z_t is translation-invariant and SO(3)-equivariant;
    --     revMeanFromMap is SO(3)-equivariant and the reverse Gaussian KL quadratic form is SO(3)-invariant
    (∀ {C : Type*} (phiX : Vec3 → C → Vec3) (rotC : Mat3 → C → C) (shiftC : Vec3 → C → C)
      (alphaS alphaT sigmaSqS sigmaSqT : ℝ),
      (∀ (R : Mat3), IsRotation3 R → ∀ (b zt : Vec3) (c : C),
        phiX (rigidAct R b zt) (shiftC b (rotC R c)) = rigidAct R b (phiX zt c)) →
      (∀ c : C, shiftC 0 c = c) →
      ∀ (R : Mat3), IsRotation3 R → ∀ (b zs zt : Vec3) (c : C),
        epsFromMapEgnn phiX (rigidAct R b zt) (shiftC b (rotC R c)) =
          R.mulVec (epsFromMapEgnn phiX zt c) ∧
        revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT (R.mulVec zt) (rotC R c) =
          R.mulVec (revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT zt c) ∧
        isoGaussKL3 (R.mulVec zs)
          (revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT (R.mulVec zt) (rotC R c))
          (postVar alphaS alphaT sigmaSqS sigmaSqT) =
        isoGaussKL3 zs (revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT zt c)
          (postVar alphaS alphaT sigmaSqS sigmaSqT)) ∧
    -- (2) Exact nonzero translation-equivariance defect without pocket centering
    (∀ {C : Type*} (phiX : Vec3 → C → Vec3) (shiftC : Vec3 → C → C)
      (alphaS alphaT sigmaSqS sigmaSqT : ℝ),
      0 < alphaT → alphaT < alphaS → alphaS ≤ 1 → 0 < sigmaSqT →
      (∀ (b zt : Vec3) (c : C), phiX (zt + b) (shiftC b c) = phiX zt c + b) →
      ∀ (b zt : Vec3) (c : C),
        let sigT := Real.sqrt sigmaSqT
        xHatFromEps alphaT sigT (zt + b) (epsFromMapEgnn phiX (zt + b) (shiftC b c)) -
          (xHatFromEps alphaT sigT zt (epsFromMapEgnn phiX zt c) + b) =
          (1 / alphaT - 1) • b ∧
        revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT (zt + b) (shiftC b c) -
          (revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT zt c + b) =
          (1 / alphaRel alphaS alphaT - 1) • b ∧
        (b ≠ 0 →
          xHatFromEps alphaT sigT (zt + b) (epsFromMapEgnn phiX (zt + b) (shiftC b c)) ≠
            xHatFromEps alphaT sigT zt (epsFromMapEgnn phiX zt c) + b ∧
          revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT (zt + b) (shiftC b c) ≠
            revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT zt c + b)) ∧
    -- (3) Pocket-centroid centering restores exact full SE(3)-equivariance & SE(3)-kernel invariance
    (∀ {C : Type*} (phiX : Vec3 → C → Vec3) (rotC : Mat3 → C → C) (shiftC : Vec3 → C → C)
      (pocketCenter : C → Vec3) (alphaS alphaT sigmaSqS sigmaSqT : ℝ),
      (∀ (R : Mat3), IsRotation3 R → ∀ (b zt : Vec3) (c : C),
        phiX (rigidAct R b zt) (shiftC b (rotC R c)) = rigidAct R b (phiX zt c)) →
      (∀ c : C, shiftC 0 c = c) →
      (∀ (R : Mat3), IsRotation3 R → ∀ (b : Vec3) (c : C),
        pocketCenter (shiftC b (rotC R c)) = rigidAct R b (pocketCenter c)) →
      (∀ (R : Mat3), IsRotation3 R → ∀ (b : Vec3) (c : C),
        shiftC (-pocketCenter (shiftC b (rotC R c))) (shiftC b (rotC R c)) =
          rotC R (shiftC (-pocketCenter c) c)) →
      ∀ (R : Mat3), IsRotation3 R → ∀ (b zs zt : Vec3) (c : C),
        revMeanCentered phiX shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT
          (rigidAct R b zt) (shiftC b (rotC R c)) =
        rigidAct R b
          (revMeanCentered phiX shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT zt c) ∧
        isoGaussKL3 (rigidAct R b zs)
          (revMeanCentered phiX shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT
            (rigidAct R b zt) (shiftC b (rotC R c)))
          (postVar alphaS alphaT sigmaSqS sigmaSqT) =
        isoGaussKL3 zs
          (revMeanCentered phiX shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT zt c)
          (postVar alphaS alphaT sigmaSqS sigmaSqT)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C phiX rotC shiftC alphaS alphaT sigmaSqS sigmaSqT hphi hsh0 R hR b zs zt c
    have heps : epsFromMapEgnn phiX (rigidAct R b zt) (shiftC b (rotC R c)) =
        R.mulVec (epsFromMapEgnn phiX zt c) := by
      unfold epsFromMapEgnn
      rw [hphi R hR b zt c, rigidAct_sub]
    have hrm := revMeanFromMap_rot phiX rotC shiftC alphaS alphaT sigmaSqS sigmaSqT hphi hsh0 R hR zt c
    refine ⟨heps, hrm, ?_⟩
    unfold isoGaussKL3
    rw [hrm, ← Matrix.mulVec_sub, orthogonal_normSq3 R hR.1]
  · intro C phiX shiftC alphaS alphaT sigmaSqS sigmaSqT hAT hAT_lt hAS_le hST hphi b zt c
    dsimp only
    have hAS : 0 < alphaS := lt_trans hAT hAT_lt
    have heps_inv : epsFromMapEgnn phiX (zt + b) (shiftC b c) = epsFromMapEgnn phiX zt c := by
      unfold epsFromMapEgnn
      rw [hphi b zt c]
      abel
    have hx_def : xHatFromEps alphaT (Real.sqrt sigmaSqT) (zt + b)
        (epsFromMapEgnn phiX (zt + b) (shiftC b c)) -
        (xHatFromEps alphaT (Real.sqrt sigmaSqT) zt (epsFromMapEgnn phiX zt c) + b) =
        (1 / alphaT - 1) • b := by
      rw [heps_inv]
      unfold xHatFromEps
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hm_def : revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT (zt + b) (shiftC b c) -
        (revMeanFromMap phiX alphaS alphaT sigmaSqS sigmaSqT zt c + b) =
        (1 / alphaRel alphaS alphaT - 1) • b := by
      unfold revMeanFromMap
      rw [heps_inv]
      unfold postMean xHatFromEps sigmaSqRel alphaRel
      funext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hAS.ne', hAT.ne', hST.ne']
      ring
    refine ⟨hx_def, hm_def, ?_⟩
    intro hb
    have hc1 : 1 / alphaT - 1 ≠ 0 := by
      have h1 : 1 < 1 / alphaT := by
        rw [one_lt_div hAT]
        linarith
      linarith
    have hc2 : 1 / alphaRel alphaS alphaT - 1 ≠ 0 := by
      unfold alphaRel
      have h1 : 1 < 1 / (alphaT / alphaS) := by
        rw [one_lt_div (div_pos hAT hAS), div_lt_one hAS]
        exact hAT_lt
      linarith
    constructor
    · intro heq
      have h0 : (1 / alphaT - 1) • b = 0 := by
        rw [← hx_def, heq, sub_self]
      have hb0 : b = 0 := by
        funext k
        have hk := congrFun h0 k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left hc1
      exact hb hb0
    · intro heq
      have h0 : (1 / alphaRel alphaS alphaT - 1) • b = 0 := by
        rw [← hm_def, heq, sub_self]
      have hb0 : b = 0 := by
        funext k
        have hk := congrFun h0 k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left hc2
      exact hb hb0
  · intro C phiX rotC shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT hphi hsh0 hpc hcomm R hR b zs zt c
    have hctr : revMeanCentered phiX shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT
        (rigidAct R b zt) (shiftC b (rotC R c)) =
        rigidAct R b
          (revMeanCentered phiX shiftC pocketCenter alphaS alphaT sigmaSqS sigmaSqT zt c) := by
      unfold revMeanCentered
      rw [hcomm R hR b c, hpc R hR b c, rigidAct_sub,
          revMeanFromMap_rot phiX rotC shiftC alphaS alphaT sigmaSqS sigmaSqT hphi hsh0 R hR]
      unfold rigidAct
      rw [Matrix.mulVec_add]
      abel
    refine ⟨hctr, ?_⟩
    unfold isoGaussKL3
    rw [hctr, rigidAct_sub, orthogonal_normSq3 R hR.1]

end

end BioProblems.DiffPharmaConditionalDiffusion
