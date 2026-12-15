import BioProblems.Statements.NeuralEulersRotationBindingEnergy

/-!
# Verified Proofs: Neural Euler's Rotation Equation (NERE) for Protein-Ligand Binding Energy

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.NeuralEulersRotationBindingEnergy` for Jin et al. (2023),
ICML 2023 / `arXiv:2301.10814`.
-/

namespace BioProblems.Proofs.NeuralEulersRotationBindingEnergy

open BioProblems.Statements.NeuralEulersRotationBindingEnergy

private lemma normSq_nonneg (a : Vec3) : 0 ≤ Vec3.normSq a := by
  unfold Vec3.normSq Vec3.dot
  nlinarith [sq_nonneg a.x, sq_nonneg a.y, sq_nonneg a.z]

private lemma normSq_eq_zero_iff (a : Vec3) : Vec3.normSq a = 0 ↔ a = Vec3.zero := by
  unfold Vec3.normSq Vec3.dot Vec3.zero
  constructor
  · intro h
    have hx : a.x = 0 := by nlinarith
    have hy : a.y = 0 := by nlinarith
    have hz : a.z = 0 := by nlinarith
    ext <;> assumption
  · intro h
    rw [h]; norm_num

private lemma mulVec_mul (A B : Mat3) (v : Vec3) :
    (A.mul B).mulVec v = A.mulVec (B.mulVec v) := by
  ext <;> simp [Mat3.mul, Mat3.mulVec] <;> ring

private lemma id_mulVec (v : Vec3) : Mat3.id.mulVec v = v := by
  ext <;> simp [Mat3.id, Mat3.mulVec]

private lemma mulVec_smul (A : Mat3) (c : ℝ) (v : Vec3) :
    A.mulVec (Vec3.smul c v) = Vec3.smul c (A.mulVec v) := by
  ext <;> simp [Mat3.mulVec, Vec3.smul] <;> ring

private lemma mulVec_add (A : Mat3) (a b : Vec3) :
    A.mulVec (Vec3.add a b) = Vec3.add (A.mulVec a) (A.mulVec b) := by
  ext <;> simp [Mat3.mulVec, Vec3.add] <;> ring

private lemma mulVec_sum {n : ℕ} (A : Mat3) (f : Fin n → Vec3) :
    A.mulVec (Vec3.sum f) = Vec3.sum (fun i => A.mulVec (f i)) := by
  ext <;> simp [Mat3.mulVec, Vec3.sum, Finset.mul_sum, Finset.sum_add_distrib]

private lemma mat_sum_mulVec {n : ℕ} (M : Fin n → Mat3) (v : Vec3) :
    (Mat3.sum M).mulVec v = Vec3.sum (fun i => (M i).mulVec v) := by
  ext <;> simp [Mat3.sum, Mat3.mulVec, Vec3.sum, Finset.sum_mul, Finset.sum_add_distrib]

private lemma dot_sum_right {n : ℕ} (v : Vec3) (f : Fin n → Vec3) :
    Vec3.dot v (Vec3.sum f) = ∑ i : Fin n, Vec3.dot v (f i) := by
  simp [Vec3.dot, Vec3.sum, Finset.mul_sum, Finset.sum_add_distrib]

private lemma mat_mul_sum_right {n : ℕ} (A : Mat3) (M : Fin n → Mat3) :
    A.mul (Mat3.sum M) = Mat3.sum (fun i => A.mul (M i)) := by
  ext <;> simp [Mat3.mul, Mat3.sum, Finset.mul_sum, Finset.sum_add_distrib]

private lemma mat_sum_mul_left {n : ℕ} (M : Fin n → Mat3) (B : Mat3) :
    (Mat3.sum M).mul B = Mat3.sum (fun i => (M i).mul B) := by
  ext <;> simp [Mat3.mul, Mat3.sum, Finset.sum_mul, Finset.sum_add_distrib]

private lemma det_mul_transpose (A : Mat3) : (A.mul A.transpose).det = A.det ^ 2 := by
  simp [Mat3.mul, Mat3.transpose, Mat3.det]
  ring

private lemma orthogonal_det (R : Mat3) (hR : R.IsOrthogonal) : R.det = 1 ∨ R.det = -1 := by
  have h1 : (R.mul R.transpose).det = Mat3.id.det := congrArg Mat3.det hR.1
  rw [det_mul_transpose] at h1
  have hid : Mat3.id.det = 1 := by simp [Mat3.id, Mat3.det]
  rw [hid] at h1
  have hfac : (R.det - 1) * (R.det + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> linarith

private lemma orthogonal_dot (R : Mat3) (hR : R.IsOrthogonal) (a b : Vec3) :
    Vec3.dot (R.mulVec a) (R.mulVec b) = Vec3.dot a b := by
  have hT : ∀ u v : Vec3, Vec3.dot (R.mulVec u) v = Vec3.dot u (R.transpose.mulVec v) := by
    intro u v; simp [Vec3.dot, Mat3.mulVec, Mat3.transpose]; ring
  rw [hT, ← mulVec_mul, hR.2, id_mulVec]

private lemma triple_product_mul (R : Mat3) (u a b : Vec3) :
    Vec3.dot (R.mulVec u) (Vec3.cross (R.mulVec a) (R.mulVec b)) =
      R.det * Vec3.dot u (Vec3.cross a b) := by
  simp [Vec3.dot, Vec3.cross, Mat3.mulVec, Mat3.det]
  ring

private lemma orthogonal_cross (R : Mat3) (hR : R.IsOrthogonal) (a b : Vec3) :
    Vec3.cross (R.mulVec a) (R.mulVec b) = Vec3.smul R.det (R.mulVec (Vec3.cross a b)) := by
  have hdot : ∀ w : Vec3,
      Vec3.dot w (Vec3.cross (R.mulVec a) (R.mulVec b)) =
        Vec3.dot w (Vec3.smul R.det (R.mulVec (Vec3.cross a b))) := by
    intro w
    have hw : w = R.mulVec (R.transpose.mulVec w) := by
      rw [← mulVec_mul, hR.1, id_mulVec]
    conv_lhs => rw [hw]
    rw [triple_product_mul]
    have hsmul : Vec3.dot w (Vec3.smul R.det (R.mulVec (Vec3.cross a b))) =
        R.det * Vec3.dot w (R.mulVec (Vec3.cross a b)) := by
      simp [Vec3.dot, Vec3.smul]; ring
    rw [hsmul]
    congr 1
    conv_rhs => rw [hw]
    rw [orthogonal_dot R hR]
  have hx := hdot ⟨1, 0, 0⟩
  have hy := hdot ⟨0, 1, 0⟩
  have hz := hdot ⟨0, 0, 1⟩
  simp [Vec3.dot] at hx hy hz
  ext <;> assumption

private lemma mat3_ext_mulVec (A B : Mat3) (h : ∀ v : Vec3, A.mulVec v = B.mulVec v) : A = B := by
  have h1 := h ⟨1, 0, 0⟩
  have h2 := h ⟨0, 1, 0⟩
  have h3 := h ⟨0, 0, 1⟩
  have h11 := congrArg Vec3.x h1; have h21 := congrArg Vec3.y h1; have h31 := congrArg Vec3.z h1
  have h12 := congrArg Vec3.x h2; have h22 := congrArg Vec3.y h2; have h32 := congrArg Vec3.z h2
  have h13 := congrArg Vec3.x h3; have h23 := congrArg Vec3.y h3; have h33 := congrArg Vec3.z h3
  simp [Mat3.mulVec] at h11 h21 h31 h12 h22 h32 h13 h23 h33
  ext <;> assumption

private lemma atomInertia_mulVec (r v : Vec3) :
    (atomInertia r).mulVec v =
      Vec3.sub (Vec3.smul (Vec3.normSq r) v) (Vec3.smul (Vec3.dot r v) r) := by
  ext <;> simp [atomInertia, Mat3.mulVec, Vec3.sub, Vec3.smul, Vec3.normSq, Vec3.dot] <;> ring

private lemma mulVec_sub (A : Mat3) (a b : Vec3) :
    A.mulVec (Vec3.sub a b) = Vec3.sub (A.mulVec a) (A.mulVec b) := by
  ext <;> simp [Mat3.mulVec, Vec3.sub] <;> ring

private lemma atomInertia_conj (R : Mat3) (hR : R.IsOrthogonal) (r : Vec3) :
    atomInertia (R.mulVec r) = R.mul ((atomInertia r).mul R.transpose) := by
  refine mat3_ext_mulVec _ _ ?_
  intro v
  rw [atomInertia_mulVec, mulVec_mul, mulVec_mul, atomInertia_mulVec,
    mulVec_sub, mulVec_smul, mulVec_smul, ← mulVec_mul, hR.1, id_mulVec]
  have hn : Vec3.normSq (R.mulVec r) = Vec3.normSq r := orthogonal_dot R hR r r
  have hd : Vec3.dot (R.mulVec r) v = Vec3.dot r (R.transpose.mulVec v) := by
    have hv : v = R.mulVec (R.transpose.mulVec v) := by
      rw [← mulVec_mul, hR.1, id_mulVec]
    conv_lhs => rw [hv]
    exact orthogonal_dot R hR r (R.transpose.mulVec v)
  rw [hn, hd]

/-- Proof of Target 1: Ligand inertia tensor symmetry, exact cross-product quadratic form,
trace, and non-collinearity positive-definiteness criterion. -/
theorem solution_inertia_tensor_structure : TargetInertiaTensorStructure := by
  intro n r
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [inertiaTensor, Mat3.transpose, Mat3.sum, atomInertia, mul_comm]
  · simp [inertiaTensor, Mat3.trace, Mat3.sum, atomInertia, Vec3.normSq, Vec3.dot,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  · intro v
    have hq : Vec3.dot v ((inertiaTensor r).mulVec v) =
        ∑ i : Fin n, Vec3.normSq (Vec3.cross (r i) v) := by
      unfold inertiaTensor
      rw [mat_sum_mulVec, dot_sum_right]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [Vec3.dot, Vec3.normSq, Vec3.cross, atomInertia, Mat3.mulVec]
      ring
    have hnn : 0 ≤ Vec3.dot v ((inertiaTensor r).mulVec v) := by
      rw [hq]
      exact Finset.sum_nonneg (fun i _ => normSq_nonneg _)
    refine ⟨hq, hnn, ?_⟩
    rw [hq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => normSq_nonneg _)]
    constructor
    · intro h i
      exact (normSq_eq_zero_iff _).mp (h i (Finset.mem_univ i))
    · intro h i _
      exact (normSq_eq_zero_iff _).mpr (h i)
  · constructor
    · intro hspd v hv
      have hpos := hspd v hv
      by_contra hcol
      push Not at hcol
      have hq : Vec3.dot v ((inertiaTensor r).mulVec v) =
          ∑ i : Fin n, Vec3.normSq (Vec3.cross (r i) v) := by
        unfold inertiaTensor
        rw [mat_sum_mulVec, dot_sum_right]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [Vec3.dot, Vec3.normSq, Vec3.cross, atomInertia, Mat3.mulVec]
        ring
      have hzero : Vec3.dot v ((inertiaTensor r).mulVec v) = 0 := by
        rw [hq]
        exact Finset.sum_eq_zero (fun i _ => (normSq_eq_zero_iff _).mpr (hcol i))
      linarith
    · intro hnc v hv
      have hq : Vec3.dot v ((inertiaTensor r).mulVec v) =
          ∑ i : Fin n, Vec3.normSq (Vec3.cross (r i) v) := by
        unfold inertiaTensor
        rw [mat_sum_mulVec, dot_sum_right]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [Vec3.dot, Vec3.normSq, Vec3.cross, atomInertia, Mat3.mulVec]
        ring
      have hnn : 0 ≤ Vec3.dot v ((inertiaTensor r).mulVec v) := by
        rw [hq]
        exact Finset.sum_nonneg (fun i _ => normSq_nonneg _)
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso
        obtain ⟨i, hi⟩ := hnc v hv
        have h0' : ∑ j : Fin n, Vec3.normSq (Vec3.cross (r j) v) = 0 := hq.symm.trans h0.symm
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq_nonneg _)] at h0'
        exact hi ((normSq_eq_zero_iff _).mp (h0' i (Finset.mem_univ i)))
      · exact hpos

/-- Proof of Target 2: Exact `O(3)` / `SO(3)` equivariance of center of mass, inertia tensor,
torque, and Euler's rotation equation (Proposition 1 + axial-vector reflection refinement). -/
theorem solution_proposition1_equivariance_and_pseudovector_refinement :
    TargetProposition1EquivarianceAndPseudovectorRefinement := by
  refine ⟨orthogonal_det, ?_, ?_⟩
  · intro R a b hR
    exact ⟨orthogonal_dot R hR a b, orthogonal_cross R hR a b⟩
  · intro n R x r f ω dt hR
    have hcm : centerOfMass (fun i => R.mulVec (x i)) = R.mulVec (centerOfMass x) := by
      unfold centerOfMass
      rw [mulVec_smul, mulVec_sum]
    have hI : inertiaTensor (fun i => R.mulVec (r i)) =
        R.mul ((inertiaTensor r).mul R.transpose) := by
      unfold inertiaTensor
      rw [mat_sum_mul_left, mat_mul_sum_right]
      congr 1
      funext i
      exact atomInertia_conj R hR (r i)
    have htau : torque (fun i => R.mulVec (r i)) (fun i => R.mulVec (f i)) =
        Vec3.smul R.det (R.mulVec (torque r f)) := by
      unfold torque
      rw [mulVec_sum]
      ext <;> simp only [Vec3.sum, Vec3.smul, Finset.mul_sum] <;>
        refine Finset.sum_congr rfl (fun i _ => ?_)
      · exact congrArg Vec3.x (orthogonal_cross R hR (r i) (f i))
      · exact congrArg Vec3.y (orthogonal_cross R hR (r i) (f i))
      · exact congrArg Vec3.z (orthogonal_cross R hR (r i) (f i))
    have heuler : (inertiaTensor r).mulVec ω = Vec3.smul dt (torque r f) →
        (inertiaTensor (fun i => R.mulVec (r i))).mulVec (Vec3.smul R.det (R.mulVec ω)) =
          Vec3.smul dt (torque (fun i => R.mulVec (r i)) (fun i => R.mulVec (f i))) := by
      intro hEq
      rw [hI, htau, mulVec_smul, mulVec_mul, mulVec_mul, ← mulVec_mul R.transpose R ω,
        hR.2, id_mulVec, hEq, mulVec_smul]
      ext <;> simp [Vec3.smul] <;> ring
    refine ⟨hcm, hI, htau, heuler, ?_⟩
    intro hSO
    have hdet1 : R.det = 1 := hSO.2
    have hsmul1 : ∀ v : Vec3, Vec3.smul (1 : ℝ) v = v := by
      intro v; ext <;> simp [Vec3.smul]
    refine ⟨?_, ?_⟩
    · rw [htau, hdet1, hsmul1]
    · intro hEq
      have h := heuler hEq
      rwa [hdet1, hsmul1] at h

/-- Proof of Target 3: Rodrigues' rotation axis invariance, rigid-body isometry, and full
`O(3)` equivariance under the pseudovector angular velocity law `ω' = (det R) R ω`. -/
theorem solution_rodrigues_rigid_body_equivariance : TargetRodriguesRigidBodyEquivariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    unfold rodrigues
    split_ifs
    · rfl
    · ext <;> simp [Vec3.add, Vec3.smul, Vec3.cross] <;> ring
  · intro ω x y
    have hdot_eq : ∀ u v : Vec3, Vec3.dot (rodrigues ω u) (rodrigues ω v) = Vec3.dot u v := by
      intro u v
      unfold rodrigues
      split_ifs with h0
      · rfl
      · dsimp only
        have hn_pos : 0 < Vec3.normSq ω := by
          have hnn := normSq_nonneg ω
          rcases eq_or_lt_of_le hnn with h | h
          · exact absurd ((normSq_eq_zero_iff ω).mp h.symm) h0
          · exact h
        set θ := Real.sqrt (Vec3.normSq ω)
        have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hn_pos
        have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
        have hθ2 : θ ^ 2 = Vec3.normSq ω := Real.sq_sqrt (le_of_lt hn_pos)
        have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have h1 : (Real.sin θ / θ) ^ 2 * Vec3.normSq ω +
            ((1 - Real.cos θ) / θ ^ 2) ^ 2 * (Vec3.normSq ω) ^ 2 -
            2 * ((1 - Real.cos θ) / θ ^ 2) * Vec3.normSq ω = 0 := by
          rw [← hθ2]
          field_simp [hθ_ne]
          nlinarith [htrig]
        set c1 := Real.sin θ / θ
        set c2 := (1 - Real.cos θ) / θ ^ 2
        have halg : Vec3.dot
            (Vec3.add u (Vec3.add (Vec3.smul c1 (Vec3.cross ω u))
              (Vec3.smul c2 (Vec3.cross ω (Vec3.cross ω u)))))
            (Vec3.add v (Vec3.add (Vec3.smul c1 (Vec3.cross ω v))
              (Vec3.smul c2 (Vec3.cross ω (Vec3.cross ω v))))) - Vec3.dot u v =
            (c1 ^ 2 * Vec3.normSq ω + c2 ^ 2 * (Vec3.normSq ω) ^ 2 - 2 * c2 * Vec3.normSq ω) *
              (Vec3.dot (Vec3.cross ω u) (Vec3.cross ω v) / Vec3.normSq ω) := by
          have hnne : Vec3.normSq ω ≠ 0 := ne_of_gt hn_pos
          field_simp [hnne]
          simp [Vec3.dot, Vec3.normSq, Vec3.add, Vec3.smul, Vec3.cross]
          ring
        have hzero : Vec3.dot
            (Vec3.add u (Vec3.add (Vec3.smul c1 (Vec3.cross ω u))
              (Vec3.smul c2 (Vec3.cross ω (Vec3.cross ω u)))))
            (Vec3.add v (Vec3.add (Vec3.smul c1 (Vec3.cross ω v))
              (Vec3.smul c2 (Vec3.cross ω (Vec3.cross ω v))))) - Vec3.dot u v = 0 := by
          rw [halg, h1, zero_mul]
        linarith
    exact ⟨hdot_eq x y, hdot_eq x x⟩
  · intro R ω x hR
    have hdet_sq : R.det ^ 2 = 1 := by
      rcases orthogonal_det R hR with h | h <;> rw [h] <;> norm_num
    set ω' := Vec3.smul R.det (R.mulVec ω)
    have hnorm : Vec3.normSq ω' = Vec3.normSq ω := by
      have h1 : Vec3.normSq ω' = R.det ^ 2 * Vec3.normSq (R.mulVec ω) := by
        simp [ω', Vec3.normSq, Vec3.dot, Vec3.smul]; ring
      rw [h1, hdet_sq, one_mul]
      exact orthogonal_dot R hR ω ω
    have hzero_iff : ω' = Vec3.zero ↔ ω = Vec3.zero := by
      rw [← normSq_eq_zero_iff, ← normSq_eq_zero_iff, hnorm]
    unfold rodrigues
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hzero_iff.mp h1) h2
    · exact absurd (hzero_iff.mpr h2) h1
    · dsimp only
      rw [hnorm]
      have hcross1 : Vec3.cross ω' (R.mulVec x) = R.mulVec (Vec3.cross ω x) := by
        have hc : Vec3.cross ω' (R.mulVec x) =
            Vec3.smul R.det (Vec3.cross (R.mulVec ω) (R.mulVec x)) := by
          ext <;> simp [ω', Vec3.cross, Vec3.smul] <;> ring
        rw [hc, orthogonal_cross R hR ω x]
        ext <;> simp only [Vec3.smul] <;> rw [← mul_assoc, ← sq, hdet_sq, one_mul]
      have hcross2 : Vec3.cross ω' (Vec3.cross ω' (R.mulVec x)) =
          R.mulVec (Vec3.cross ω (Vec3.cross ω x)) := by
        rw [hcross1]
        have hc : Vec3.cross ω' (R.mulVec (Vec3.cross ω x)) =
            Vec3.smul R.det (Vec3.cross (R.mulVec ω) (R.mulVec (Vec3.cross ω x))) := by
          ext <;> simp [ω', Vec3.cross, Vec3.smul] <;> ring
        rw [hc, orthogonal_cross R hR ω (Vec3.cross ω x)]
        ext <;> simp only [Vec3.smul] <;> rw [← mul_assoc, ← sq, hdet_sq, one_mul]
      rw [hcross2, hcross1, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]

end BioProblems.Proofs.NeuralEulersRotationBindingEnergy
