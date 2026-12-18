import BioProblems.Statements.ProteinBackboneDiffusionSMC

/-!
# Formal Proofs for Diffusion Probabilistic Modeling of Protein Backbones in 3D (ProtDiff & SMCDiff)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites and all
5 verbatim-verified published mathematical errata for:

Brian L. Trippe, Jason Yim, Doug Tischer, David Baker, Tamara Broderick, Regina Barzilay &
Tommi Jaakkola (2022/2023),
*Diffusion probabilistic modeling of protein backbones in 3D for the motif-scaffolding problem*,
ICLR 2023 / arXiv:2206.04119.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ProteinBackboneDiffusionSMC

noncomputable section

open Matrix Finset

/-! ### Auxiliary Geometric, Matrix & Analytical Helpers -/

private lemma sqDist3_eq_dot (u v : Fin 3 → ℝ) :
    sqDist3 u v = (u - v) ⬝ᵥ (u - v) := by
  simp [sqDist3, dotProduct, sq]

private lemma sqDist3_translate (b u v : Fin 3 → ℝ) :
    sqDist3 (fun c => u c + b c) (fun c => v c + b c) = sqDist3 u v := by
  simp only [sqDist3]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma sqDist3_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : isOrthogonal3 Q)
    (u v : Fin 3 → ℝ) :
    sqDist3 (Q *ᵥ u) (Q *ᵥ v) = sqDist3 u v := by
  rw [sqDist3_eq_dot, sqDist3_eq_dot]
  have hsub : Q *ᵥ u - Q *ᵥ v = Q *ᵥ (u - v) := (Matrix.mulVec_sub Q u v).symm
  rw [hsub]
  set w : Fin 3 → ℝ := u - v
  have hdot : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ ((Qᵀ * Q) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    calc
      ∑ i : Fin 3, (∑ j : Fin 3, Q i j * w j) * (∑ k : Fin 3, Q i k * w k)
          = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, w j * (Q i j * Q i k * w k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, w j * (Q i j * Q i k * w k) :=
            Finset.sum_comm
      _ = ∑ j : Fin 3, w j * ∑ k : Fin 3, (∑ i : Fin 3, Q i j * Q i k) * w k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
  rw [hdot, hQ, Matrix.one_mulVec]

private lemma sqDist3_e3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : isOrthogonal3 Q)
    (b u v : Fin 3 → ℝ) :
    sqDist3 (fun c => (Q *ᵥ u) c + b c) (fun c => (Q *ᵥ v) c + b c) = sqDist3 u v := by
  rw [sqDist3_translate, sqDist3_orth hQ]

private lemma mulVec_add_const {Q : Matrix (Fin 3) (Fin 3) ℝ} (u v : Fin 3 → ℝ) (s : ℝ) :
    Q *ᵥ (fun c => u c + s * v c) = fun c => (Q *ᵥ u) c + s * (Q *ᵥ v) c := by
  have h1 : (fun c => u c + s * v c) = u + s • v := rfl
  rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

private lemma mulVec_sum {ι : Type*} (s : Finset ι) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (f : ι → Fin 3 → ℝ) (c : Fin 3) :
    (Q *ᵥ fun k => ∑ i ∈ s, f i k) c = ∑ i ∈ s, (Q *ᵥ f i) c := by
  simp only [Matrix.mulVec, dotProduct]
  calc
    ∑ j : Fin 3, Q c j * ∑ i ∈ s, f i j
        = ∑ j : Fin 3, ∑ i ∈ s, Q c j * f i j := by
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, ∑ j : Fin 3, Q c j * f i j := Finset.sum_comm

private lemma egclCoordStep_e3 {N D : ℕ} (layer : EGCLLayer N D)
    (a : Fin N → Fin N → Fin D → ℝ) (X : Backbone N) (h : Fin N → Fin D → ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : isOrthogonal3 Q) (b : Fin 3 → ℝ) :
    egclCoordStep layer a (translateBackbone b (rotateBackbone Q X)) h =
      translateBackbone b (rotateBackbone Q (egclCoordStep layer a X h)) := by
  funext n c
  simp only [egclCoordStep, translateBackbone, rotateBackbone]
  have hd : ∀ m : Fin N,
      sqDist3 (translateBackbone b (rotateBackbone Q X) n)
        (translateBackbone b (rotateBackbone Q X) m) = sqDist3 (X n) (X m) :=
    fun m => sqDist3_e3 hQ b (X n) (X m)
  have hterm :
      ∑ m ∈ Finset.univ.erase n,
        (((Q *ᵥ X n) c + b c - ((Q *ᵥ X m) c + b c)) /
          (Real.sqrt (sqDist3 (translateBackbone b (rotateBackbone Q X) n)
            (translateBackbone b (rotateBackbone Q X) m)) + layer.γ)) *
          layer.phiX (h n) (h m)
            (sqDist3 (translateBackbone b (rotateBackbone Q X) n)
              (translateBackbone b (rotateBackbone Q X) m)) (a n m) =
      ∑ m ∈ Finset.univ.erase n,
        (Q *ᵥ fun k =>
          ((X n k - X m k) / (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)) *
            layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)) c := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hd m]
    set s : ℝ := (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)⁻¹ *
        layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)
    have hsub : (Q *ᵥ X n) c + b c - ((Q *ᵥ X m) c + b c) = (Q *ᵥ (X n - X m)) c := by
      rw [Matrix.mulVec_sub]
      simp [Pi.sub_apply]
    have hmul :
        (Q *ᵥ fun k => ((X n k - X m k) / (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)) *
          layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)) c =
        s * (Q *ᵥ (X n - X m)) c := by
      have hf : (fun k => ((X n k - X m k) / (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)) *
          layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)) = s • (X n - X m) := by
        funext k
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s, div_eq_mul_inv]
        ring
      rw [hf, Matrix.mulVec_smul]
      rfl
    rw [hsub, hmul]
    simp only [s, div_eq_mul_inv]
    ring
  rw [hterm, ← mulVec_sum]
  have hadd :
      (Q *ᵥ egclCoordStep layer a X h n) c =
      (Q *ᵥ X n) c +
        (Q *ᵥ fun k => ∑ m ∈ Finset.univ.erase n,
          ((X n k - X m k) / (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)) *
            layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)) c := by
    have : egclCoordStep layer a X h n =
        X n + (fun k => ∑ m ∈ Finset.univ.erase n,
          ((X n k - X m k) / (Real.sqrt (sqDist3 (X n) (X m)) + layer.γ)) *
            layer.phiX (h n) (h m) (sqDist3 (X n) (X m)) (a n m)) := rfl
    rw [this, Matrix.mulVec_add]
    rfl
  rw [hadd]
  ring

private lemma egclFeatStep_e3 {N D : ℕ} (layer : EGCLLayer N D)
    (a : Fin N → Fin N → Fin D → ℝ) (X : Backbone N) (h : Fin N → Fin D → ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : isOrthogonal3 Q) (b : Fin 3 → ℝ) :
    egclFeatStep layer a (translateBackbone b (rotateBackbone Q X)) h =
      egclFeatStep layer a X h := by
  funext n d
  simp only [egclFeatStep]
  congr 1
  funext d'
  refine Finset.sum_congr rfl fun m _ => ?_
  have hd : sqDist3 (translateBackbone b (rotateBackbone Q X) n)
      (translateBackbone b (rotateBackbone Q X) m) = sqDist3 (X n) (X m) :=
    sqDist3_e3 hQ b (X n) (X m)
  rw [hd]

private lemma egnnForward_e3 {N D : ℕ} (a : Fin N → Fin N → Fin D → ℝ)
    (layers : List (EGCLLayer N D)) (X : Backbone N) (h : Fin N → Fin D → ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : isOrthogonal3 Q) (b : Fin 3 → ℝ) :
    (egnnForward a layers (translateBackbone b (rotateBackbone Q X)) h).1 =
      translateBackbone b (rotateBackbone Q (egnnForward a layers X h).1) ∧
    (egnnForward a layers (translateBackbone b (rotateBackbone Q X)) h).2 =
      (egnnForward a layers X h).2 := by
  induction layers generalizing X h with
  | nil =>
    exact ⟨rfl, rfl⟩
  | cons layer rest ih =>
    simp only [egnnForward]
    rw [egclCoordStep_e3 layer a X h hQ b, egclFeatStep_e3 layer a X h hQ b]
    exact ih (egclCoordStep layer a X h) (egclFeatStep layer a X h)

private lemma signedHelixMatrix_mul (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (x₀ x₁ x₂ x₃ : Fin 3 → ℝ) :
    signedHelixMatrix (Q *ᵥ x₀) (Q *ᵥ x₁) (Q *ᵥ x₂) (Q *ᵥ x₃) =
      Q * signedHelixMatrix x₀ x₁ x₂ x₃ := by
  ext c k
  fin_cases k
  · simp [signedHelixMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [signedHelixMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [signedHelixMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-! ### Suite 1: Zero-CoM Projection, ProtDiff EGNN `E(3)`-Equivariance & CoM Drift -/

/-- **Suite 1 (`Sec. 3`, `Eq. 1`, `App. C`)**:
    Complete formal characterization of the zero-center-of-mass (zero-CoM) subspace projection,
    multi-layer ProtDiff EGCL/EGNN `E(3)`-equivariance, `O(3)`-equivariance and translation
    invariance of the ProtDiff noise head `eps_theta(X, t) = EGNN[X, h(t)] - X`, reverse-mean
    CoM scaling drift `(1 / sqrt(1 - beta)) b != b`, and zero-CoM subspace preservation. -/
theorem solution_zero_com_and_egnn_equivariance
    {N D : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → Fin D → ℝ) (layers : List (EGCLLayer N D))
    (h : Fin N → Fin D → ℝ) (X : Backbone N)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : isOrthogonal3 Q) (b : Fin 3 → ℝ)
    (β αBar : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    -- (1) Zero-CoM projection invariants
    isZeroCoM (projectZeroCoM X) ∧
    projectZeroCoM (projectZeroCoM X) = projectZeroCoM X ∧
    projectZeroCoM (translateBackbone b X) = projectZeroCoM X ∧
    projectZeroCoM (rotateBackbone Q X) = rotateBackbone Q (projectZeroCoM X) ∧
    (∀ n m : Fin N, sqDist3 (projectZeroCoM X n) (projectZeroCoM X m) = sqDist3 (X n) (X m)) ∧
    -- (2) Multi-layer ProtDiff EGNN E(3)-equivariance (coords) & E(3)-invariance (features)
    (egnnForward a layers (translateBackbone b (rotateBackbone Q X)) h).1 =
      translateBackbone b (rotateBackbone Q (egnnForward a layers X h).1) ∧
    (egnnForward a layers (translateBackbone b (rotateBackbone Q X)) h).2 =
      (egnnForward a layers X h).2 ∧
    -- (3) ProtDiff noise head Eq. (1): O(3)-equivariant AND translation-invariant
    protDiffNoise a layers h (translateBackbone b (rotateBackbone Q X)) =
      rotateBackbone Q (protDiffNoise a layers h X) ∧
    -- (4) DDPM reverse mean: O(3)-equivariant, CoM translation drift > 1, zero-CoM preserving
    reverseMean β αBar (protDiffNoise a layers h) (rotateBackbone Q X) =
      rotateBackbone Q (reverseMean β αBar (protDiffNoise a layers h) X) ∧
    reverseMean β αBar (protDiffNoise a layers h) (translateBackbone b X) =
      translateBackbone (fun c => (Real.sqrt (1 - β))⁻¹ * b c)
        (reverseMean β αBar (protDiffNoise a layers h) X) ∧
    1 < (Real.sqrt (1 - β))⁻¹ ∧
    (∀ epsNet : Backbone N → Backbone N,
      isZeroCoM X → isZeroCoM (epsNet X) → isZeroCoM (reverseMean β αBar epsNet X)) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hZero : isZeroCoM (projectZeroCoM X) := by
    intro c
    simp only [projectZeroCoM, centerOfMass, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNr]
    ring
  have hIdem : projectZeroCoM (projectZeroCoM X) = projectZeroCoM X := by
    funext n c
    simp only [projectZeroCoM, centerOfMass]
    have hc : ∑ m : Fin N, (X m c - (N : ℝ)⁻¹ * ∑ k : Fin N, X k c) = 0 := hZero c
    rw [hc]
    ring
  have hTrans : projectZeroCoM (translateBackbone b X) = projectZeroCoM X := by
    funext n c
    simp only [projectZeroCoM, centerOfMass, translateBackbone, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNr]
    ring
  have hRot : projectZeroCoM (rotateBackbone Q X) = rotateBackbone Q (projectZeroCoM X) := by
    funext n c
    simp only [projectZeroCoM, centerOfMass, rotateBackbone]
    have hsum : ∑ m : Fin N, (Q *ᵥ X m) c = (Q *ᵥ fun k => ∑ m : Fin N, X m k) c :=
      (mulVec_sum Finset.univ Q X c).symm
    rw [hsum]
    have h1 : projectZeroCoM X n =
        X n + (-(N : ℝ)⁻¹) • (fun k => ∑ m : Fin N, X m k) := by
      funext k
      simp [projectZeroCoM, centerOfMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hDist : ∀ n m : Fin N,
      sqDist3 (projectZeroCoM X n) (projectZeroCoM X m) = sqDist3 (X n) (X m) := by
    intro n m
    simp only [sqDist3, projectZeroCoM]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hEGNN := egnnForward_e3 a layers X h hQ b
  have hNoise : protDiffNoise a layers h (translateBackbone b (rotateBackbone Q X)) =
      rotateBackbone Q (protDiffNoise a layers h X) := by
    funext n c
    simp only [protDiffNoise]
    rw [hEGNN.1]
    simp only [translateBackbone, rotateBackbone]
    have hsub : (Q *ᵥ protDiffNoise a layers h X n) c =
        (Q *ᵥ (egnnForward a layers X h).1 n) c - (Q *ᵥ X n) c := by
      have : protDiffNoise a layers h X n = (egnnForward a layers X h).1 n - X n := rfl
      rw [this, Matrix.mulVec_sub]
      rfl
    rw [hsub]
    ring
  have hNoiseRot : protDiffNoise a layers h (rotateBackbone Q X) =
      rotateBackbone Q (protDiffNoise a layers h X) := by
    have h0 := egnnForward_e3 a layers X h hQ 0
    have htb : translateBackbone (0 : Fin 3 → ℝ) (rotateBackbone Q X) = rotateBackbone Q X := by
      funext n c; simp [translateBackbone]
    funext n c
    simp only [protDiffNoise]
    rw [← htb, h0.1]
    simp only [translateBackbone, rotateBackbone, Pi.zero_apply, add_zero]
    have hsub : (Q *ᵥ protDiffNoise a layers h X n) c =
        (Q *ᵥ (egnnForward a layers X h).1 n) c - (Q *ᵥ X n) c := by
      have : protDiffNoise a layers h X n = (egnnForward a layers X h).1 n - X n := rfl
      rw [this, Matrix.mulVec_sub]
      rfl
    rw [hsub]
  have hNoiseTrans : protDiffNoise a layers h (translateBackbone b X) =
      protDiffNoise a layers h X := by
    have hI : isOrthogonal3 (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp [isOrthogonal3]
    have h0 := (egnnForward_e3 a layers X h hI b).1
    have hrb : rotateBackbone (1 : Matrix (Fin 3) (Fin 3) ℝ) X = X := by
      funext n c; simp [rotateBackbone]
    rw [hrb] at h0
    funext n c
    simp only [protDiffNoise]
    rw [h0]
    simp only [translateBackbone, rotateBackbone, Matrix.one_mulVec]
    ring
  have hRevRot : reverseMean β αBar (protDiffNoise a layers h) (rotateBackbone Q X) =
      rotateBackbone Q (reverseMean β αBar (protDiffNoise a layers h) X) := by
    funext n c
    simp only [reverseMean]
    rw [hNoiseRot]
    simp only [rotateBackbone]
    set s1 : ℝ := (Real.sqrt (1 - β))⁻¹
    set s2 : ℝ := -(s1 * (β / Real.sqrt (1 - αBar)))
    have hlin : reverseMean β αBar (protDiffNoise a layers h) X n =
        s1 • X n + s2 • protDiffNoise a layers h X n := by
      funext k
      simp only [reverseMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s1, s2]
      ring
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s1, s2]
    ring
  have hRevTrans : reverseMean β αBar (protDiffNoise a layers h) (translateBackbone b X) =
      translateBackbone (fun c => (Real.sqrt (1 - β))⁻¹ * b c)
        (reverseMean β αBar (protDiffNoise a layers h) X) := by
    funext n c
    simp only [reverseMean, translateBackbone]
    rw [hNoiseTrans]
    ring
  have hAmp : 1 < (Real.sqrt (1 - β))⁻¹ := by
    have hpos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr (by linarith)
    have hlt : Real.sqrt (1 - β) < 1 := calc
      Real.sqrt (1 - β) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
    exact one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
  have hRevZero : ∀ epsNet : Backbone N → Backbone N,
      isZeroCoM X → isZeroCoM (epsNet X) → isZeroCoM (reverseMean β αBar epsNet X) := by
    intro epsNet hX hE c
    simp only [reverseMean, ← Finset.mul_sum, Finset.sum_sub_distrib, hX c, hE c]
    ring
  exact ⟨hZero, hIdem, hTrans, hRot, hDist, hEGNN.1, hEGNN.2, hNoise,
    hRevRot, hRevTrans, hAmp, hRevZero⟩

/-! ### Suite 2: Reflection Symmetry of ProtDiff & 4-Atom `C_alpha` Helix Chirality -/

/-- **Suite 2 (`Sec. 6`, `App. E`, `App. G`)**:
    Proves that every orthogonal transformation `Q in O(3)` has `det Q = 1` or `-1` and leaves
    isotropic Gaussian reverse transitions strictly invariant (including reflections `det Q = -1`),
    whereas the 4-atom `C_alpha` tetrahedral chirality volume transforms as a pseudoscalar
    `det(Q) * signedHelixVolume`. Exhibited on the concrete 4-residue `alpha`-helix `helixRight4`
    (`3.84 A` spacing, volume `+3/80`) and its mirror `helixLeft4` (volume `-3/80`), proving why
    ProtDiff assigns identical density to invalid left-handed helices. -/
theorem solution_reflection_symmetry_and_helix_chirality :
    -- (1) Orthogonal determinant dichotomy and isotropic Gaussian O(3)-invariance
    (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, isOrthogonal3 Q → Q.det = 1 ∨ Q.det = -1) ∧
    (∀ {N : ℕ} (σsq : ℝ) (μ : Backbone N → Backbone N)
      (Q : Matrix (Fin 3) (Fin 3) ℝ), isOrthogonal3 Q →
      (∀ X, μ (rotateBackbone Q X) = rotateBackbone Q (μ X)) →
      ∀ X Y : Backbone N,
        isoGaussUnnorm σsq (rotateBackbone Q Y) (μ (rotateBackbone Q X)) =
          isoGaussUnnorm σsq Y (μ X)) ∧
    -- (2) Pseudoscalar chirality law: SO(3)-invariant, reflection-reversing
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (x₀ x₁ x₂ x₃ : Fin 3 → ℝ),
      signedHelixVolume (Q *ᵥ x₀) (Q *ᵥ x₁) (Q *ᵥ x₂) (Q *ᵥ x₃) =
        Q.det * signedHelixVolume x₀ x₁ x₂ x₃) ∧
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ), isProperRotation3 Q →
      ∀ x₀ x₁ x₂ x₃ : Fin 3 → ℝ,
        signedHelixVolume (Q *ᵥ x₀) (Q *ᵥ x₁) (Q *ᵥ x₂) (Q *ᵥ x₃) =
          signedHelixVolume x₀ x₁ x₂ x₃) ∧
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ), isReflection3 Q →
      ∀ x₀ x₁ x₂ x₃ : Fin 3 → ℝ,
        signedHelixVolume (Q *ᵥ x₀) (Q *ᵥ x₁) (Q *ᵥ x₂) (Q *ᵥ x₃) =
          -signedHelixVolume x₀ x₁ x₂ x₃) ∧
    -- (3) Concrete 4-residue alpha-helix witness vs reflected left-handed twin
    sqDist3 (helixRight4 0) (helixRight4 1) = 59 / 400 ∧
    sqDist3 (helixRight4 1) (helixRight4 2) = 59 / 400 ∧
    sqDist3 (helixRight4 2) (helixRight4 3) = 59 / 400 ∧
    (∀ i j : Fin 4, sqDist3 (helixLeft4 i) (helixLeft4 j) = sqDist3 (helixRight4 i) (helixRight4 j)) ∧
    signedHelixVolume (helixRight4 0) (helixRight4 1) (helixRight4 2) (helixRight4 3) = 3 / 80 ∧
    signedHelixVolume (helixLeft4 0) (helixLeft4 1) (helixLeft4 2) (helixLeft4 3) = -(3 / 80) ∧
    -- (4) Exact reflection-blindness of ProtDiff reverse Gaussian likelihood on helixRight4 vs helixLeft4
    (∀ {D : ℕ} (a : Fin 4 → Fin 4 → Fin D → ℝ) (layers : List (EGCLLayer 4 D))
      (h : Fin 4 → Fin D → ℝ) (β αBar σsq : ℝ) (Y : Backbone 4),
      0 < β → β < 1 →
      isoGaussUnnorm σsq (rotateBackbone reflectZ Y)
        (reverseMean β αBar (protDiffNoise a layers h) helixLeft4) =
      isoGaussUnnorm σsq Y
        (reverseMean β αBar (protDiffNoise a layers h) helixRight4)) := by
  have hDet : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, isOrthogonal3 Q → Q.det = 1 ∨ Q.det = -1 := by
    intro Q hQ
    have h1 : (Qᵀ * Q).det = 1 := by rw [hQ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    have hsq : (Q.det - 1) * (Q.det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hGauss : ∀ {N : ℕ} (σsq : ℝ) (μ : Backbone N → Backbone N)
      (Q : Matrix (Fin 3) (Fin 3) ℝ), isOrthogonal3 Q →
      (∀ X, μ (rotateBackbone Q X) = rotateBackbone Q (μ X)) →
      ∀ X Y : Backbone N,
        isoGaussUnnorm σsq (rotateBackbone Q Y) (μ (rotateBackbone Q X)) =
          isoGaussUnnorm σsq Y (μ X) := by
    intro N σsq μ Q hQ hμ X Y
    simp only [isoGaussUnnorm]
    rw [hμ X]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    exact sqDist3_orth hQ (Y n) (μ X n)
  have hVol : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (x₀ x₁ x₂ x₃ : Fin 3 → ℝ),
      signedHelixVolume (Q *ᵥ x₀) (Q *ᵥ x₁) (Q *ᵥ x₂) (Q *ᵥ x₃) =
        Q.det * signedHelixVolume x₀ x₁ x₂ x₃ := by
    intro Q x₀ x₁ x₂ x₃
    simp only [signedHelixVolume, signedHelixMatrix_mul, Matrix.det_mul]
  have hReflZ : isReflection3 reflectZ := nonvacuous.2.1
  refine ⟨hDet, hGauss, hVol, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ x₀ x₁ x₂ x₃
    rw [hVol, hQ.2, one_mul]
  · intro Q hQ x₀ x₁ x₂ x₃
    rw [hVol, hQ.2, neg_one_mul]
  · simp [sqDist3, helixRight4, Fin.sum_univ_three]; norm_num
  · simp [sqDist3, helixRight4, Fin.sum_univ_three]; norm_num
  · simp [sqDist3, helixRight4, Fin.sum_univ_three]; norm_num
  · intro i j
    exact sqDist3_orth hReflZ.1 (helixRight4 i) (helixRight4 j)
  · exact nonvacuous.2.2.1
  · have h := hVol reflectZ (helixRight4 0) (helixRight4 1) (helixRight4 2) (helixRight4 3)
    rw [hReflZ.2, nonvacuous.2.2.1] at h
    simpa [helixLeft4, rotateBackbone] using h
  · intro D a layers h β αBar σsq Y hβ0 hβ1
    refine hGauss σsq (reverseMean β αBar (protDiffNoise a layers h)) reflectZ hReflZ.1 ?_
      helixRight4 Y
    intro X
    exact (solution_zero_com_and_egnn_equivariance (by decide : 0 < 4) a layers h X
      reflectZ hReflZ.1 0 β αBar hβ0 hβ1).2.2.2.2.2.2.2.2.1

/-! ### Suite 3: Variance-Preserving DDPM Schedule, Exact Posterior, ELBO & Verbatim Erratum 1 -/

/-- **Suite 3 (`Sec. 2.2`, `preliminaries.tex` L38-48, `unconditional_sampling.tex` L39)**:
    Establishes the variance-preserving forward DDPM schedule recursion and unit-variance marginal,
    exact Gaussian forward-reverse posterior `q(x^(t-1) | x^(t), x^(0))`, exact algebraic
    equivalence with `eps`-prediction (`preliminaries.tex` L44) and ELBO KL = weighted MSE
    (`preliminaries.tex` L48), unit-variance latent noise interpolation, and **Verbatim Erratum 1**
    (`preliminaries.tex` L45 prints `prod_{s=1}^t alpha^(t)` with bound index `t` instead of `s`). -/
theorem solution_vp_ddpm_posterior_elbo_and_erratum1 :
    -- (1) True VP-DDPM schedule properties & forward variance preservation
    (∀ (β : ℕ → ℝ), (∀ s, 0 < β s ∧ β s < 1) →
      (∀ t, 0 < alphaBarTrue β t ∧ alphaBarTrue β t ≤ 1) ∧
      (∀ t, alphaBarTrue β (t + 1) = (1 - β t) * alphaBarTrue β t) ∧
      (∀ t, alphaBarTrue β (t + 1) < alphaBarTrue β t) ∧
      (∀ t, (1 - β t) * (1 - alphaBarTrue β t) + β t = 1 - alphaBarTrue β (t + 1))) ∧
    -- (2) Exact closed-form Gaussian reverse posterior & noise-prediction / ELBO equivalence
    (∀ (β_t αBar_prev αBar_t x0 xt eps epsHat σsq : ℝ),
      0 < β_t → β_t < 1 → 0 < αBar_prev → αBar_prev < 1 →
      αBar_t = (1 - β_t) * αBar_prev →
      0 < σsq →
      xt = Real.sqrt αBar_t * x0 + Real.sqrt (1 - αBar_t) * eps →
      (1 - β_t) / β_t + (1 - αBar_prev)⁻¹ = (posteriorVar β_t αBar_prev αBar_t)⁻¹ ∧
      0 < posteriorVar β_t αBar_prev αBar_t ∧
      posteriorVar β_t αBar_prev αBar_t < β_t ∧
      posteriorMean β_t αBar_prev αBar_t x0 xt = reverseMean1D β_t αBar_t xt eps ∧
      gaussKL (posteriorMean β_t αBar_prev αBar_t x0 xt) σsq
        (reverseMean1D β_t αBar_t xt epsHat) σsq =
        (β_t ^ 2 / (2 * σsq * (1 - β_t) * (1 - αBar_t))) * (eps - epsHat) ^ 2) ∧
    -- (3) Latent noise interpolation variance preservation (Sec. 5.3)
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → (Real.sqrt α) ^ 2 + (Real.sqrt (1 - α)) ^ 2 = 1) ∧
    -- (4) Verbatim Erratum 1 (preliminaries.tex L45): strict underestimation for increasing schedules
    (∀ (β : ℕ → ℝ), (∀ s, 0 < β s ∧ β s < 1) → (∀ s₁ s₂, s₁ < s₂ → β s₁ < β s₂) →
      ∀ t : ℕ, 2 ≤ t → alphaBarVerbatim β t < alphaBarTrue β t) ∧
    -- Concrete 2-step Erratum 1 witness: verbatim 1/4 < true 3/8 (33.3% relative error)
    alphaBarTrue scheduleTwoStep 2 = 3 / 8 ∧
    alphaBarVerbatim scheduleTwoStep 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    have hstep : ∀ s, 0 < alphaStep β s ∧ alphaStep β s < 1 := fun s =>
      ⟨by unfold alphaStep; linarith [(hβ s).2], by unfold alphaStep; linarith [(hβ s).1]⟩
    have hbounds : ∀ t, 0 < alphaBarTrue β t ∧ alphaBarTrue β t ≤ 1 := by
      intro t
      induction t with
      | zero => simp [alphaBarTrue]
      | succ k ih =>
        rw [alphaBarTrue, Finset.prod_range_succ, ← alphaBarTrue]
        exact ⟨mul_pos ih.1 (hstep k).1,
          mul_le_one₀ ih.2 (le_of_lt (hstep k).1) (le_of_lt (hstep k).2)⟩
    have hrec : ∀ t, alphaBarTrue β (t + 1) = (1 - β t) * alphaBarTrue β t := by
      intro t
      rw [alphaBarTrue, Finset.prod_range_succ, ← alphaBarTrue, alphaStep]
      ring
    have hdec : ∀ t, alphaBarTrue β (t + 1) < alphaBarTrue β t := by
      intro t
      rw [hrec t]
      nlinarith [(hβ t).1, (hbounds t).1]
    have hvar : ∀ t, (1 - β t) * (1 - alphaBarTrue β t) + β t = 1 - alphaBarTrue β (t + 1) := by
      intro t
      rw [hrec t]
      ring
    exact ⟨hbounds, hrec, hdec, hvar⟩
  · intro β_t αBar_prev αBar_t x0 xt eps epsHat σsq hβ0 hβ1 hα0 hα1 hαt hσ hxt
    have h1mβ : 0 < 1 - β_t := by linarith
    have h1mαp : 0 < 1 - αBar_prev := by linarith
    have hαt_pos : 0 < αBar_t := by rw [hαt]; positivity
    have hαt_lt1 : αBar_t < 1 := by rw [hαt]; nlinarith
    have h1mαt : 0 < 1 - αBar_t := by linarith
    have hprec : (1 - β_t) / β_t + (1 - αBar_prev)⁻¹ = (posteriorVar β_t αBar_prev αBar_t)⁻¹ := by
      simp only [posteriorVar]
      have hβne : β_t ≠ 0 := ne_of_gt hβ0
      have h1pne : 1 - αBar_prev ≠ 0 := ne_of_gt h1mαp
      have h1tne : 1 - αBar_t ≠ 0 := ne_of_gt h1mαt
      field_simp [hβne, h1pne, h1tne]
      rw [hαt]
      ring
    have hpv_pos : 0 < posteriorVar β_t αBar_prev αBar_t := by
      unfold posteriorVar; positivity
    have hpv_lt : posteriorVar β_t αBar_prev αBar_t < β_t := by
      unfold posteriorVar
      rw [div_lt_iff₀ h1mαt]
      rw [hαt]
      nlinarith [mul_pos hβ0 hα0]
    have hmean : posteriorMean β_t αBar_prev αBar_t x0 xt = reverseMean1D β_t αBar_t xt eps := by
      simp only [posteriorMean, reverseMean1D]
      have hsβ : 0 < Real.sqrt (1 - β_t) := Real.sqrt_pos.mpr h1mβ
      have hs1αt : 0 < Real.sqrt (1 - αBar_t) := Real.sqrt_pos.mpr h1mαt
      have hsαt : Real.sqrt αBar_t = Real.sqrt (1 - β_t) * Real.sqrt αBar_prev := by
        rw [hαt, Real.sqrt_mul (le_of_lt h1mβ)]
      have hsqβ : Real.sqrt (1 - β_t) ^ 2 = 1 - β_t := Real.sq_sqrt (le_of_lt h1mβ)
      have hsq1αt : Real.sqrt (1 - αBar_t) ^ 2 = 1 - αBar_t := Real.sq_sqrt (le_of_lt h1mαt)
      have hcbβ : Real.sqrt (1 - β_t) ^ 3 = (1 - β_t) * Real.sqrt (1 - β_t) := by
        rw [pow_succ, hsqβ]
      rw [hxt, hsαt]
      field_simp [ne_of_gt hsβ, ne_of_gt hs1αt, ne_of_gt h1mαt]
      ring_nf
      rw [hcbβ, hsqβ, hsq1αt, hαt]
      ring
    have helbo : gaussKL (posteriorMean β_t αBar_prev αBar_t x0 xt) σsq
        (reverseMean1D β_t αBar_t xt epsHat) σsq =
        (β_t ^ 2 / (2 * σsq * (1 - β_t) * (1 - αBar_t))) * (eps - epsHat) ^ 2 := by
      rw [hmean]
      simp only [gaussKL, reverseMean1D]
      have hσne : σsq ≠ 0 := ne_of_gt hσ
      rw [div_self hσne, Real.log_one]
      have hsβ : 0 < Real.sqrt (1 - β_t) := Real.sqrt_pos.mpr h1mβ
      have hs1αt : 0 < Real.sqrt (1 - αBar_t) := Real.sqrt_pos.mpr h1mαt
      have hsqβ : Real.sqrt (1 - β_t) ^ 2 = 1 - β_t := Real.sq_sqrt (le_of_lt h1mβ)
      have hsq1αt : Real.sqrt (1 - αBar_t) ^ 2 = 1 - αBar_t := Real.sq_sqrt (le_of_lt h1mαt)
      field_simp [hσne, ne_of_gt hsβ, ne_of_gt hs1αt, ne_of_gt h1mβ, ne_of_gt h1mαt]
      rw [show (Real.sqrt (1 - β_t)) ^ 2 = 1 - β_t from hsqβ,
          show (Real.sqrt (1 - αBar_t)) ^ 2 = 1 - αBar_t from hsq1αt]
      ring
    exact ⟨hprec, hpv_pos, hpv_lt, hmean, helbo⟩
  · intro α hα0 hα1
    rw [Real.sq_sqrt hα0, Real.sq_sqrt (by linarith)]
    ring
  · intro β hβ hinc t ht
    unfold alphaBarVerbatim alphaBarTrue
    have h0mem : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range t) (fun _ => alphaStep β (t - 1)) h0mem,
        ← Finset.mul_prod_erase (Finset.range t) (fun s => alphaStep β s) h0mem]
    have hfirst_lt : alphaStep β (t - 1) < alphaStep β 0 := by
      unfold alphaStep; linarith [hinc 0 (t - 1) (by omega)]
    have hfirst_pos : 0 < alphaStep β (t - 1) := by
      unfold alphaStep; linarith [(hβ (t - 1)).2]
    have hrest_pos : 0 < ∏ s ∈ (Finset.range t).erase 0, alphaStep β (t - 1) :=
      Finset.prod_pos fun _ _ => hfirst_pos
    have hrest_le :
        ∏ s ∈ (Finset.range t).erase 0, alphaStep β (t - 1) ≤
          ∏ s ∈ (Finset.range t).erase 0, alphaStep β s := by
      refine Finset.prod_le_prod (fun _ _ => le_of_lt hfirst_pos) ?_
      intro s hs
      have hst : s ≤ t - 1 := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hs)
        omega
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      · unfold alphaStep; linarith [hinc s (t - 1) hlt]
    calc
      alphaStep β (t - 1) * ∏ s ∈ (Finset.range t).erase 0, alphaStep β (t - 1)
          < alphaStep β 0 * ∏ s ∈ (Finset.range t).erase 0, alphaStep β (t - 1) :=
            mul_lt_mul_of_pos_right hfirst_lt hrest_pos
      _ ≤ alphaStep β 0 * ∏ s ∈ (Finset.range t).erase 0, alphaStep β s :=
            mul_le_mul_of_nonneg_left hrest_le (le_of_lt (lt_trans hfirst_pos hfirst_lt))
  · simp [alphaBarTrue, alphaStep, scheduleTwoStep, Finset.prod_range_succ]
    norm_num
  · simp [alphaBarVerbatim, alphaStep, scheduleTwoStep]
    norm_num

/-! ### Suite 4: Replacement Method KL Error, Lemma 1 / Corollary 1 & Verbatim Errata 2 and 3 -/

private lemma log_lt_sub_one_of_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    Real.log x < x - 1 := by
  have hle := Real.log_le_sub_one_of_pos hx
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hexp : Real.exp (Real.log x) = Real.exp (x - 1) := congrArg Real.exp heq
  rw [Real.exp_log hx] at hexp
  have hstrict : x < Real.exp (x - 1) := by
    have := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    linarith
  linarith

private lemma neg_log_sub_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < -(Real.log (1 - u) + u) := by
  have h1mu : 0 < 1 - u := by linarith
  have hne : 1 - u ≠ 1 := by linarith
  have hlt := log_lt_sub_one_of_ne_one h1mu hne
  linarith

private lemma gaussKL_nonneg {μ₁ v₁ μ₂ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 ≤ gaussKL μ₁ v₁ μ₂ v₂ := by
  unfold gaussKL
  have hlog : Real.log (v₁ / v₂) ≤ v₁ / v₂ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv₁ hv₂)
  have hinv : Real.log (v₂ / v₁) = -Real.log (v₁ / v₂) := by
    rw [Real.log_div (ne_of_gt hv₂) (ne_of_gt hv₁), Real.log_div (ne_of_gt hv₁) (ne_of_gt hv₂)]
    ring
  rw [hinv]
  have hsq : 0 ≤ (μ₁ - μ₂) ^ 2 / v₂ := by positivity
  have hsplit : (v₁ + (μ₁ - μ₂) ^ 2) / v₂ = v₁ / v₂ + (μ₁ - μ₂) ^ 2 / v₂ := add_div _ _ _
  rw [hsplit]
  linarith

private lemma gaussKL_eq_zero_iff {μ₁ v₁ μ₂ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    gaussKL μ₁ v₁ μ₂ v₂ = 0 ↔ μ₁ = μ₂ ∧ v₁ = v₂ := by
  constructor
  · intro h0
    unfold gaussKL at h0
    have hinv : Real.log (v₂ / v₁) = -Real.log (v₁ / v₂) := by
      rw [Real.log_div (ne_of_gt hv₂) (ne_of_gt hv₁), Real.log_div (ne_of_gt hv₁) (ne_of_gt hv₂)]
      ring
    rw [hinv] at h0
    have hsplit : (v₁ + (μ₁ - μ₂) ^ 2) / v₂ = v₁ / v₂ + (μ₁ - μ₂) ^ 2 / v₂ := add_div _ _ _
    rw [hsplit] at h0
    have hlog : Real.log (v₁ / v₂) ≤ v₁ / v₂ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hv₁ hv₂)
    have hsq : 0 ≤ (μ₁ - μ₂) ^ 2 / v₂ := by positivity
    have hv_eq : v₁ = v₂ := by
      by_contra hne
      have hne1 : v₁ / v₂ ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq (ne_of_gt hv₂)).mp h1)
      have hlt := log_lt_sub_one_of_ne_one (div_pos hv₁ hv₂) hne1
      linarith
    have hμ_eq : μ₁ = μ₂ := by
      rw [hv_eq, div_self (ne_of_gt hv₂), Real.log_one] at h0
      have hsq0 : (μ₁ - μ₂) ^ 2 = 0 := by
        have : (μ₁ - μ₂) ^ 2 / v₂ = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hv₂)
      linarith [sq_eq_zero_iff.mp hsq0]
    exact ⟨hμ_eq, hv_eq⟩
  · rintro ⟨rfl, rfl⟩
    unfold gaussKL
    rw [div_self (ne_of_gt hv₁), Real.log_one]
    field_simp [ne_of_gt hv₁]
    ring

private lemma gaussKL_zero_antitone {v₁ v₁' v₂ : ℝ}
    (hv₁ : 0 < v₁) (hle : v₁ ≤ v₁') (hv₂ : v₁' ≤ v₂) :
    gaussKL 0 v₁' 0 v₂ ≤ gaussKL 0 v₁ 0 v₂ := by
  have hv₁' : 0 < v₁' := lt_of_lt_of_le hv₁ hle
  have hv₂pos : 0 < v₂ := lt_of_lt_of_le hv₁' hv₂
  unfold gaussKL
  have hlog : Real.log (v₁ / v₁') ≤ v₁ / v₁' - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv₁ hv₁')
  have hdiff : Real.log (v₂ / v₁) - Real.log (v₂ / v₁') = -Real.log (v₁ / v₁') := by
    rw [Real.log_div (ne_of_gt hv₂pos) (ne_of_gt hv₁),
        Real.log_div (ne_of_gt hv₂pos) (ne_of_gt hv₁'),
        Real.log_div (ne_of_gt hv₁) (ne_of_gt hv₁')]
    ring
  have hfrac : (v₁' - v₁) / v₂ ≤ (v₁' - v₁) / v₁' := by
    exact div_le_div_of_nonneg_left (by linarith) hv₁' hv₂
  have hrew : 1 - v₁ / v₁' = (v₁' - v₁) / v₁' := by
    field_simp [ne_of_gt hv₁']
  have hrew2 : (v₁' + (0 - 0) ^ 2) / v₂ - (v₁ + (0 - 0) ^ 2) / v₂ = (v₁' - v₁) / v₂ := by
    ring
  linarith

/-- **Suite 4 (`App. D.1`, `smc_appendix.tex` L94-144, `KL_bound_proposition.tex` L1-178)**:
    Proves 1D Gaussian KL Gibbs nonnegativity and variance monotonicity, **Lemma 1**
    (`lemma:variances_and_bound`), **Corollary 1** (`corollary:diverging_error`),
    **Verbatim Erratum 2** (strictly positive omitted terminal `t = T` boundary KL term in
    `prop:KL_div` / `KL_bound_proposition.tex` L42-56), and **Verbatim Erratum 3** (dropped
    `x_M^(t+1)` conditioning in Corollary 1 inflates EKL strictly and reverses small-noise
    monotonicity as `alphaBar_t -> 1`, yet Corollary 1's lower bound remains valid for the true
    `prop:KL_div` summand via an exact 4-term positivity decomposition). -/
theorem solution_replacement_kl_bound_and_errata2_3 :
    -- (1) Gaussian KL Gibbs inequality, mean-dropping, and variance monotonicity
    (∀ μ₁ v₁ μ₂ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      0 ≤ gaussKL μ₁ v₁ μ₂ v₂ ∧
      (gaussKL μ₁ v₁ μ₂ v₂ = 0 ↔ μ₁ = μ₂ ∧ v₁ = v₂) ∧
      gaussKL 0 v₁ 0 v₂ ≤ gaussKL μ₁ v₁ μ₂ v₂) ∧
    (∀ v₁ v₁' v₂ : ℝ, 0 < v₁ → v₁ ≤ v₁' → v₁' ≤ v₂ →
      gaussKL 0 v₁' 0 v₂ ≤ gaussKL 0 v₁ 0 v₂) ∧
    -- (2) Lemma 1 & Corollary 1 exact identities and bounds
    (∀ α β ρ : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ρ ^ 2 → ρ ^ 2 ≤ 1 →
      condVarGivenXSt1M0 α β ρ =
        β * (1 - α * ρ ^ 2) +
          (1 - β) * (1 - α * ρ ^ 2) * (1 - (1 - α * ρ ^ 2) / (1 - α * ρ ^ 2 + β * α * ρ ^ 2)) ∧
      0 < condVarGivenXSt1M0 α β ρ ∧
      condVarGivenXSt1M0 α β ρ ≤ lemma1UpperVar α β ρ ∧
      lemma1UpperVar α β ρ < β ∧
      0 < cor1LowerBound α β ρ ∧
      cor1LowerBound α β ρ ≤ gaussKL 0 (condVarGivenXSt1M0 α β ρ) 0 β ∧
      gaussKL 0 (condVarGivenXSt1M0 α β ρ) 0 β < cor1ExactEKL α β ρ) ∧
    -- (3) Verbatim Erratum 2: dropped t = T boundary KL in prop:KL_div is strictly positive for ALL xM
    (∀ αBarT ρ xM : ℝ, 0 < αBarT → αBarT < 1 → 0 < ρ ^ 2 → ρ ^ 2 ≤ 1 →
      terminalBoundaryKL αBarT ρ xM =
        (1 / 2 : ℝ) * (αBarT * ρ ^ 2 * (xM ^ 2 - 1) - Real.log (1 - αBarT * ρ ^ 2)) ∧
      0 < terminalBoundaryKL αBarT ρ xM ∧
      0 < expectedTerminalBoundaryKL αBarT ρ) ∧
    -- (4) Verbatim Erratum 3: Corollary 1 drops x_M^(t+1), strictly inflating EKL & reversing monotonicity
    (∀ α β ρ : ℝ, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ρ ^ 2 → ρ ^ 2 ≤ 1 →
      condVarGivenFullXt1 α β ρ < β ∧
      cor1ExactEKL α β ρ - prop1TrueSummandEKL α β ρ =
        (1 / 2 : ℝ) * Real.log ((1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) / (1 - (1 - β) * α ^ 2 * ρ ^ 2)) ∧
      prop1TrueSummandEKL α β ρ < cor1ExactEKL α β ρ ∧
      cor1LowerBound α β ρ ≤ prop1TrueSummandEKL α β ρ) ∧
    -- Non-monotonicity counterexample to smc_appendix.tex L143 (true error drops >10x as alpha -> 1)
    10 * prop1TrueSummandEKL (999 / 1000) (1 / 100) (1 / 2) <
      prop1TrueSummandEKL (1 / 2) (1 / 100) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ₁ v₁ μ₂ v₂ hv₁ hv₂
    refine ⟨gaussKL_nonneg hv₁ hv₂, gaussKL_eq_zero_iff hv₁ hv₂, ?_⟩
    unfold gaussKL
    have hsq : 0 ≤ (μ₁ - μ₂) ^ 2 / v₂ := by positivity
    have : (v₁ + (0 - 0) ^ 2) / v₂ ≤ (v₁ + (μ₁ - μ₂) ^ 2) / v₂ := by
      rw [add_div, add_div]
      linarith [show (0 - 0 : ℝ) ^ 2 / v₂ = 0 by ring]
    linarith
  · intro v₁ v₁' v₂ hv₁ hle hv₂
    exact gaussKL_zero_antitone hv₁ hle hv₂
  · intro α β ρ hα0 hα1 hβ0 hβ1 hρ0 hρ1
    have ha0 : 0 < α * ρ ^ 2 := mul_pos hα0 hρ0
    have ha1 : α * ρ ^ 2 < 1 := by nlinarith
    have h1ma : 0 < 1 - α * ρ ^ 2 := by linarith
    have hden : 0 < 1 - (1 - β) * α * ρ ^ 2 := by nlinarith
    have hden_eq : 1 - α * ρ ^ 2 + β * α * ρ ^ 2 = 1 - (1 - β) * α * ρ ^ 2 := by ring
    have hL163 : condVarGivenXSt1M0 α β ρ =
        β * (1 - α * ρ ^ 2) +
          (1 - β) * (1 - α * ρ ^ 2) * (1 - (1 - α * ρ ^ 2) / (1 - α * ρ ^ 2 + β * α * ρ ^ 2)) := by
      unfold condVarGivenXSt1M0
      rw [hden_eq]
      have hne : 1 - (1 - β) * α * ρ ^ 2 ≠ 0 := ne_of_gt hden
      have hsub : (1 - (1 - α * ρ ^ 2) / (1 - (1 - β) * α * ρ ^ 2)) *
          (1 - (1 - β) * α * ρ ^ 2) = β * α * ρ ^ 2 := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]; ring
      apply mul_right_cancel₀ hne
      rw [div_mul_cancel₀ _ hne, add_mul, mul_assoc ((1 - β) * (1 - α * ρ ^ 2)), hsub]
      ring
    have hv1_pos : 0 < condVarGivenXSt1M0 α β ρ := by
      unfold condVarGivenXSt1M0
      exact div_pos (mul_pos hβ0 h1ma) hden
    have hv1_le : condVarGivenXSt1M0 α β ρ ≤ lemma1UpperVar α β ρ := by
      unfold condVarGivenXSt1M0 lemma1UpperVar
      rw [div_le_iff₀ hden]
      have h1mβ : 0 < 1 - β := by linarith
      have hres : β * (1 - β * α * ρ ^ 2) * (1 - (1 - β) * α * ρ ^ 2) - β * (1 - α * ρ ^ 2) =
          β ^ 2 * (1 - β) * (α * ρ ^ 2) ^ 2 := by ring
      have hnonneg : 0 ≤ β ^ 2 * (1 - β) * (α * ρ ^ 2) ^ 2 := by positivity
      linarith
    have hup_lt : lemma1UpperVar α β ρ < β := by
      unfold lemma1UpperVar
      have hba : 0 < β * α * ρ ^ 2 := by positivity
      nlinarith
    have hu0 : 0 < β * α * ρ ^ 2 := by positivity
    have hu1 : β * α * ρ ^ 2 < 1 := by nlinarith
    have hLB_pos : 0 < cor1LowerBound α β ρ := by
      unfold cor1LowerBound
      have := neg_log_sub_pos hu0 hu1
      linarith
    have hLB_eq : cor1LowerBound α β ρ = gaussKL 0 (lemma1UpperVar α β ρ) 0 β := by
      unfold cor1LowerBound gaussKL lemma1UpperVar
      have h1mba : 0 < 1 - β * α * ρ ^ 2 := by linarith
      have hrat : β / (β * (1 - β * α * ρ ^ 2)) = (1 - β * α * ρ ^ 2)⁻¹ := by
        field_simp [ne_of_gt hβ0, ne_of_gt h1mba]
      rw [hrat, Real.log_inv]
      field_simp [ne_of_gt hβ0]
      ring
    have hLB_le_kl : cor1LowerBound α β ρ ≤ gaussKL 0 (condVarGivenXSt1M0 α β ρ) 0 β := by
      rw [hLB_eq]
      exact gaussKL_zero_antitone hv1_pos hv1_le (le_of_lt hup_lt)
    have hkl_lt_cor : gaussKL 0 (condVarGivenXSt1M0 α β ρ) 0 β < cor1ExactEKL α β ρ := by
      unfold gaussKL cor1ExactEKL
      have hv1_lt_β : condVarGivenXSt1M0 α β ρ < β := lt_of_le_of_lt hv1_le hup_lt
      have hrat_lt : (condVarGivenXSt1M0 α β ρ + (0 - 0) ^ 2) / β < 1 := by
        rw [div_lt_one hβ0]
        linarith
      linarith
    exact ⟨hL163, hv1_pos, hv1_le, hup_lt, hLB_pos, hLB_le_kl, hkl_lt_cor⟩
  · intro αBarT ρ xM hα0 hα1 hρ0 hρ1
    have hu0 : 0 < αBarT * ρ ^ 2 := mul_pos hα0 hρ0
    have hu1 : αBarT * ρ ^ 2 < 1 := by nlinarith
    have h1mu : 0 < 1 - αBarT * ρ ^ 2 := by linarith
    have heq : terminalBoundaryKL αBarT ρ xM =
        (1 / 2 : ℝ) * (αBarT * ρ ^ 2 * (xM ^ 2 - 1) - Real.log (1 - αBarT * ρ ^ 2)) := by
      unfold terminalBoundaryKL gaussKL
      have hsq : (Real.sqrt αBarT * ρ * xM - 0) ^ 2 = αBarT * ρ ^ 2 * xM ^ 2 := by
        rw [sub_zero, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hα0)]
      have hlog : Real.log (1 / (1 - αBarT * ρ ^ 2)) = -Real.log (1 - αBarT * ρ ^ 2) := by
        rw [one_div, Real.log_inv]
      rw [hsq, hlog]
      ring
    have hpos : 0 < terminalBoundaryKL αBarT ρ xM := by
      rw [heq]
      have h1 := neg_log_sub_pos hu0 hu1
      have h2 : 0 ≤ αBarT * ρ ^ 2 * xM ^ 2 := by positivity
      linarith
    have hexp_pos : 0 < expectedTerminalBoundaryKL αBarT ρ := by
      unfold expectedTerminalBoundaryKL
      have hneg : Real.log (1 - αBarT * ρ ^ 2) < 0 := Real.log_neg h1mu (by linarith)
      linarith
    exact ⟨heq, hpos, hexp_pos⟩
  · intro α β ρ hα0 hα1 hβ0 hβ1 hρ0 hρ1
    have h1mβ : 0 < 1 - β := by linarith
    have h1mαr : 0 < 1 - α * ρ ^ 2 := by nlinarith
    have h1m1bαr : 0 < 1 - (1 - β) * α * ρ ^ 2 := by nlinarith
    have h1m1bα2r : 0 < 1 - (1 - β) * α ^ 2 * ρ ^ 2 := by nlinarith
    have h1m1b2α2r : 0 < 1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2 := by nlinarith
    have hvFull_pos : 0 < condVarGivenFullXt1 α β ρ := by
      unfold condVarGivenFullXt1
      exact div_pos (mul_pos hβ0 h1m1bα2r) h1m1b2α2r
    have hvFull_lt : condVarGivenFullXt1 α β ρ < β := by
      unfold condVarGivenFullXt1
      rw [div_lt_iff₀ h1m1b2α2r]
      have hsq : (1 - β) ^ 2 < 1 - β := by nlinarith
      have hα2ρ2 : 0 < α ^ 2 * ρ ^ 2 := by positivity
      nlinarith [mul_pos hβ0 hα2ρ2]
    have hv1_pos : 0 < condVarGivenXSt1M0 α β ρ := by
      unfold condVarGivenXSt1M0
      exact div_pos (mul_pos hβ0 h1mαr) h1m1bαr
    have hgap : cor1ExactEKL α β ρ - prop1TrueSummandEKL α β ρ =
        (1 / 2 : ℝ) * Real.log ((1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) /
          (1 - (1 - β) * α ^ 2 * ρ ^ 2)) := by
      unfold cor1ExactEKL prop1TrueSummandEKL
      have hr1 : β / condVarGivenFullXt1 α β ρ =
          (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) / (1 - (1 - β) * α ^ 2 * ρ ^ 2) := by
        unfold condVarGivenFullXt1
        field_simp [ne_of_gt hβ0, ne_of_gt h1m1bα2r, ne_of_gt h1m1b2α2r]
      rw [← hr1]
      rw [Real.log_div (ne_of_gt hβ0) (ne_of_gt hv1_pos),
          Real.log_div (ne_of_gt hvFull_pos) (ne_of_gt hv1_pos),
          Real.log_div (ne_of_gt hβ0) (ne_of_gt hvFull_pos)]
      ring
    have hstrict : prop1TrueSummandEKL α β ρ < cor1ExactEKL α β ρ := by
      have hgt1 : 1 < (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) / (1 - (1 - β) * α ^ 2 * ρ ^ 2) := by
        rw [one_lt_div h1m1bα2r]
        have hsq : (1 - β) ^ 2 < 1 - β := by nlinarith
        have hα2ρ2 : 0 < α ^ 2 * ρ ^ 2 := by positivity
        nlinarith
      have hlog_pos : 0 < Real.log ((1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) /
          (1 - (1 - β) * α ^ 2 * ρ ^ 2)) := Real.log_pos hgt1
      linarith
    have hLB_le_true : cor1LowerBound α β ρ ≤ prop1TrueSummandEKL α β ρ := by
      set u : ℝ := β * α * ρ ^ 2
      have hu0 : 0 < u := by positivity
      have hu1 : u < 1 := by nlinarith
      have h1mu : 0 < 1 - u := by linarith
      have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
      -- Exact 4-term positivity decomposition proving Ratio_true >= 1 / (1 - u^2)
      have hRatio_eq : condVarGivenFullXt1 α β ρ / condVarGivenXSt1M0 α β ρ =
          ((1 - (1 - β) * α * ρ ^ 2) * (1 - (1 - β) * α ^ 2 * ρ ^ 2)) /
          ((1 - α * ρ ^ 2) * (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2)) := by
        unfold condVarGivenFullXt1 condVarGivenXSt1M0
        field_simp [ne_of_gt hβ0, ne_of_gt h1mαr, ne_of_gt h1m1bαr, ne_of_gt h1m1bα2r,
          ne_of_gt h1m1b2α2r]
      have hPoly :
          (1 - (1 - β) * α * ρ ^ 2) * (1 - (1 - β) * α ^ 2 * ρ ^ 2) * (1 - u ^ 2) -
            (1 - α * ρ ^ 2) * (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) =
          u * ((1 - α) + α * β * (1 - ρ ^ 2) +
            α ^ 2 * β * (1 - β) * (ρ ^ 2) ^ 2 +
            α ^ 3 * β * (1 - β) * (ρ ^ 2) ^ 2 * (1 - α * (1 - β) * ρ ^ 2)) := by
        simp only [u]; ring
      have hPoly_nonneg : 0 ≤
          (1 - (1 - β) * α * ρ ^ 2) * (1 - (1 - β) * α ^ 2 * ρ ^ 2) * (1 - u ^ 2) -
            (1 - α * ρ ^ 2) * (1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2) := by
        rw [hPoly]
        have h1 : 0 ≤ 1 - α := by linarith
        have h2 : 0 ≤ α * β * (1 - ρ ^ 2) := by nlinarith
        have h3 : 0 ≤ α ^ 2 * β * (1 - β) * (ρ ^ 2) ^ 2 := by positivity
        have h4a : 0 ≤ 1 - α * (1 - β) * ρ ^ 2 := by nlinarith
        have h4 : 0 ≤ α ^ 3 * β * (1 - β) * (ρ ^ 2) ^ 2 * (1 - α * (1 - β) * ρ ^ 2) := by
          positivity
        nlinarith
      have hRatio_ge : (1 - u ^ 2)⁻¹ ≤ condVarGivenFullXt1 α β ρ / condVarGivenXSt1M0 α β ρ := by
        rw [hRatio_eq, inv_eq_one_div, div_le_div_iff₀ h1mu2 (mul_pos h1mαr h1m1b2α2r)]
        linarith
      have hexp : Real.exp (-u) / (1 - u) ≤ (1 - u ^ 2)⁻¹ := by
        have h1pu : 0 < 1 + u := by linarith
        have heu : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ h1pu heu
        have hfac : (1 - u ^ 2)⁻¹ = (1 + u)⁻¹ / (1 - u) := by
          field_simp [ne_of_gt h1mu2, ne_of_gt h1pu, ne_of_gt h1mu]
          ring
        rw [hfac]
        exact div_le_div_of_nonneg_right hinv (le_of_lt h1mu)
      have hlog_le : Real.log (Real.exp (-u) / (1 - u)) ≤
          Real.log (condVarGivenFullXt1 α β ρ / condVarGivenXSt1M0 α β ρ) := by
        exact Real.log_le_log (div_pos (Real.exp_pos (-u)) h1mu) (le_trans hexp hRatio_ge)
      rw [Real.log_div (ne_of_gt (Real.exp_pos (-u))) (ne_of_gt h1mu), Real.log_exp] at hlog_le
      unfold cor1LowerBound prop1TrueSummandEKL
      change -(1 / 2 : ℝ) * (Real.log (1 - u) + u) ≤ _
      linarith
    exact ⟨hvFull_lt, hgap, hstrict, hLB_le_true⟩
  · -- Non-monotonicity witness: E_true(1/2, 1/100, 1/2) > 10 * E_true(999/1000, 1/100, 1/2)
    unfold prop1TrueSummandEKL condVarGivenFullXt1 condVarGivenXSt1M0
    set r_hi : ℝ :=
      ((1 / 100 : ℝ) * (1 - (1 - 1 / 100) * (999 / 1000) ^ 2 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 100) ^ 2 * (999 / 1000) ^ 2 * (1 / 2) ^ 2)) /
      ((1 / 100 : ℝ) * (1 - 999 / 1000 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 100) * (999 / 1000) * (1 / 2) ^ 2))
    set r_mid : ℝ :=
      ((1 / 100 : ℝ) * (1 - (1 - 1 / 100) * (1 / 2) ^ 2 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 100) ^ 2 * (1 / 2) ^ 2 * (1 / 2) ^ 2)) /
      ((1 / 100 : ℝ) * (1 - 1 / 2 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 100) * (1 / 2) * (1 / 2) ^ 2))
    have hr_hi_pos : 0 < r_hi := by simp only [r_hi]; norm_num
    have hr_mid_pos : 0 < r_mid := by simp only [r_mid]; norm_num
    have hr_hi_ub : r_hi - 1 < 5 / 100000 := by simp only [r_hi]; norm_num
    have hr_mid_lb : 7 / 10000 < 1 - r_mid⁻¹ := by simp only [r_mid]; norm_num
    have hlog_hi : Real.log r_hi < 5 / 100000 :=
      lt_of_le_of_lt (Real.log_le_sub_one_of_pos hr_hi_pos) hr_hi_ub
    have hlog_mid : 7 / 10000 < Real.log r_mid := by
      have h1 : Real.log r_mid⁻¹ ≤ r_mid⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hr_mid_pos)
      rw [Real.log_inv] at h1
      linarith
    linarith

/-! ### Suite 5: SMCDiff Feynman-Kac Exactness (Repaired Prop. 1 & Lemma 2) & Verbatim Erratum 4 -/

private lemma fkWeight1_mul_eq_trajJoint {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n)
    (m : Fin (n + 2) → ΩM) (s₀ : ΩS) (sRest : Fin (n + 1) → ΩS) :
    M.pMT (m (Fin.last (n + 1))) * fkWeight1Rest M m sRest * M.pS 0 s₀ (m 1) (sRest 0) =
      trajJoint M m (Fin.cons s₀ sRest) := by
  unfold fkWeight1Rest replWeightRest trajJoint
  rw [Finset.prod_mul_distrib]
  have hcons_last : (Fin.cons s₀ sRest : Fin (n + 2) → ΩS) (Fin.last (n + 1)) =
      sRest (Fin.last n) := by
    rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cons_succ]
  have hprodS :
      ∏ i : Fin (n + 1),
        M.pS i ((Fin.cons s₀ sRest : Fin (n + 2) → ΩS) i.castSucc) (m i.succ)
          ((Fin.cons s₀ sRest : Fin (n + 2) → ΩS) i.succ) =
      M.pS 0 s₀ (m 1) (sRest 0) *
        ∏ j : Fin n, M.pS j.succ (sRest j.castSucc) (m j.succ.succ) (sRest j.succ) := by
    rw [Fin.prod_univ_succ]
    congr 1
  have hprodM :
      ∏ i : Fin (n + 1),
        M.pM i (m i.castSucc) (m i.succ) ((Fin.cons s₀ sRest : Fin (n + 2) → ΩS) i.succ) =
      ∏ i : Fin (n + 1), M.pM i (m i.castSucc) (m i.succ) (sRest i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.cons_succ]
  rw [hcons_last, hprodM, hprodS]
  ring

private lemma sum_trajJoint_eq_sum_cons {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m : Fin (n + 2) → ΩM) :
    motifTrajProb M m =
      ∑ sRest : Fin (n + 1) → ΩS, ∑ s₀ : ΩS, trajJoint M m (Fin.cons s₀ sRest) := by
  unfold motifTrajProb
  let e : (ΩS × (Fin (n + 1) → ΩS)) ≃ (Fin (n + 2) → ΩS) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun s => (s 0, fun i => s i.succ)
      left_inv := fun ⟨s₀, sRest⟩ => by
        ext
        · simp
        · simp
      right_inv := fun s => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp }
  rw [← Equiv.sum_comp e (fun s => trajJoint M m s)]
  rw [Fintype.sum_prod_type_right]
  rfl

private lemma motifTrajProb_eq_pMT_mul_Z1 {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n) (m : Fin (n + 2) → ΩM) :
    motifTrajProb M m =
      M.pMT (m (Fin.last (n + 1))) * ∑ sRest : Fin (n + 1) → ΩS, fkWeight1Rest M m sRest := by
  rw [sum_trajJoint_eq_sum_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sRest _ => ?_
  have hinner : ∑ s₀ : ΩS, trajJoint M m (Fin.cons s₀ sRest) =
      ∑ s₀ : ΩS, (M.pMT (m (Fin.last (n + 1))) * fkWeight1Rest M m sRest) *
        M.pS 0 s₀ (m 1) (sRest 0) := by
    refine Finset.sum_congr rfl fun s₀ _ => (fkWeight1_mul_eq_trajJoint M m s₀ sRest).symm
  rw [hinner, ← Finset.mul_sum, M.hS_sum, mul_one]

private lemma fkWeight1Rest_pos {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] {n : ℕ}
    (M : FactorizedReverseModel ΩM ΩS n)
    (m : Fin (n + 2) → ΩM) (sRest : Fin (n + 1) → ΩS) :
    0 < fkWeight1Rest M m sRest := by
  unfold fkWeight1Rest replWeightRest
  refine mul_pos (mul_pos (M.hST_pos _) ?_) ?_
  · exact Finset.prod_pos fun j _ => M.hS_pos _ _ _ _
  · exact Finset.prod_pos fun i _ => M.hM_pos _ _ _ _

/-- **Suite 5 (`Sec. 4.2`, `App. D.2-D.3`, `particl_filtering_lemma.tex`)**:
    Proves the repaired SMCDiff Feynman-Kac exactness theorem for arbitrary finite spaces and
    arbitrary horizon `T = n + 1 >= 1` (exact telescoping, exact conditional trajectory recovery,
    and exact marginal posterior `smcdiffPosterior = exactPosterior` under explicit transition
    and terminal factorization), **Verbatim Erratum 4** (incompatibility of exact matching `p = q`
    and `M`/`S` factorization in discrete time for every correlated bivariate Gaussian `rho != 0`,
    plus exact Step-(3) SMCDiff posterior mean bias `-beta^2 rho / (1 - (1 - beta)^2 rho^2)`),
    and the fine-discretization asymptotic recovery bound `|corrReverse| <= (|rho| / (1 - rho^2)) beta`. -/
theorem solution_smcdiff_feynman_kac_and_erratum4 :
    -- (1) Repaired Lemma 2 & Proposition 1: arbitrary-horizon Feynman-Kac exactness
    (∀ {ΩM ΩS : Type*} [Fintype ΩM] [Fintype ΩS] [Nonempty ΩM] [Nonempty ΩS] {n : ℕ}
      (M : FactorizedReverseModel ΩM ΩS n) (m : Fin (n + 2) → ΩM) (m₀ : ΩM) (s₀ : ΩS)
      (sRest : Fin (n + 1) → ΩS),
      fkWeightStep M 1 m sRest = fkWeight1Rest M m sRest ∧
      M.pMT (m (Fin.last (n + 1))) * fkWeight1Rest M m sRest * M.pS 0 s₀ (m 1) (sRest 0) =
        trajJoint M m (Fin.cons s₀ sRest) ∧
      M.pMT (m (Fin.last (n + 1))) * (∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M m sR) =
        motifTrajProb M m ∧
      fkWeight1Rest M m sRest / (∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M m sR) =
        (∑ s' : ΩS, trajJoint M m (Fin.cons s' sRest)) / motifTrajProb M m ∧
      smcdiffPosterior M m₀ s₀ = exactPosterior M m₀ s₀ ∧
      ∑ s' : ΩS, smcdiffPosterior M m₀ s' = 1) ∧
    -- (2) Verbatim Erratum 4: exact incompatibility of p = q & M/S factorization in discrete time
    (∀ α β ρ : ℝ, 0 < α → α ≤ 1 → 0 < β → β < 1 → ρ ≠ 0 → ρ ^ 2 < 1 →
      reverseCrossCov α β ρ ≠ 0 ∧
      0 < reverseDiagVar α β ρ ∧
      reverseDiagVar α β ρ < β ∧
      -- Exact Step-(3) SMCDiff posterior mean bias when p = q holds exactly on 1-step Gaussian
      smcStep3MeanCoeff β ρ - ρ = -(β ^ 2 * ρ) / (1 - (1 - β) ^ 2 * ρ ^ 2) ∧
      smcStep3MeanCoeff β ρ ≠ ρ ∧
      -- Fine-discretization asymptotic recovery: |Corr_q(x_M^t, x_S^t | x^{t+1})| = O(beta)
      |reverseCondCorr α β ρ| ≤ (|ρ| / (1 - ρ ^ 2)) * β) := by
  constructor
  · intro ΩM ΩS _ _ _ _ n M m m₀ s₀ sRest
    have hstep1 : fkWeightStep M 1 m sRest = fkWeight1Rest M m sRest := by
      unfold fkWeightStep fkWeight1Rest replWeightRest
      have h1 : (∏ i : Fin (n + 1), if 1 - 1 ≤ i.val then
          M.pM i (m i.castSucc) (m i.succ) (sRest i) else 1) =
          ∏ i : Fin (n + 1), M.pM i (m i.castSucc) (m i.succ) (sRest i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      have h2 : (∏ j : Fin n, if 1 ≤ j.val + 1 then
          M.pS j.succ (sRest j.castSucc) (m j.succ.succ) (sRest j.succ) else 1) =
          ∏ j : Fin n, M.pS j.succ (sRest j.castSucc) (m j.succ.succ) (sRest j.succ) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      rw [h1, h2]
      ring
    have htele := fkWeight1_mul_eq_trajJoint M m s₀ sRest
    have hmarg := (motifTrajProb_eq_pMT_mul_Z1 M m).symm
    have hZ1_pos : 0 < ∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M m sR :=
      Finset.sum_pos (fun sR _ => fkWeight1Rest_pos M m sR) Finset.univ_nonempty
    have hcond : fkWeight1Rest M m sRest / (∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M m sR) =
        (∑ s' : ΩS, trajJoint M m (Fin.cons s' sRest)) / motifTrajProb M m := by
      rw [motifTrajProb_eq_pMT_mul_Z1 M m]
      have hnum : ∑ s' : ΩS, trajJoint M m (Fin.cons s' sRest) =
          M.pMT (m (Fin.last (n + 1))) * fkWeight1Rest M m sRest := by
        have h1 : ∑ s' : ΩS, trajJoint M m (Fin.cons s' sRest) =
            ∑ s' : ΩS, (M.pMT (m (Fin.last (n + 1))) * fkWeight1Rest M m sRest) *
              M.pS 0 s' (m 1) (sRest 0) :=
          Finset.sum_congr rfl fun s' _ => (fkWeight1_mul_eq_trajJoint M m s' sRest).symm
        rw [h1, ← Finset.mul_sum, M.hS_sum, mul_one]
      rw [hnum]
      field_simp [ne_of_gt (M.hMT_pos _), ne_of_gt hZ1_pos]
    have hsmc_eq : ∀ s' : ΩS, smcdiffPosterior M m₀ s' = exactPosterior M m₀ s' := by
      intro s'
      unfold smcdiffPosterior exactPosterior
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun mRest _ => ?_
      set mm : Fin (n + 2) → ΩM := Fin.cons m₀ mRest
      set Z1 := ∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M mm sR
      dsimp only
      have hZ1p : 0 < Z1 :=
        Finset.sum_pos (fun sR _ => fkWeight1Rest_pos M mm sR) Finset.univ_nonempty
      have hm0p : 0 < motif0Prob M m₀ := by
        unfold motif0Prob
        refine Finset.sum_pos (fun mR _ => ?_) Finset.univ_nonempty
        rw [motifTrajProb_eq_pMT_mul_Z1]
        exact mul_pos (M.hMT_pos _)
          (Finset.sum_pos (fun sR _ => fkWeight1Rest_pos M _ sR) Finset.univ_nonempty)
      have hnum_eq :
          ∑ sR : Fin (n + 1) → ΩS, trajJoint M mm (Fin.cons s' sR) =
          M.pMT (mm (Fin.last (n + 1))) *
            ∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M mm sR * M.pS 0 s' (mm 1) (sR 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sR _ => ?_
        rw [← fkWeight1_mul_eq_trajJoint M mm s' sR]
        ring
      have hZ1ne : (∑ sR : Fin (n + 1) → ΩS, fkWeight1Rest M mm sR) ≠ 0 := ne_of_gt hZ1p
      rw [motifTrajProb_eq_pMT_mul_Z1 M mm, hnum_eq]
      field_simp [hZ1ne, ne_of_gt hm0p]
    have hsum1 : ∑ s' : ΩS, smcdiffPosterior M m₀ s' = 1 := by
      have hm0p : 0 < motif0Prob M m₀ := by
        unfold motif0Prob
        refine Finset.sum_pos (fun mR _ => ?_) Finset.univ_nonempty
        rw [motifTrajProb_eq_pMT_mul_Z1]
        exact mul_pos (M.hMT_pos _)
          (Finset.sum_pos (fun sR _ => fkWeight1Rest_pos M _ sR) Finset.univ_nonempty)
      simp_rw [hsmc_eq, exactPosterior]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hnum : (∑ mRest : Fin (n + 1) → ΩM, ∑ s' : ΩS, ∑ sR : Fin (n + 1) → ΩS,
          trajJoint M (Fin.cons m₀ mRest) (Fin.cons s' sR)) = motif0Prob M m₀ := by
        unfold motif0Prob
        refine Finset.sum_congr rfl fun mRest _ => ?_
        rw [sum_trajJoint_eq_sum_cons, Finset.sum_comm]
      rw [hnum, div_self (ne_of_gt hm0p)]
    exact ⟨hstep1, htele, hmarg, hcond, hsmc_eq s₀, hsum1⟩
  · intro α β ρ hα0 hα1 hβ0 hβ1 hρne hρ2
    have h1mβ : 0 < 1 - β := by linarith
    have h1mρ2 : 0 < 1 - ρ ^ 2 := by linarith
    have hden_α : 0 < 1 - (1 - β) ^ 2 * α ^ 2 * ρ ^ 2 := by
      have h1 : (1 - β) ^ 2 < 1 := by nlinarith
      have h2 : α ^ 2 ≤ 1 := by nlinarith
      have h3 : 0 ≤ α ^ 2 * ρ ^ 2 := by positivity
      have h4 : α ^ 2 * ρ ^ 2 < 1 := by nlinarith
      nlinarith
    have hnum_diag : 0 < 1 - (1 - β) * α ^ 2 * ρ ^ 2 := by
      have h1 : α ^ 2 ≤ 1 := by nlinarith
      have h2 : 0 ≤ α ^ 2 * ρ ^ 2 := by positivity
      have h3 : α ^ 2 * ρ ^ 2 < 1 := by nlinarith
      nlinarith
    have hden_1 : 0 < 1 - (1 - β) ^ 2 * ρ ^ 2 := by
      have h1 : (1 - β) ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg ρ]
    have hcross_ne : reverseCrossCov α β ρ ≠ 0 := by
      unfold reverseCrossCov
      refine div_ne_zero ?_ (ne_of_gt hden_α)
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hα0) (pow_ne_zero 2 (ne_of_gt hβ0))) hρne
    have hdiag_pos : 0 < reverseDiagVar α β ρ := by
      unfold reverseDiagVar
      exact div_pos (mul_pos hβ0 hnum_diag) hden_α
    have hdiag_lt : reverseDiagVar α β ρ < β := by
      unfold reverseDiagVar
      rw [div_lt_iff₀ hden_α]
      have hsq : (1 - β) ^ 2 < 1 - β := by nlinarith
      have hα2ρ2 : 0 < α ^ 2 * ρ ^ 2 := mul_pos (sq_pos_of_pos hα0) (sq_pos_of_ne_zero hρne)
      nlinarith [mul_pos hβ0 hα2ρ2]
    have hbias_eq : smcStep3MeanCoeff β ρ - ρ = -(β ^ 2 * ρ) / (1 - (1 - β) ^ 2 * ρ ^ 2) := by
      unfold smcStep3MeanCoeff
      dsimp only
      have hsq : Real.sqrt (1 - β) * Real.sqrt (1 - β) = 1 - β :=
        Real.mul_self_sqrt (le_of_lt h1mβ)
      have hne : 1 - (1 - β) ^ 2 * ρ ^ 2 ≠ 0 := ne_of_gt hden_1
      have hc1 : β * ρ * Real.sqrt (1 - β) / (1 - (1 - β) ^ 2 * ρ ^ 2) * Real.sqrt (1 - β) *
          (1 - (1 - β) ^ 2 * ρ ^ 2) = β * ρ * (1 - β) := by
        rw [mul_right_comm, div_mul_cancel₀ _ hne]
        calc
          β * ρ * Real.sqrt (1 - β) * Real.sqrt (1 - β)
              = β * ρ * (Real.sqrt (1 - β) * Real.sqrt (1 - β)) := by ring
          _ = β * ρ * (1 - β) := by rw [hsq]
      have hc2 : Real.sqrt (1 - β) * (1 - (1 - β) * ρ ^ 2) / (1 - (1 - β) ^ 2 * ρ ^ 2) *
          Real.sqrt (1 - β) * ρ * (1 - (1 - β) ^ 2 * ρ ^ 2) =
          (1 - β) * (1 - (1 - β) * ρ ^ 2) * ρ := by
        rw [mul_right_comm _ ρ, mul_right_comm _ (Real.sqrt (1 - β)), div_mul_cancel₀ _ hne]
        calc
          Real.sqrt (1 - β) * (1 - (1 - β) * ρ ^ 2) * Real.sqrt (1 - β) * ρ
              = (Real.sqrt (1 - β) * Real.sqrt (1 - β)) * (1 - (1 - β) * ρ ^ 2) * ρ := by ring
          _ = (1 - β) * (1 - (1 - β) * ρ ^ 2) * ρ := by rw [hsq]
      apply mul_right_cancel₀ hne
      rw [div_mul_cancel₀ _ hne, sub_mul, add_mul, hc1, hc2]
      ring
    have hbias_ne : smcStep3MeanCoeff β ρ ≠ ρ := by
      intro heq
      have h0 : -(β ^ 2 * ρ) / (1 - (1 - β) ^ 2 * ρ ^ 2) = 0 := by
        rw [← hbias_eq, heq, sub_self]
      have hnum0 : -(β ^ 2 * ρ) = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden_1)
      have : β ^ 2 * ρ = 0 := by linarith
      exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hβ0)) hρne this
    have hcorr_bound : |reverseCondCorr α β ρ| ≤ (|ρ| / (1 - ρ ^ 2)) * β := by
      have hcorr_eq : reverseCondCorr α β ρ = α * β * ρ / (1 - (1 - β) * α ^ 2 * ρ ^ 2) := by
        unfold reverseCondCorr reverseCrossCov reverseDiagVar
        rw [div_div_div_cancel_right₀ (ne_of_gt hden_α)]
        field_simp [ne_of_gt hβ0, ne_of_gt hnum_diag]
      rw [hcorr_eq, abs_div, abs_of_pos hnum_diag, abs_mul, abs_mul,
          abs_of_pos hα0, abs_of_pos hβ0]
      have hden_ge : 1 - ρ ^ 2 ≤ 1 - (1 - β) * α ^ 2 * ρ ^ 2 := by
        have hα2 : α ^ 2 ≤ 1 := by nlinarith
        have h1 : (1 - β) * α ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ρ]
      have hnum_le : α * β * |ρ| ≤ |ρ| * β := by
        nlinarith [mul_nonneg (le_of_lt hβ0) (abs_nonneg ρ)]
      calc
        α * β * |ρ| / (1 - (1 - β) * α ^ 2 * ρ ^ 2)
            ≤ (|ρ| * β) / (1 - (1 - β) * α ^ 2 * ρ ^ 2) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hnum_diag)
        _ ≤ (|ρ| * β) / (1 - ρ ^ 2) :=
              div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg ρ) (le_of_lt hβ0)) h1mρ2 hden_ge
        _ = (|ρ| / (1 - ρ ^ 2)) * β := by ring
    exact ⟨hcross_ne, hdiag_pos, hdiag_lt, hbias_eq, hbias_ne, hcorr_bound⟩

/-! ### Suite 6: SMC Weight Normalization, ESS Bounds, Residual Resampling & Verbatim Erratum 5 -/

/-- **Suite 6 (`Alg. 1` L10-12, `App. D.2`, `Alg. 3` L250-258)**:
    Proves importance-weight simplex normalization and scale invariance, sharp Effective Sample
    Size bounds `1 <= ESS <= K` with exact equality characterizations (`ESS = K <-> uniform`,
    `ESS = 1 <-> degenerate`), **Verbatim Erratum 5** (`Alg. 3` L5 draws `Multinomial(r_{1:K}, R)`
    with unnormalized residual weights `sum r_k = R != 1` whenever `R != 1`), and repaired residual
    resampling (`r_bar_k = r_k / R`): valid probability simplex, exact unbiasedness, and universal
    Rao-Blackwell / Liu-Chen variance reduction `Var(N_k^res) <= Var(N_k^mult)`. -/
theorem solution_smc_weights_ess_residual_resampling_and_erratum5 :
    -- (1) Weight normalization, scale invariance, and ESS equivalence
    (∀ {K : ℕ} (w : Fin K → ℝ), (∀ k, 0 ≤ w k) → (0 < ∑ k : Fin K, w k) →
      (∀ k, 0 ≤ normWeights w k) ∧
      (∑ k : Fin K, normWeights w k = 1) ∧
      (∀ lam : ℝ, 0 < lam → normWeights (fun k => lam * w k) = normWeights w) ∧
      essUnnorm w = essNorm (normWeights w)) ∧
    -- (2) Sharp ESS bounds and exact equality characterizations
    (∀ {K : ℕ}, 0 < K → ∀ (wn : Fin K → ℝ), (∀ k, 0 ≤ wn k) → (∑ k : Fin K, wn k = 1) →
      1 ≤ essNorm wn ∧
      essNorm wn ≤ (K : ℝ) ∧
      (essNorm wn = (K : ℝ) ↔ ∀ k : Fin K, wn k = (K : ℝ)⁻¹) ∧
      (essNorm wn = 1 ↔ ∃ k₀ : Fin K, wn k₀ = 1 ∧ ∀ k : Fin K, k ≠ k₀ → wn k = 0)) ∧
    -- (3) Verbatim Erratum 5 (Alg. 3 L5): sum r_k = R (NOT 1 whenever R != 1)
    (∀ {K : ℕ} (wn : Fin K → ℝ), (∀ k, 0 ≤ wn k) → (∑ k : Fin K, wn k = 1) →
      ∑ k : Fin K, resFrac wn k = (resRemain wn : ℝ)) ∧
    resRemain erratum5Weights = 2 ∧
    (∑ k : Fin 4, resFrac erratum5Weights k = 2) ∧
    resRemain uniformWeights4 = 0 ∧
    (∑ k : Fin 4, resFrac uniformWeights4 k = 0) ∧
    essNorm uniformWeights4 = 4 ∧
    -- (4) Repaired residual resampling: valid simplex, exact unbiasedness, universal variance reduction
    (∀ {K : ℕ}, 0 < K → ∀ (wn : Fin K → ℝ), (∀ k, 0 ≤ wn k) → (∑ k : Fin K, wn k = 1) →
      0 < resRemain wn →
      (∀ k, 0 ≤ resProbRepaired wn k) ∧
      (∑ k : Fin K, resProbRepaired wn k = 1) ∧
      (∀ k, (resDetCount wn k : ℝ) + (resRemain wn : ℝ) * resProbRepaired wn k = (K : ℝ) * wn k) ∧
      (∀ f : Fin K → ℝ,
        ((K : ℝ)⁻¹) * ∑ k : Fin K,
          ((resDetCount wn k : ℝ) + (resRemain wn : ℝ) * resProbRepaired wn k) * f k =
          ∑ k : Fin K, wn k * f k) ∧
      (∀ k : Fin K, varResidual wn k ≤ varMultinomial wn k)) := by
  have hSumFrac : ∀ {K : ℕ} (wn : Fin K → ℝ), (∀ k, 0 ≤ wn k) → (∑ k : Fin K, wn k = 1) →
      (∑ k : Fin K, resDetCount wn k) ≤ K ∧
      ∑ k : Fin K, resFrac wn k = (resRemain wn : ℝ) := by
    intro K wn hwn hsum
    have hle_real : ((∑ k : Fin K, resDetCount wn k : ℕ) : ℝ) ≤ (K : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ k : Fin K, (resDetCount wn k : ℝ)
            ≤ ∑ k : Fin K, (K : ℝ) * wn k :=
              Finset.sum_le_sum fun k _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hwn k))
        _ = (K : ℝ) * ∑ k : Fin K, wn k := (Finset.mul_sum _ _ _).symm
        _ = (K : ℝ) := by rw [hsum, mul_one]
    have hle : (∑ k : Fin K, resDetCount wn k) ≤ K := Nat.cast_le.mp hle_real
    refine ⟨hle, ?_⟩
    unfold resFrac resRemain
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, Nat.cast_sub hle, Nat.cast_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K w hw hsum
    have hsum_ne : (∑ k : Fin K, w k) ≠ 0 := ne_of_gt hsum
    refine ⟨fun k => div_nonneg (hw k) (le_of_lt hsum), ?_, ?_, ?_⟩
    · unfold normWeights
      rw [← Finset.sum_div, div_self hsum_ne]
    · intro lam hlam
      funext k
      unfold normWeights
      rw [← Finset.mul_sum]
      field_simp [ne_of_gt hlam, hsum_ne]
    · unfold essUnnorm essNorm normWeights
      have hsq : ∑ k : Fin K, (w k / ∑ j : Fin K, w j) ^ 2 =
          (∑ k : Fin K, (w k) ^ 2) / (∑ j : Fin K, w j) ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
      rw [hsq, inv_div]
  · intro K hK wn hwn hsum
    have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
    have hle1 : ∀ k : Fin K, wn k ≤ 1 := fun k => by
      calc wn k ≤ ∑ j : Fin K, wn j := Finset.single_le_sum (fun j _ => hwn j) (Finset.mem_univ k)
      _ = 1 := hsum
    have hsq_id_upper :
        (K : ℝ) * ∑ k : Fin K, (wn k) ^ 2 - 1 =
          (K : ℝ) * ∑ k : Fin K, (wn k - (K : ℝ)⁻¹) ^ 2 := by
      symm
      calc
        (K : ℝ) * ∑ k : Fin K, (wn k - (K : ℝ)⁻¹) ^ 2
            = (K : ℝ) * ∑ k : Fin K, ((wn k) ^ 2 - 2 * (K : ℝ)⁻¹ * wn k + ((K : ℝ)⁻¹) ^ 2) := by
              congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (K : ℝ) * (∑ k : Fin K, (wn k) ^ 2 - 2 * (K : ℝ)⁻¹ * ∑ k : Fin K, wn k +
              ∑ _k : Fin K, ((K : ℝ)⁻¹) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (K : ℝ) * (∑ k : Fin K, (wn k) ^ 2 - 2 * (K : ℝ)⁻¹ * 1 +
              (K : ℝ) * ((K : ℝ)⁻¹) ^ 2) := by
              rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (K : ℝ) * ∑ k : Fin K, (wn k) ^ 2 - 1 := by
              field_simp [hKne]; ring
    have hsq_id_lower : 1 - ∑ k : Fin K, (wn k) ^ 2 = ∑ k : Fin K, wn k * (1 - wn k) := by
      calc
        1 - ∑ k : Fin K, (wn k) ^ 2
            = ∑ k : Fin K, wn k - ∑ k : Fin K, (wn k) ^ 2 := by rw [hsum]
        _ = ∑ k : Fin K, (wn k - (wn k) ^ 2) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ k : Fin K, wn k * (1 - wn k) := Finset.sum_congr rfl fun k _ => by ring
    have hsum_sq_ge : (K : ℝ)⁻¹ ≤ ∑ k : Fin K, (wn k) ^ 2 := by
      have h0 : 0 ≤ (K : ℝ) * ∑ k : Fin K, (wn k - (K : ℝ)⁻¹) ^ 2 :=
        mul_nonneg (le_of_lt hKr) (Finset.sum_nonneg fun k _ => sq_nonneg _)
      rw [← hsq_id_upper] at h0
      rw [inv_eq_one_div, div_le_iff₀ hKr]
      linarith
    have hsum_sq_pos : 0 < ∑ k : Fin K, (wn k) ^ 2 :=
      lt_of_lt_of_le (inv_pos.mpr hKr) hsum_sq_ge
    have hsum_sq_le : ∑ k : Fin K, (wn k) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ ∑ k : Fin K, wn k * (1 - wn k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hwn k) (by linarith [hle1 k])
      linarith [hsq_id_lower]
    have hess_ge1 : 1 ≤ essNorm wn := by
      unfold essNorm
      exact (one_le_inv₀ hsum_sq_pos).mpr hsum_sq_le
    have hess_leK : essNorm wn ≤ (K : ℝ) := by
      unfold essNorm
      rw [inv_le_comm₀ hsum_sq_pos hKr]
      exact hsum_sq_ge
    have heqK : essNorm wn = (K : ℝ) ↔ ∀ k : Fin K, wn k = (K : ℝ)⁻¹ := by
      constructor
      · intro heq
        have hs : ∑ k : Fin K, (wn k) ^ 2 = (K : ℝ)⁻¹ := by
          unfold essNorm at heq
          have := congrArg Inv.inv heq
          simpa using this
        have h0 : ∑ k : Fin K, (wn k - (K : ℝ)⁻¹) ^ 2 = 0 := by
          have : (K : ℝ) * ∑ k : Fin K, (wn k - (K : ℝ)⁻¹) ^ 2 = 0 := by
            rw [← hsq_id_upper, hs, mul_inv_cancel₀ hKne, sub_self]
          exact (mul_eq_zero.mp this).resolve_left hKne
        intro k
        have hk : (wn k - (K : ℝ)⁻¹) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h0 k (Finset.mem_univ k)
        linarith [sq_eq_zero_iff.mp hk]
      · intro hunif
        unfold essNorm
        have hs : ∑ k : Fin K, (wn k) ^ 2 = (K : ℝ)⁻¹ := by
          simp_rw [hunif]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKne]
        rw [hs, inv_inv]
    have heq1 : essNorm wn = 1 ↔ ∃ k₀ : Fin K, wn k₀ = 1 ∧ ∀ k : Fin K, k ≠ k₀ → wn k = 0 := by
      constructor
      · intro heq
        have hs : ∑ k : Fin K, (wn k) ^ 2 = 1 := by
          unfold essNorm at heq
          simpa using congrArg Inv.inv heq
        have h0 : ∑ k : Fin K, wn k * (1 - wn k) = 0 := by linarith [hsq_id_lower]
        have hterm : ∀ k : Fin K, wn k = 0 ∨ wn k = 1 := by
          intro k
          have hk : wn k * (1 - wn k) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg
              (fun j _ => mul_nonneg (hwn j) (by linarith [hle1 j]))).mp h0 k (Finset.mem_univ k)
          rcases mul_eq_zero.mp hk with h0k | h1k
          · exact Or.inl h0k
          · exact Or.inr (by linarith)
        have hex : ∃ k₀ : Fin K, wn k₀ = 1 := by
          by_contra hall
          push Not at hall
          have hz : ∀ k : Fin K, wn k = 0 := fun k => (hterm k).resolve_right (hall k)
          simp [hz] at hsum
        rcases hex with ⟨k₀, hk₀⟩
        refine ⟨k₀, hk₀, ?_⟩
        intro k hne
        have hrest : ∑ j ∈ Finset.univ.erase k₀, wn j = 0 := by
          have := Finset.add_sum_erase Finset.univ wn (Finset.mem_univ k₀)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hwn j)).mp hrest k
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      · rintro ⟨k₀, hk₀, hzero⟩
        unfold essNorm
        have hs : ∑ k : Fin K, (wn k) ^ 2 = 1 := by
          rw [Finset.sum_eq_single k₀]
          · rw [hk₀]; norm_num
          · intro k _ hne; rw [hzero k hne]; norm_num
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [hs, inv_one]
    exact ⟨hess_ge1, hess_leK, heqK, heq1⟩
  · intro K wn hwn hsum
    exact (hSumFrac wn hwn hsum).2
  · unfold resRemain resDetCount erratum5Weights
    rw [Fin.sum_univ_four]
    have h0 : Nat.floor ((4 : ℝ) * (8 : ℝ)⁻¹) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    have h1 : Nat.floor ((4 : ℝ) * (3 / 8)) = 1 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
    simp [h0, h1]
  · have hsum : ∑ k : Fin 4, erratum5Weights k = 1 := nonvacuous.2.2.2.2.2.1
    have hnn : ∀ k : Fin 4, 0 ≤ erratum5Weights k := fun k => by
      fin_cases k <;> simp [erratum5Weights] <;> norm_num
    rw [(hSumFrac erratum5Weights hnn hsum).2]
    have hR : resRemain erratum5Weights = 2 := by
      unfold resRemain resDetCount erratum5Weights
      rw [Fin.sum_univ_four]
      have h0 : Nat.floor ((4 : ℝ) * (8 : ℝ)⁻¹) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
      have h1 : Nat.floor ((4 : ℝ) * (3 / 8)) = 1 := Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)
      simp [h0, h1]
    rw [hR]; norm_num
  · unfold resRemain resDetCount uniformWeights4
    rw [Fin.sum_univ_four]
    simp
  · unfold resFrac resDetCount uniformWeights4
    rw [Fin.sum_univ_four]
    simp
  · unfold essNorm uniformWeights4
    rw [Fin.sum_univ_four]
    norm_num
  · intro K hK wn hwn hsum hRpos
    have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
    have hRr : (0 : ℝ) < (resRemain wn : ℝ) := Nat.cast_pos.mpr hRpos
    have hRne : (resRemain wn : ℝ) ≠ 0 := ne_of_gt hRr
    have hSF := hSumFrac wn hwn hsum
    have hfrac_nn : ∀ k, 0 ≤ resFrac wn k := fun k => by
      unfold resFrac resDetCount
      linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hwn k))]
    have hprob_nn : ∀ k, 0 ≤ resProbRepaired wn k := fun k =>
      div_nonneg (hfrac_nn k) (le_of_lt hRr)
    have hprob_sum : ∑ k : Fin K, resProbRepaired wn k = 1 := by
      unfold resProbRepaired
      rw [← Finset.sum_div, hSF.2, div_self hRne]
    have hunbiased : ∀ k, (resDetCount wn k : ℝ) + (resRemain wn : ℝ) * resProbRepaired wn k =
        (K : ℝ) * wn k := by
      intro k
      unfold resProbRepaired resFrac
      field_simp [hRne]
      ring
    have hest : ∀ f : Fin K → ℝ,
        ((K : ℝ)⁻¹) * ∑ k : Fin K,
          ((resDetCount wn k : ℝ) + (resRemain wn : ℝ) * resProbRepaired wn k) * f k =
          ∑ k : Fin K, wn k * f k := by
      intro f
      simp_rw [hunbiased]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hKne]
    have hvar : ∀ k : Fin K, varResidual wn k ≤ varMultinomial wn k := by
      intro k
      set ck : ℕ := resDetCount wn k
      set rk : ℝ := resFrac wn k
      set R : ℕ := resRemain wn
      have hck_le_sum : ck ≤ ∑ j : Fin K, resDetCount wn j :=
        Finset.single_le_sum (f := fun j => resDetCount wn j) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ k)
      have hR_le : R ≤ K - ck := by
        unfold R resRemain
        omega
      have hck_lt_K : ck < K := by omega
      have hKmc_pos : (0 : ℝ) < (K : ℝ) - (ck : ℝ) := by
        have : (ck : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hck_lt_K
        linarith
      have hR_le_Kmc : (R : ℝ) ≤ (K : ℝ) - (ck : ℝ) := by
        have h1 : (R : ℝ) ≤ ((K - ck : ℕ) : ℝ) := Nat.cast_le.mpr hR_le
        rwa [Nat.cast_sub (le_of_lt hck_lt_K)] at h1
      have hwk : wn k = ((ck : ℝ) + rk) / (K : ℝ) := by
        have := hunbiased k
        unfold resProbRepaired at this
        have h1 : (ck : ℝ) + rk = (K : ℝ) * wn k := by
          unfold ck rk resFrac; ring
        rw [h1]
        field_simp [hKne]
      have hid : varMultinomial wn k - varResidual wn k =
          rk ^ 2 * ((R : ℝ)⁻¹ - ((K : ℝ) - (ck : ℝ))⁻¹) +
          (ck : ℝ) * (K : ℝ) * (1 - wn k) ^ 2 / ((K : ℝ) - (ck : ℝ)) := by
        unfold varMultinomial varResidual resProbRepaired
        change (K : ℝ) * wn k * (1 - wn k) - (R : ℝ) * (rk / (R : ℝ)) * (1 - rk / (R : ℝ)) = _
        rw [hwk]
        field_simp [hKne, hRne, ne_of_gt hKmc_pos]
        ring
      have hterm1 : 0 ≤ rk ^ 2 * ((R : ℝ)⁻¹ - ((K : ℝ) - (ck : ℝ))⁻¹) := by
        refine mul_nonneg (sq_nonneg rk) ?_
        have := inv_anti₀ hRr hR_le_Kmc
        linarith
      have hterm2 : 0 ≤ (ck : ℝ) * (K : ℝ) * (1 - wn k) ^ 2 / ((K : ℝ) - (ck : ℝ)) := by
        positivity
      linarith
    exact ⟨hprob_nn, hprob_sum, hunbiased, hest, hvar⟩

/-! ### Suite 7: Concrete End-to-End 3D Helical Motif & Coupled 2-Step Motif-Scaffolding Witness -/

/-- **Suite 7 (Concrete End-to-End Witnesses & Published Benchmark Checks)**:
    Verifies concrete numerical/rational witnesses spanning all components of Trippe et al. (2022):
    (1) zero-CoM centering, `3.84 A` `C_alpha` spacing, explicit `witnessEGCL` `E(3)`-equivariance,
    and chirality sign behavior on `helixRight4`; (2) exact evaluation of `witness2StepModel`
    separating exact/SMCDiff conditional posterior (`61/100`) from the replacement method
    (`5283/10000`, strict error `817/10000`); and (3) published experimental schedule and PDB
    motif-scaffolding benchmark inequalities (`5trv`, `RSV/5tpn`, `EF-hand/1prw`). -/
theorem solution_concrete_motif_scaffolding_witness :
    -- (1) Concrete 3D 4-residue alpha-helix witness & explicit EGCL E(3)-equivariance
    centerOfMass helixRight4 = ![0, 0, 9 / 40] ∧
    isZeroCoM (projectZeroCoM helixRight4) ∧
    (38 / 100 : ℝ) ^ 2 < sqDist3 (helixRight4 0) (helixRight4 1) ∧
    sqDist3 (helixRight4 0) (helixRight4 1) < (39 / 100 : ℝ) ^ 2 ∧
    egclCoordStep witnessEGCL (fun _ _ _ => 0)
      (translateBackbone ![1, -2, 3] (rotateBackbone rotZ90 helixRight4)) (fun _ _ => 0) =
      translateBackbone ![1, -2, 3] (rotateBackbone rotZ90
        (egclCoordStep witnessEGCL (fun _ _ _ => 0) helixRight4 (fun _ _ => 0))) ∧
    signedHelixVolume (rotZ90 *ᵥ helixRight4 0) (rotZ90 *ᵥ helixRight4 1)
      (rotZ90 *ᵥ helixRight4 2) (rotZ90 *ᵥ helixRight4 3) = 3 / 80 ∧
    -- (2) Concrete coupled 2-step motif-scaffolding model: SMCDiff exact vs Replacement biased
    motif0Prob witness2StepModel 0 = 1 / 2 ∧
    exactPosterior witness2StepModel 0 0 = 61 / 100 ∧
    smcdiffPosterior witness2StepModel 0 0 = 61 / 100 ∧
    replacementPosterior witness2StepModel 0 0 = 5283 / 10000 ∧
    smcdiffPosterior witness2StepModel 0 0 - replacementPosterior witness2StepModel 0 0 =
      817 / 10000 ∧
    smcdiffPosterior witness2StepModel 0 0 + smcdiffPosterior witness2StepModel 0 1 = 1 ∧
    replacementPosterior witness2StepModel 0 0 + replacementPosterior witness2StepModel 0 1 = 1 ∧
    -- (3) Published Trippe et al. schedule & PDB motif-scaffolding benchmark sanity checks
    (0 < (1 / 10000 : ℝ) ∧ (1 / 10000 : ℝ) < (2 / 100 : ℝ) ∧ (2 / 100 : ℝ) < 1) ∧
    (80 ≤ (118 - 21 : ℕ)) ∧
    ((34 - 16 + 1 : ℕ) = 19 ∧ (181 - 163 + 1 : ℕ) = 19 ∧ (62 - 42 + 1 : ℕ) ≠ 19) ∧
    ((5 + 13 : ℕ) = 18 ∧ (18 : ℕ) < 53) := by
  have hRotZ90 : isProperRotation3 rotZ90 := nonvacuous.1
  have hS2 := solution_reflection_symmetry_and_helix_chirality
  have hS5w := solution_smcdiff_feynman_kac_and_erratum4.1 witness2StepModel ![0, 0, 0] 0 0 ![0, 0]
  -- Exact evaluation helper for witness2StepModel sums over (Fin (1 + 1) -> Fin 2)
  have hsum_fn2 : ∀ f : (Fin (1 + 1) → Fin 2) → ℝ,
      ∑ g : Fin (1 + 1) → Fin 2, f g =
        f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    let e : (Fin 2 × Fin 2) ≃ (Fin (1 + 1) → Fin 2) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun g => (g 0, g 1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun g => by
          funext i; fin_cases i <;> simp }
    rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two]
    ring
  have htraj : ∀ (m₀ m₁ m₂ s₀ s₁ s₂ : Fin 2),
      trajJoint witness2StepModel (Fin.cons m₀ ![m₁, m₂]) (Fin.cons s₀ ![s₁, s₂]) =
        witness2StepModel.pMT m₂ * witness2StepModel.pST s₂ *
        ((witness2StepModel.pM 0 m₀ m₁ s₁ * witness2StepModel.pS 0 s₀ m₁ s₁) *
         (witness2StepModel.pM 1 m₁ m₂ s₂ * witness2StepModel.pS 1 s₁ m₂ s₂)) := by
    intro m₀ m₁ m₂ s₀ s₁ s₂
    unfold trajJoint
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp [Fin.last]
  have hreplW : ∀ (m₀ m₁ m₂ s₁ s₂ : Fin 2),
      replWeightRest witness2StepModel (Fin.cons m₀ ![m₁, m₂]) ![s₁, s₂] =
        witness2StepModel.pST s₂ * witness2StepModel.pS 1 s₁ m₂ s₂ := by
    intro m₀ m₁ m₂ s₁ s₂
    unfold replWeightRest
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp [Fin.last]
  have hsum_s3 : ∀ m : Fin (1 + 2) → Fin 2,
      motifTrajProb witness2StepModel m =
        ∑ s₀ : Fin 2, ∑ sRest : Fin (1 + 1) → Fin 2,
          trajJoint witness2StepModel m (Fin.cons s₀ sRest) := by
    intro m
    rw [sum_trajJoint_eq_sum_cons, Finset.sum_comm]
  have hm0 : motif0Prob witness2StepModel 0 = 1 / 2 := by
    unfold motif0Prob
    simp only [hsum_s3, hsum_fn2, Fin.sum_univ_two, htraj]
    simp only [witness2StepModel]
    norm_num
  have hexact : exactPosterior witness2StepModel 0 0 = 61 / 100 := by
    unfold exactPosterior
    rw [hm0]
    simp only [hsum_fn2, htraj]
    simp only [witness2StepModel]
    norm_num
  have hsmc : smcdiffPosterior witness2StepModel 0 0 = 61 / 100 := by
    rw [hS5w.2.2.2.2.1, hexact]
  have hrepl0 : replacementPosterior witness2StepModel 0 0 = 5283 / 10000 := by
    unfold replacementPosterior
    rw [hm0]
    simp only [hsum_fn2, hsum_s3, Fin.sum_univ_two, htraj, hreplW, Matrix.cons_val_zero]
    simp only [witness2StepModel]
    norm_num
  have hrepl1 : replacementPosterior witness2StepModel 0 1 = 4717 / 10000 := by
    unfold replacementPosterior
    rw [hm0]
    simp only [hsum_fn2, hsum_s3, Fin.sum_univ_two, htraj, hreplW, Matrix.cons_val_zero]
    simp only [witness2StepModel]
    norm_num
  refine ⟨?_, nonvacuous.2.2.2.1, ?_, ?_, ?_, ?_, hm0, hexact, hsmc, hrepl0, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · funext c
    fin_cases c <;> simp [centerOfMass, helixRight4, Fin.sum_univ_four]
    norm_num
  · rw [hS2.2.2.2.2.2.1]; norm_num
  · rw [hS2.2.2.2.2.2.1]; norm_num
  · exact egclCoordStep_e3 witnessEGCL (fun _ _ _ => 0) helixRight4 (fun _ _ => 0)
      hRotZ90.1 ![1, -2, 3]
  · rw [hS2.2.2.2.1 rotZ90 hRotZ90, nonvacuous.2.2.1]
  · rw [hsmc, hrepl0]; norm_num
  · have hsum1 := hS5w.2.2.2.2.2
    simpa [Fin.sum_univ_two] using hsum1
  · rw [hrepl0, hrepl1]; norm_num
  · norm_num
  · decide
  · decide
  · decide

end

end BioProblems.ProteinBackboneDiffusionSMC
