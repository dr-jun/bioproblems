import BioProblems.Statements.FlexibleDockingGCNNGeometry

/-!
# Formal Proofs for Graph-Convolution Neural Network Flexible Docking via Coarse-Grained Distance Matrices

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering coarse-grained distance-matrix E(3) invariance & Gram/trilateration geometry,
PoseNetDiMa GCNN message-passing & global-attention permutation equivariance and symmetry
(`Eqs. 1-6`), atomic Gaussian density scoring convexity & bounds (`Eq. 7`, `Sec. 2.3`),
complete 95-target / 4,399-ligand cross-docking benchmark audit (`Table 1`, `Sec. 3.1-3.2`),
and 5 verbatim published errata audited directly against `arXiv:2008.12027` (`main.tex`) for
Mahmoud, Lill, and Lill (2020).
-/

namespace BioProblems.FlexibleDockingGCNNGeometry

noncomputable section

open Finset

/-! ### Helper Lemmas for 3D Euclidean Geometry -/

private lemma sqNorm3_nonneg (x : Vec3) : 0 ≤ sqNorm3 x := by
  unfold sqNorm3 dot3
  rw [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma dot3_cauchy_schwarz (u v : Vec3) :
    (dot3 u v) ^ 2 ≤ sqNorm3 u * sqNorm3 v := by
  unfold sqNorm3 dot3
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have hlag :
      (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) -
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
        (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
          (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]

private lemma dist3_nonneg (x y : Vec3) : 0 ≤ dist3 x y :=
  Real.sqrt_nonneg _

private lemma dist3_self (x : Vec3) : dist3 x x = 0 := by
  unfold dist3 sqNorm3 dot3
  simp

private lemma dist3_symm (x y : Vec3) : dist3 x y = dist3 y x := by
  unfold dist3 sqNorm3 dot3
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma dist3_triangle (x y z : Vec3) : dist3 x z ≤ dist3 x y + dist3 y z := by
  set u : Vec3 := fun k => x k - y k
  set v : Vec3 := fun k => y k - z k
  have hsum : (fun k => x k - z k) = (fun k => u k + v k) := by
    funext k; simp [u, v]
  have hsq : sqNorm3 (fun k => u k + v k) = sqNorm3 u + 2 * dot3 u v + sqNorm3 v := by
    unfold sqNorm3 dot3
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have hcs : dot3 u v ≤ Real.sqrt (sqNorm3 u) * Real.sqrt (sqNorm3 v) := by
    have h1 : (dot3 u v) ^ 2 ≤ (Real.sqrt (sqNorm3 u) * Real.sqrt (sqNorm3 v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sqNorm3_nonneg u), Real.sq_sqrt (sqNorm3_nonneg v)]
      exact dot3_cauchy_schwarz u v
    have hpos : 0 ≤ Real.sqrt (sqNorm3 u) * Real.sqrt (sqNorm3 v) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (dot3 u v - Real.sqrt (sqNorm3 u) * Real.sqrt (sqNorm3 v))]
  unfold dist3
  rw [hsum]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hsq, add_sq, Real.sq_sqrt (sqNorm3_nonneg u), Real.sq_sqrt (sqNorm3_nonneg v)]
  linarith

private lemma dist3_reverse_triangle (x y z : Vec3) :
    |dist3 x y - dist3 x z| ≤ dist3 y z := by
  rw [abs_le]
  constructor
  · have h := dist3_triangle x y z
    linarith
  · have h := dist3_triangle x z y
    rw [dist3_symm z y] at h
    linarith

private lemma orthogonal3_preserves_sqNorm (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : IsOrthogonal3 Q) (u : Vec3) :
    sqNorm3 (matVec3 Q u) = sqNorm3 u := by
  have hgram : ∀ a b : Fin 3, ∑ i : Fin 3, Q i a * Q i b = if a = b then 1 else 0 := by
    intro a b
    have hab := congr_fun (congr_fun hQ a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hab
  unfold sqNorm3 dot3 matVec3
  calc
    ∑ i : Fin 3, (∑ a : Fin 3, Q i a * u a) * (∑ b : Fin 3, Q i b * u b)
        = ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, (Q i a * Q i b) * (u a * u b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (∑ i : Fin 3, Q i a * Q i b) * (u a * u b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) * (u a * u b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hgram a b]
    _ = ∑ a : Fin 3, u a * u a := by
          refine Finset.sum_congr rfl fun a _ => by simp

/-! ### Suite 1: Coarse-Grained Distance Matrix E(3) Invariance & Gram/Trilateration Geometry -/

theorem solution_coarse_distance_e3_invariance_and_gram_geometry :
    -- 1. Exact E(3) = O(3) x| R^3 invariance of the ligand-C_alpha distance matrix
    (∀ {N M : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : Vec3)
        (L : Fin N → Vec3) (P : Fin M → Vec3) (i : Fin N) (j : Fin M),
        IsOrthogonal3 Q →
        coarseDistMatrix (fun a => rigidAction Q t (L a))
          (fun b => rigidAction Q t (P b)) i j = coarseDistMatrix L P i j) ∧
    -- 2. Metric axioms & reverse triangle inequality against known C_alpha-C_alpha distances
    (∀ x y z : Vec3,
        0 ≤ dist3 x y ∧ dist3 x x = 0 ∧ dist3 x y = dist3 y x ∧
        dist3 x z ≤ dist3 x y + dist3 y z ∧
        |dist3 x y - dist3 x z| ≤ dist3 y z) ∧
    -- 3. Centered Gram-matrix Law of Cosines & positive semidefiniteness (Euclidean realizability)
    (∀ {N : ℕ} (p0 : Vec3) (X : Fin N → Vec3) (v : Fin N → ℝ),
        (∀ i j : Fin N, centeredGram p0 X i j =
          dot3 (fun k => X i k - p0 k) (fun k => X j k - p0 k)) ∧
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * v j * centeredGram p0 X i j) ∧
    -- 4. 3-point coplanar trilateration mirror ambiguity (Sec. 2.4.3, Fig. 5 B)
    (∀ (p1 p2 p3 x : Vec3),
        p1 2 = 0 → p2 2 = 0 → p3 2 = 0 → x 2 ≠ 0 →
        reflectZ x ≠ x ∧
        dist3 (reflectZ x) p1 = dist3 x p1 ∧
        dist3 (reflectZ x) p2 = dist3 x p2 ∧
        dist3 (reflectZ x) p3 = dist3 x p3) ∧
    -- 5. Exact distance-matrix RMSE <= ligand pose RMSD contraction bound (Sec. 3.2.1)
    (∀ {N M : ℕ} (X Y : Fin N → Vec3) (P : Fin M → Vec3),
        0 < N → 0 < M →
        dmMSDV X Y P ≤ poseMSDV X Y ∧ dmRMSE X Y P ≤ poseRMSD X Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N M Q t L P i j hQ
    unfold coarseDistMatrix dist3
    have hdiff : (fun k => rigidAction Q t (L i) k - rigidAction Q t (P j) k) =
        matVec3 Q (fun k => L i k - P j k) := by
      funext k
      unfold rigidAction matVec3
      have hsub :
          (∑ a : Fin 3, Q k a * L i a + t k) - (∑ a : Fin 3, Q k a * P j a + t k) =
            ∑ a : Fin 3, Q k a * (L i a - P j a) := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      exact hsub
    rw [hdiff, orthogonal3_preserves_sqNorm Q hQ]
  · intro x y z
    exact ⟨dist3_nonneg x y, dist3_self x, dist3_symm x y,
      dist3_triangle x y z, dist3_reverse_triangle x y z⟩
  · intro N p0 X v
    have hlaw : ∀ i j : Fin N,
        centeredGram p0 X i j = dot3 (fun k => X i k - p0 k) (fun k => X j k - p0 k) := by
      intro i j
      unfold centeredGram sqNorm3 dot3
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      ring
    refine ⟨hlaw, ?_⟩
    set w : Vec3 := fun k => ∑ i : Fin N, v i * (X i k - p0 k)
    have hquad :
        ∑ i : Fin N, ∑ j : Fin N, v i * v j * centeredGram p0 X i j = sqNorm3 w := by
      simp_rw [hlaw]
      unfold sqNorm3 dot3
      calc
        ∑ i : Fin N, ∑ j : Fin N, v i * v j *
              ∑ k : Fin 3, (X i k - p0 k) * (X j k - p0 k)
            = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin 3,
                (v i * (X i k - p0 k)) * (v j * (X j k - p0 k)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin 3, ∑ i : Fin N, ∑ j : Fin N,
              (v i * (X i k - p0 k)) * (v j * (X j k - p0 k)) := by
              rw [Finset.sum_comm]
              trans ∑ j : Fin N, ∑ k : Fin 3, ∑ i : Fin N,
                  (v i * (X i k - p0 k)) * (v j * (X j k - p0 k))
              · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin 3, w k * w k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [w, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
    rw [hquad]
    exact sqNorm3_nonneg w
  · intro p1 p2 p3 x hp1 hp2 hp3 hx2
    have hrefl : ∀ p : Vec3, p 2 = 0 → dist3 (reflectZ x) p = dist3 x p := by
      intro p hp
      unfold dist3 sqNorm3 dot3 reflectZ
      congr 1
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hp]
    refine ⟨?_, hrefl p1 hp1, hrefl p2 hp2, hrefl p3 hp3⟩
    intro heq
    have h2 := congr_fun heq 2
    simp [reflectZ] at h2
    exact hx2 (by linarith)
  · intro N M X Y P hN hM
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hmsdv : dmMSDV X Y P ≤ poseMSDV X Y := by
      unfold dmMSDV poseMSDV coarseDistMatrix
      have hterm : ∀ i : Fin N, ∀ j : Fin M,
          (dist3 (X i) (P j) - dist3 (Y i) (P j)) ^ 2 ≤
            sqNorm3 (fun k => X i k - Y i k) := by
        intro i j
        have habs : |dist3 (X i) (P j) - dist3 (Y i) (P j)| ≤ dist3 (X i) (Y i) := by
          rw [dist3_symm (X i) (P j), dist3_symm (Y i) (P j)]
          exact dist3_reverse_triangle (P j) (X i) (Y i)
        have hsq : (dist3 (X i) (P j) - dist3 (Y i) (P j)) ^ 2 ≤ (dist3 (X i) (Y i)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [dist3, Real.sq_sqrt (sqNorm3_nonneg _)] using hsq
      have hsum :
          ∑ i : Fin N, ∑ j : Fin M, (dist3 (X i) (P j) - dist3 (Y i) (P j)) ^ 2 ≤
            (M : ℝ) * ∑ i : Fin N, sqNorm3 (fun k => X i k - Y i k) := by
        calc
          ∑ i : Fin N, ∑ j : Fin M, (dist3 (X i) (P j) - dist3 (Y i) (P j)) ^ 2
              ≤ ∑ i : Fin N, ∑ _j : Fin M, sqNorm3 (fun k => X i k - Y i k) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
          _ = ∑ i : Fin N, (M : ℝ) * sqNorm3 (fun k => X i k - Y i k) := by
                refine Finset.sum_congr rfl fun i _ => by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (M : ℝ) * ∑ i : Fin N, sqNorm3 (fun k => X i k - Y i k) := by
                rw [Finset.mul_sum]
      rw [div_le_div_iff₀ (mul_pos hNpos hMpos) hNpos]
      nlinarith
    exact ⟨hmsdv, Real.sqrt_le_sqrt hmsdv⟩

/-! ### Suite 2: PoseNetDiMa GCNN Message-Passing Permutation Equivariance & Symmetry (`Eqs. 1-6`) -/

private lemma sum_filter_equiv {N : ℕ} (π : Equiv.Perm (Fin N))
    (P : Fin N → Prop) [DecidablePred P] (f : Fin N → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u => P (π u)), f (π u) =
      ∑ w ∈ Finset.univ.filter P, f w := by
  refine Finset.sum_bij (fun u _ => π u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  · intro u1 _ u2 _ h
    exact π.injective h
  · intro w hw
    refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    simpa using hw
  · intro u _
    rfl

theorem solution_gcnn_permutation_equivariance_and_symmetry :
    -- 1. Exact S_N permutation equivariance & ReLU nonnegativity of Eq. (2) (gcnnLayer)
    (∀ {N H E : ℕ} (π : Equiv.Perm (Fin N))
        (U1 U2 : Matrix (Fin H) (Fin H) ℝ) (V : Matrix (Fin H) (Fin (H + E)) ℝ)
        (adj : Fin N → Fin N → Prop) [DecidableRel adj]
        (F : Fin N → Fin N → Fin E → ℝ) (h : Fin N → Fin H → ℝ) (v : Fin N),
        gcnnLayer U1 U2 V (fun a b => adj (π a) (π b))
          (fun a b => F (π a) (π b)) (fun a => h (π a)) v =
          gcnnLayer U1 U2 V adj F h (π v) ∧
        ∀ k : Fin H, 0 ≤ gcnnLayer U1 U2 V adj F h v k) ∧
    -- 2. Eq. (3) (localEnvVec): S_N equivariance, Hadamard distributivity, and isolated-node collapse
    (∀ {N H E : ℕ} (π : Equiv.Perm (Fin N))
        (W0 W2 : Matrix (Fin H) (Fin H) ℝ) (W1 : Matrix (Fin H) (Fin E) ℝ)
        (adj : Fin N → Fin N → Prop) [DecidableRel adj]
        (F : Fin N → Fin N → Fin E → ℝ) (hL : Fin N → Fin H → ℝ) (v : Fin N),
        localEnvVec W0 W2 W1 (fun a b => adj (π a) (π b))
          (fun a b => F (π a) (π b)) (fun a => hL (π a)) v =
          localEnvVec W0 W2 W1 adj F hL (π v) ∧
        (∀ k : Fin H, localEnvVec W0 W2 W1 adj F hL v k =
          ∑ u ∈ Finset.univ.filter (fun u => adj v u),
            matVec W2 (hL v) k * matVec W0 (hL u) k * matVec W1 (F u v) k) ∧
        ((∀ u : Fin N, ¬ adj v u) → localEnvVec W0 W2 W1 adj F hL v = 0)) ∧
    -- 3. Eqs. (4)-(5) (globalAttn & globalVec): symmetry & S_N equivariance
    (∀ {N H B : ℕ} (π : Equiv.Perm (Fin N))
        (uVec : Fin H → ℝ) (Pa : Matrix (Fin H) (Fin H) ℝ) (Pb : Matrix (Fin H) (Fin B) ℝ)
        (c : Fin N → Fin H → ℝ) (b : Fin N → Fin N → Fin B → ℝ) (u v : Fin N),
        (b u v = b v u → globalAttn uVec Pa Pb c b u v = globalAttn uVec Pa Pb c b v u) ∧
        globalAttn uVec Pa Pb (fun a => c (π a)) (fun a w => b (π a) (π w)) u v =
          globalAttn uVec Pa Pb c b (π u) (π v) ∧
        globalVec uVec Pa Pb (fun a => c (π a)) (fun a w => b (π a) (π w)) u =
          globalVec uVec Pa Pb c b (π u)) ∧
    -- 4. Eq. (6) (predDist): pairwise distance symmetry & S_N permutation equivariance
    (∀ {N H B : ℕ} (π : Equiv.Perm (Fin N))
        (uVec : Fin H → ℝ) (Ma Pa : Matrix (Fin H) (Fin H) ℝ) (Mb : Matrix (Fin H) (Fin B) ℝ)
        (g c : Fin N → Fin H → ℝ) (f : Fin N → Fin N → Fin B → ℝ) (u v : Fin N),
        (f u v = f v u → predDist uVec Ma Pa Mb g c f u v = predDist uVec Ma Pa Mb g c f v u) ∧
        predDist uVec Ma Pa Mb (fun a => g (π a)) (fun a => c (π a))
          (fun a w => f (π a) (π w)) u v = predDist uVec Ma Pa Mb g c f (π u) (π v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N H E π U1 U2 V adj _ F h v
    refine ⟨?_, fun k => le_max_left 0 _⟩
    funext k
    unfold gcnnLayer reluVec relu
    congr 1
    have hagg : (fun r => ∑ u ∈ Finset.univ.filter (fun u => adj (π v) (π u)),
        gcnnMsg V (h (π u)) (F (π u) (π v)) r) =
        (fun r => ∑ w ∈ Finset.univ.filter (fun w => adj (π v) w),
          gcnnMsg V (h w) (F w (π v)) r) := by
      funext r
      exact sum_filter_equiv π (fun w => adj (π v) w) (fun w => gcnnMsg V (h w) (F w (π v)) r)
    rw [hagg]
  · intro N H E π W0 W2 W1 adj _ F hL v
    refine ⟨?_, ?_, ?_⟩
    · funext k
      unfold localEnvVec hadamard
      congr 1
      exact sum_filter_equiv π (fun w => adj (π v) w)
        (fun w => matVec W0 (hL w) k * matVec W1 (F w (π v)) k)
    · intro k
      unfold localEnvVec hadamard
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    · intro hiso
      funext k
      unfold localEnvVec hadamard
      have hemp : Finset.univ.filter (fun u => adj v u) = ∅ := by
        ext u
        simp [hiso u]
      simp [hemp]
  · intro N H B π uVec Pa Pb c b u v
    refine ⟨?_, ?_, ?_⟩
    · intro hsym
      unfold globalAttn
      congr 3
      funext k
      rw [hsym]
      ring
    · unfold globalAttn
      rfl
    · funext k
      unfold globalVec globalAttn
      exact Equiv.sum_comp π (fun w =>
        sigmoid (dot uVec (reluVec (fun r =>
          matVec Pa (c (π u)) r + matVec Pa (c w) r + matVec Pb (b (π u) w) r))) * c w k)
  · intro N H B π uVec Ma Pa Mb g c f u v
    refine ⟨?_, ?_⟩
    · intro hsym
      unfold predDist
      congr 2
      funext k
      rw [hsym]
      ring
    · unfold predDist
      rfl

/-! ### Suite 3: Sigmoid Attention Bounds, Atomic Density Convexity (`Eq. 7`) & 5-Bin Partition (`Sec. 2.3`) -/

private lemma sigmoid_bounds (x : ℝ) :
    0 < sigmoid x ∧ sigmoid x < 1 ∧ sigmoid (-x) = 1 - sigmoid x ∧ sigmoid 0 = 1 / 2 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < 1 + Real.exp (-x) := by linarith
  refine ⟨inv_pos.mpr hden, ?_, ?_, ?_⟩
  · rw [inv_lt_one_iff₀]
    right; linarith
  · have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden2 : 1 + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
    have hden1 : 1 + Real.exp (-x) ≠ 0 := ne_of_gt hden
    rw [neg_neg]
    field_simp [hden1, hden2]
    nlinarith
  · norm_num

private lemma sigmoid_strictMono {x y : ℝ} (hxy : x < y) : sigmoid x < sigmoid y := by
  unfold sigmoid
  have h1 : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  have hden : 0 < 1 + Real.exp (-y) := by linarith [Real.exp_pos (-y)]
  exact inv_strictAnti₀ hden (by linarith)

theorem solution_density_scoring_convexity_and_bounds :
    -- 1. Eq. (4) sigmoid attention strict bounds, symmetry, monotonicity, and Eq. (5) global vector L_inf bound
    (∀ x y : ℝ,
        0 < sigmoid x ∧ sigmoid x < 1 ∧ sigmoid (-x) = 1 - sigmoid x ∧ sigmoid 0 = 1 / 2 ∧
        (x < y → sigmoid x < sigmoid y)) ∧
    (∀ {N H B : ℕ} (uVec : Fin H → ℝ) (Pa : Matrix (Fin H) (Fin H) ℝ)
        (Pb : Matrix (Fin H) (Fin B) ℝ) (c : Fin N → Fin H → ℝ)
        (b : Fin N → Fin N → Fin B → ℝ) (u : Fin N) (k : Fin H) (Mc : ℝ),
        0 < N → (∀ v : Fin N, |c v k| ≤ Mc) →
        0 < ∑ v : Fin N, globalAttn uVec Pa Pb c b u v ∧
        ∑ v : Fin N, globalAttn uVec Pa Pb c b u v < (N : ℝ) ∧
        |globalVec uVec Pa Pb c b u k| ≤ (N : ℝ) * Mc) ∧
    -- 2. Eq. (7) atomic density: exact exponential collapse, (0, 1] range, global maximum iff r = d, & SSE equivalence
    (∀ {M : ℕ} (r r1 r2 d : Fin M → ℝ),
        atomicDensity r d = Real.exp (-negLogDensity r d) ∧
        0 < atomicDensity r d ∧ atomicDensity r d ≤ 1 ∧
        (atomicDensity r d = 1 ↔ ∀ j : Fin M, r j = d j) ∧
        -Real.log (atomicDensity r d) = negLogDensity r d ∧
        (atomicDensity r2 d ≤ atomicDensity r1 d ↔ distResidualSSE r1 d ≤ distResidualSSE r2 d)) ∧
    -- 3. Exact quadratic strict convexity of negLogDensity in predicted distances d
    (∀ {M : ℕ} (r d1 d2 : Fin M → ℝ) (t : ℝ),
        negLogDensity r (fun j => (1 - t) * d1 j + t * d2 j) +
            (t * (1 - t) / 2) * ∑ j : Fin M, (d1 j - d2 j) ^ 2 =
          (1 - t) * negLogDensity r d1 + t * negLogDensity r d2) ∧
    (∀ {M : ℕ} (r d1 d2 : Fin M → ℝ) (t : ℝ),
        0 < t → t < 1 → d1 ≠ d2 →
        negLogDensity r (fun j => (1 - t) * d1 j + t * d2 j) <
          (1 - t) * negLogDensity r d1 + t * negLogDensity r d2) ∧
    -- 4. Sec. 2.3 5-bin C_alpha virtual-bond encoding: exact one-hot partition of [2, 7] & 5.7 A witness
    ((∀ dist : ℝ, 2 ≤ dist → dist ≤ 7 → ∑ b : Fin 5, caDistanceBin dist b = 1) ∧
      caDistanceBin (57 / 10) = ![0, 0, 0, 1, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hb := sigmoid_bounds x
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, sigmoid_strictMono⟩
  · intro N H B uVec Pa Pb c b u k Mc hN hMc
    have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      exact Finset.univ_nonempty
    have hlo : 0 < ∑ v : Fin N, globalAttn uVec Pa Pb c b u v :=
      Finset.sum_pos (fun v _ => (sigmoid_bounds _).1) hnonempty
    have hhi : ∑ v : Fin N, globalAttn uVec Pa Pb c b u v < (N : ℝ) := by
      calc
        ∑ v : Fin N, globalAttn uVec Pa Pb c b u v
            < ∑ _v : Fin N, (1 : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hnonempty fun v _ => (sigmoid_bounds _).2.1
        _ = (N : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hbound : |globalVec uVec Pa Pb c b u k| ≤ (N : ℝ) * Mc := by
      unfold globalVec
      calc
        |∑ v : Fin N, globalAttn uVec Pa Pb c b u v * c v k|
            ≤ ∑ v : Fin N, |globalAttn uVec Pa Pb c b u v * c v k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v : Fin N, globalAttn uVec Pa Pb c b u v * |c v k| := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [abs_mul]
              congr 1
              unfold globalAttn
              exact abs_of_pos (sigmoid_bounds _).1
        _ ≤ ∑ _v : Fin N, Mc := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg (c v k)) (hMc v)
              have h1 : globalAttn uVec Pa Pb c b u v * |c v k| ≤ 1 * Mc :=
                mul_le_mul (le_of_lt (sigmoid_bounds _).2.1) (hMc v) (abs_nonneg _) zero_le_one
              linarith
        _ = (N : ℝ) * Mc := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ⟨hlo, hhi, hbound⟩
  · intro M r r1 r2 d
    have hcollapse : ∀ a : Fin M → ℝ, atomicDensity a d = Real.exp (-negLogDensity a d) := by
      intro a
      unfold atomicDensity negLogDensity distResidualSSE
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum]
      ring
    have hsse_nonneg : ∀ a : Fin M → ℝ, 0 ≤ distResidualSSE a d := fun a =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hneg_nonneg : 0 ≤ negLogDensity r d := by
      unfold negLogDensity; linarith [hsse_nonneg r]
    refine ⟨hcollapse r, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcollapse r]; exact Real.exp_pos _
    · rw [hcollapse r]; exact Real.exp_le_one_iff.mpr (by linarith)
    · rw [hcollapse r, Real.exp_eq_one_iff]
      constructor
      · intro h0 j
        have hs0 : ∑ i : Fin M, (r i - d i) ^ 2 = 0 := by
          unfold negLogDensity distResidualSSE at h0
          linarith
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (r i - d i))).mp hs0
          j (Finset.mem_univ j)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
      · intro hreq
        unfold negLogDensity distResidualSSE
        have : ∑ j : Fin M, (r j - d j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hreq j, sub_self, zero_pow two_ne_zero]
        linarith
    · rw [hcollapse r, Real.log_exp, neg_neg]
    · rw [hcollapse r1, hcollapse r2, Real.exp_le_exp]
      unfold negLogDensity
      constructor <;> intro h <;> linarith
  · intro M r d1 d2 t
    unfold negLogDensity distResidualSSE
    have hpt : ∀ j : Fin M,
        (1 / 2 : ℝ) * (r j - ((1 - t) * d1 j + t * d2 j)) ^ 2 +
            (t * (1 - t) / 2) * (d1 j - d2 j) ^ 2 =
          (1 - t) * ((1 / 2 : ℝ) * (r j - d1 j) ^ 2) +
            t * ((1 / 2 : ℝ) * (r j - d2 j) ^ 2) := fun j => by ring
    have hsum_eq :
        ∑ j : Fin M, ((1 / 2 : ℝ) * (r j - ((1 - t) * d1 j + t * d2 j)) ^ 2 +
            (t * (1 - t) / 2) * (d1 j - d2 j) ^ 2) =
          ∑ j : Fin M, ((1 - t) * ((1 / 2 : ℝ) * (r j - d1 j) ^ 2) +
            t * ((1 / 2 : ℝ) * (r j - d2 j) ^ 2)) :=
      Finset.sum_congr rfl fun j _ => hpt j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_eq
    linarith
  · intro M r d1 d2 t ht0 ht1 hne
    have hdiff : ∃ j0 : Fin M, d1 j0 ≠ d2 j0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hdiff with ⟨j0, hj0⟩
    have hsq_pos : 0 < ∑ j : Fin M, (d1 j - d2 j) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero (sub_ne_zero.mpr hj0)⟩
    have hcoeff : 0 < t * (1 - t) / 2 := by nlinarith
    have hid :
        negLogDensity r (fun j => (1 - t) * d1 j + t * d2 j) +
            (t * (1 - t) / 2) * ∑ j : Fin M, (d1 j - d2 j) ^ 2 =
          (1 - t) * negLogDensity r d1 + t * negLogDensity r d2 := by
      unfold negLogDensity distResidualSSE
      have hpt : ∀ j : Fin M,
          (1 / 2 : ℝ) * (r j - ((1 - t) * d1 j + t * d2 j)) ^ 2 +
              (t * (1 - t) / 2) * (d1 j - d2 j) ^ 2 =
            (1 - t) * ((1 / 2 : ℝ) * (r j - d1 j) ^ 2) +
              t * ((1 / 2 : ℝ) * (r j - d2 j) ^ 2) := fun j => by ring
      have hsum_eq :
          ∑ j : Fin M, ((1 / 2 : ℝ) * (r j - ((1 - t) * d1 j + t * d2 j)) ^ 2 +
              (t * (1 - t) / 2) * (d1 j - d2 j) ^ 2) =
            ∑ j : Fin M, ((1 - t) * ((1 / 2 : ℝ) * (r j - d1 j) ^ 2) +
              t * ((1 / 2 : ℝ) * (r j - d2 j) ^ 2)) :=
        Finset.sum_congr rfl fun j _ => hpt j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_eq
      linarith
    nlinarith
  · refine ⟨?_, ?_⟩
    · intro dist hlo hhi
      have hzero : ∀ b0 : Fin 5,
          (∀ b : Fin 5, b ≠ b0 → caDistanceBin dist b = 0) →
          caDistanceBin dist b0 = 1 →
          ∑ b : Fin 5, caDistanceBin dist b = 1 := by
        intro b0 hne h1
        rw [Finset.sum_eq_single b0 (fun b _ hb => hne b hb)
          (fun h => absurd (Finset.mem_univ b0) h), h1]
      by_cases h3 : dist < 3
      · refine hzero 0 (fun b hb => ?_)
          (by unfold caDistanceBin; rw [if_pos]; left; norm_num; exact ⟨hlo, h3⟩)
        fin_cases b
        · exact absurd rfl hb
        all_goals
          unfold caDistanceBin; rw [if_neg]
          rintro (h | ⟨heq, h7⟩)
          · norm_num at h; linarith
          · first | exact absurd heq (by decide) | linarith
      · by_cases h4 : dist < 4
        · refine hzero 1 (fun b hb => ?_)
            (by unfold caDistanceBin; rw [if_pos]; left; norm_num; exact ⟨by linarith, h4⟩)
          fin_cases b
          · unfold caDistanceBin; rw [if_neg]
            rintro (h | ⟨heq, _⟩)
            · norm_num at h; linarith
            · exact absurd heq (by decide)
          · exact absurd rfl hb
          all_goals
            unfold caDistanceBin; rw [if_neg]
            rintro (h | ⟨heq, h7⟩)
            · norm_num at h; linarith
            · first | exact absurd heq (by decide) | linarith
        · by_cases h5 : dist < 5
          · refine hzero 2 (fun b hb => ?_)
              (by unfold caDistanceBin; rw [if_pos]; left; norm_num; exact ⟨by linarith, h5⟩)
            fin_cases b
            · unfold caDistanceBin; rw [if_neg]
              rintro (h | ⟨heq, _⟩)
              · norm_num at h; linarith
              · exact absurd heq (by decide)
            · unfold caDistanceBin; rw [if_neg]
              rintro (h | ⟨heq, _⟩)
              · norm_num at h; linarith
              · exact absurd heq (by decide)
            · exact absurd rfl hb
            all_goals
              unfold caDistanceBin; rw [if_neg]
              rintro (h | ⟨heq, h7⟩)
              · norm_num at h; linarith
              · first | exact absurd heq (by decide) | linarith
          · by_cases h6 : dist < 6
            · refine hzero 3 (fun b hb => ?_)
                (by unfold caDistanceBin; rw [if_pos]; left; norm_num; exact ⟨by linarith, h6⟩)
              fin_cases b
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · exact absurd rfl hb
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨_, h7⟩)
                · norm_num at h; linarith
                · linarith
            · refine hzero 4 (fun b hb => ?_) (by
                unfold caDistanceBin; rw [if_pos]
                rcases lt_or_eq_of_le hhi with h7 | h7
                · left; norm_num; exact ⟨by linarith, h7⟩
                · right; exact ⟨rfl, h7⟩)
              fin_cases b
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · unfold caDistanceBin; rw [if_neg]
                rintro (h | ⟨heq, _⟩)
                · norm_num at h; linarith
                · exact absurd heq (by decide)
              · exact absurd rfl hb
    · funext b
      fin_cases b <;> unfold caDistanceBin <;> norm_num

/-! ### Suite 4: Docking RMSD, Pose-Ranking & Cross-Docking Benchmark Audit (`Table 1`, `Sec. 3.1-3.2`) -/

theorem solution_docking_rmsd_and_ranking_benchmark_audit :
    -- 1. Sampling-ceiling theorem for pure pose re-rankers (RerankGAT vs PoseNetDiMa)
    (∀ pNative pCond : ℝ, 0 ≤ pNative → pCond ≤ 1 →
        overallAccuracy pNative pCond ≤ pNative) ∧
    -- 2. PDBbind General Set 4-fold CV exact conditional/unconditional decomposition (Sec. 3.1)
    (overallAccuracy pdbNative pdbSminaTop1Cond = 3894 / 10000 ∧
      overallAccuracy pdbNative pdbSminaTop5Cond = 5742 / 10000 ∧
      overallAccuracy pdbNative pdbRerankGATTop1Cond = 5148 / 10000 ∧
      pdbRerankGATTop1Cond - pdbSminaTop1Cond = 19 / 100 ∧
      overallAccuracy pdbNative pdbRerankGATTop1Cond -
        overallAccuracy pdbNative pdbSminaTop1Cond = 1254 / 10000 ∧
      pdbNativeHighR2 - pdbNativeLowR2 = 30 / 100 ∧
      pdbNativeHighR2 / pdbNativeLowR2 = 8 / 5) ∧
    -- 3. Cross-Docking Set exact gains & flat-Smina-Top1 reconciliation (Sec. 3.2, 3.2.1)
    (crossRerankGATTop5All - crossSminaTop5All = 13 / 100 ∧
      crossSminaTop5All / crossNative = 64 / 81 ∧
      crossRerankGATTop5All / crossNative = 77 / 81 ∧
      crossPoseNetTop1Cond - crossSminaTop1Cond = 35 / 100 ∧
      crossPoseNetTop1WithNativeCond - crossSminaTop1Cond = 42 / 100 ∧
      overallAccuracy crossNative crossSminaTop1Cond = 3807 / 10000 ∧
      overallAccuracy crossNative crossPoseNetTop1Cond = 6642 / 10000 ∧
      |overallAccuracy pdbNative pdbSminaTop1Cond -
        overallAccuracy crossNative crossSminaTop1Cond| = 87 / 10000 ∧
      |overallAccuracy pdbNative pdbSminaTop1Cond -
        overallAccuracy crossNative crossSminaTop1Cond| < 1 / 100) ∧
    -- 4. Table 1 target skewness (> 50% ligands in top 10 of 95 targets) & O(M^3) triplet combinatorics
    (table1Counts.length = 95 ∧
      table1Counts.sum = 4399 ∧
      table1Top10Counts.sum = 2229 ∧
      2 * table1Top10Counts.sum > table1Counts.sum ∧
      tripletCount 20 = 1140 ∧
      tripletCount 50 = 19600) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pNative pCond h0 h1
    unfold overallAccuracy
    nlinarith
  · unfold overallAccuracy pdbNative pdbSminaTop1Cond pdbSminaTop5Cond
      pdbRerankGATTop1Cond pdbNativeHighR2 pdbNativeLowR2
    norm_num
  · unfold overallAccuracy pdbNative pdbSminaTop1Cond crossNative
      crossSminaTop5All crossRerankGATTop5All crossSminaTop1Cond
      crossPoseNetTop1Cond crossPoseNetTop1WithNativeCond
    norm_num
  · decide

/-! ### Suite 5: Verbatim Published Errata Audit (`arXiv:2008.12027`, `main.tex`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Eqs. 4 & 6, L411 & L422): unconstrained signed distance readout admits d_uv < 0,
    -- while restricting shared uVec >= 0 forces Eq. (4) attention alpha_uv >= 1/2 universally;
    -- independent entrywise readout also violates the triangle inequality
    ((∃ (uVec z : Fin 1 → ℝ), (∀ k, 0 ≤ z k) ∧ dot uVec z < 0) ∧
      (∀ (H : ℕ) (uVec : Fin H → ℝ),
        ((∀ z : Fin H → ℝ, (∀ k, 0 ≤ z k) → 0 ≤ dot uVec z) ↔ (∀ k, 0 ≤ uVec k))) ∧
      (∀ {N H B : ℕ} (uVec : Fin H → ℝ) (Pa : Matrix (Fin H) (Fin H) ℝ)
          (Pb : Matrix (Fin H) (Fin B) ℝ) (c : Fin N → Fin H → ℝ)
          (b : Fin N → Fin N → Fin B → ℝ) (u v : Fin N),
          (∀ k, 0 ≤ uVec k) → (1 / 2 : ℝ) ≤ globalAttn uVec Pa Pb c b u v) ∧
      ¬ ((3 : ℝ) ≤ 1 + 1)) ∧
    -- Erratum 2 (Sec. 2.2 L225 vs Table 1 L242-336): 95 targets sum to 4399 (mean 46.3053 > 46),
    -- contradicting stated 4500 total and 45 average (95 * 45 = 4275, 4500 / 95 > 47)
    (table1Counts.length = 95 ∧
      table1Counts.sum = 4399 ∧
      table1Counts.sum ≠ 4500 ∧
      (46 : ℝ) < (table1Counts.sum : ℝ) / 95 ∧
      (table1Counts.sum : ℝ) / 95 ≠ 45 ∧
      95 * 45 = 4275 ∧
      4399 - 95 * 45 = 124 ∧
      4500 - 95 * 45 = 225 ∧
      (47 : ℝ) < (4500 : ℝ) / 95) ∧
    -- Erratum 3 (Sec. 2.4.2 Training, L426-430): commented legacy BCE log(1 - d_uv) fails real
    -- domain for all physical distances d >= 2 A, and unparenthesized -a + b != -(a + b)
    ((∀ d : ℝ, 2 ≤ d → 1 - d < 0) ∧
      -(1 : ℝ) + 1 ≠ -((1 : ℝ) + 1)) ∧
    -- Erratum 4 (Sec. 2.4.3 Eq. 7, L445-449): unnormalized Gaussian kernel differs from product
    -- of M unit-variance normal PDFs by exact factor (sqrt(2 pi))^M > 1 for every M >= 1
    ((∀ {M : ℕ} (r d : Fin M → ℝ),
        atomicDensity r d = (Real.sqrt (2 * Real.pi)) ^ M * normPdfProd r d) ∧
      (∀ {M : ℕ} (r d : Fin M → ℝ), 0 < M → normPdfProd r d < atomicDensity r d)) ∧
    -- Erratum 5 (Sec. 2.4.2 L400-402 Eq. 3 & Sec. 2.3 L352): prose (W0, W1, W2) weight mapping
    -- disagrees strictly with Eq. (3) (W2, W0, W1) on a 2D witness (1 != 0), and [0, 2) A is unbinned
    ((let W0 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
      let W1 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
      let W2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
      let adj : Fin 2 → Fin 2 → Prop := fun v u => v = 0 ∧ u = 1
      let F : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ => ![1, 0]
      let hL : Fin 2 → Fin 2 → ℝ := fun i => if i = 0 then ![1, 0] else ![0, 1]
      localEnvVec W0 W2 W1 adj F hL 0 0 = 1 ∧
      localEnvVecProse W0 W1 W2 adj F hL 0 0 = 0 ∧
      localEnvVec W0 W2 W1 adj F hL 0 ≠ localEnvVecProse W0 W1 W2 adj F hL 0) ∧
      ((1 : ℝ) < 7 ∧ caDistanceBin 1 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, by norm_num⟩
    · refine ⟨![(-1 : ℝ)], ![(1 : ℝ)], ?_, ?_⟩
      · intro k; fin_cases k; norm_num
      · unfold dot; simp
    · intro H uVec
      constructor
      · intro hpos k
        have hk := hpos (fun j => if j = k then 1 else 0) (fun j => by split_ifs <;> norm_num)
        unfold dot at hk
        simpa using hk
      · intro hu z hz
        unfold dot
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (hz k)
    · intro N H B uVec Pa Pb c b u v hu
      unfold globalAttn
      have hdot : 0 ≤ dot uVec (reluVec (fun k =>
          matVec Pa (c u) k + matVec Pa (c v) k + matVec Pb (b u v) k)) := by
        unfold dot reluVec relu
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (le_max_left 0 _)
      have hs0 : sigmoid 0 = 1 / 2 := (sigmoid_bounds 0).2.2.2
      rw [← hs0]
      rcases lt_or_eq_of_le hdot with hlt | heq
      · exact le_of_lt (sigmoid_strictMono hlt)
      · rw [heq]
  · have hlen : table1Counts.length = 95 := by decide
    have hsum : table1Counts.sum = 4399 := by decide
    rw [hlen, hsum]
    norm_num
  · exact ⟨fun d hd => by linarith, by norm_num⟩
  · have hratio : ∀ {M : ℕ} (r d : Fin M → ℝ),
        atomicDensity r d = (Real.sqrt (2 * Real.pi)) ^ M * normPdfProd r d := by
      intro M r d
      unfold atomicDensity normPdfProd normPdfUnit
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpi : 0 < Real.sqrt (2 * Real.pi) :=
        Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
      have hpow : (Real.sqrt (2 * Real.pi)) ^ M * ((Real.sqrt (2 * Real.pi))⁻¹) ^ M = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hpi), one_pow]
      calc
        ∏ j : Fin M, Real.exp (-(1 / 2 : ℝ) * (r j - d j) ^ 2)
            = 1 * ∏ j : Fin M, Real.exp (-(1 / 2 : ℝ) * (r j - d j) ^ 2) := (one_mul _).symm
        _ = ((Real.sqrt (2 * Real.pi)) ^ M * ((Real.sqrt (2 * Real.pi))⁻¹) ^ M) *
              ∏ j : Fin M, Real.exp (-(1 / 2 : ℝ) * (r j - d j) ^ 2) := by rw [hpow]
        _ = (Real.sqrt (2 * Real.pi)) ^ M *
              (((Real.sqrt (2 * Real.pi))⁻¹) ^ M *
                ∏ j : Fin M, Real.exp (-(1 / 2 : ℝ) * (r j - d j) ^ 2)) := by ring
    refine ⟨hratio, ?_⟩
    intro M r d hM
    rw [hratio r d]
    have hgt1 : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
      have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [Real.lt_sqrt zero_le_one]
      linarith
    have hpow_gt1 : (1 : ℝ) < (Real.sqrt (2 * Real.pi)) ^ M :=
      one_lt_pow₀ hgt1 (Nat.ne_of_gt hM)
    have hpdf_pos : 0 < normPdfProd r d := by
      unfold normPdfProd normPdfUnit
      exact Finset.prod_pos fun j _ =>
        mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [Real.pi_pos]))) (Real.exp_pos _)
    nlinarith
  · refine ⟨?_, ?_⟩
    · dsimp only
      have h1 : localEnvVec (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ)
          (![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ)
          (![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ)
          (fun (v u : Fin 2) => v = 0 ∧ u = 1) (fun _ _ => ![1, 0])
          (fun (i : Fin 2) => if i = 0 then ![1, 0] else ![0, 1]) 0 0 = 1 := by
        unfold localEnvVec hadamard matVec
        have hf : Finset.univ.filter (fun u : Fin 2 => (0 : Fin 2) = 0 ∧ u = 1) = {1} := by
          ext u; fin_cases u <;> simp
        rw [hf]
        dsimp only
        rw [Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num
      have h0 : localEnvVecProse (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ)
          (![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ)
          (![![1, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ)
          (fun (v u : Fin 2) => v = 0 ∧ u = 1) (fun _ _ => ![1, 0])
          (fun (i : Fin 2) => if i = 0 then ![1, 0] else ![0, 1]) 0 0 = 0 := by
        unfold localEnvVecProse hadamard matVec
        have hf : Finset.univ.filter (fun u : Fin 2 => (0 : Fin 2) = 0 ∧ u = 1) = {1} := by
          ext u; fin_cases u <;> simp
        rw [hf]
        dsimp only
        rw [Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num
      refine ⟨h1, h0, ?_⟩
      intro heq
      have hc := congr_fun heq (0 : Fin 2)
      linarith
    · refine ⟨by norm_num, ?_⟩
      funext b
      fin_cases b <;> unfold caDistanceBin <;> norm_num

end

end BioProblems.FlexibleDockingGCNNGeometry
