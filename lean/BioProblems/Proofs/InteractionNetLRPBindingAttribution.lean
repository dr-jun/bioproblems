import BioProblems.Statements.InteractionNetLRPBindingAttribution

/-!
# Formal Proofs for Layer-wise Relevance Propagation of InteractionNet

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and auditing
H. Cho, E. K. Lee & I. S. Choi (2020), *Scientific Reports* 10:21155, PMC7713352,
PMID:33273642, DOI:10.1038/s41598-020-78169-6:

1. `solution_bipartite_adjacency_algebra_and_1kav_symmetry_collapse`
2. `solution_interactionnet_equivariance_invariance_and_eq6_erratum`
3. `solution_lrp0_conservation_bias_absorption_and_embedding_omission_audit`
4. `solution_lrp_eps_leakage_pole_erratum_and_sign_stabilized_repair`
5. `solution_lrp_gamma_positivity_pole_audit_and_zplus_convergence`
6. `solution_residual_gnn_and_pooling_lrp_conservation_and_transfer`
7. `solution_homogeneous_relu_lrp0_gradient_times_input_and_euler`
-/

namespace BioProblems.InteractionNetLRPBindingAttribution

noncomputable section

open Matrix Finset

/-! ### Helper lemmas: ReLU, weight parts, permutations, and sum swaps -/

private lemma relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_left 0 x

private lemma relu_of_pos {x : ℝ} (hx : 0 < x) : relu x = x :=
  max_eq_right hx.le

private lemma relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

private lemma relu_smul {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  unfold relu
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

private lemma wPos_nonneg (w : ℝ) : 0 ≤ wPos w :=
  le_max_left 0 w

private lemma wNeg_nonneg (w : ℝ) : 0 ≤ wNeg w :=
  le_max_left 0 (-w)

private lemma w_eq_wPos_sub_wNeg (w : ℝ) : w = wPos w - wNeg w := by
  unfold wPos wNeg
  by_cases hw : 0 ≤ w
  · rw [max_eq_right hw, max_eq_left (by linarith)]; ring
  · push Not at hw
    rw [max_eq_left hw.le, max_eq_right (by linarith)]; ring

private lemma lrpGammaWeight_eq_parts (γ w : ℝ) :
    lrpGammaWeight γ w = (1 + γ) * wPos w - wNeg w := by
  unfold lrpGammaWeight
  have h := w_eq_wPos_sub_wNeg w
  linarith

private lemma lrpGammaWeight_of_nonneg {w : ℝ} (γ : ℝ) (hw : 0 ≤ w) :
    lrpGammaWeight γ w = (1 + γ) * w := by
  unfold lrpGammaWeight wPos
  rw [max_eq_right hw]
  ring

private lemma lrpGammaWeight_of_nonpos {w : ℝ} (γ : ℝ) (hw : w ≤ 0) :
    lrpGammaWeight γ w = w := by
  unfold lrpGammaWeight wPos
  rw [max_eq_left hw]
  ring

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d := by
  calc
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d
        = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, F a b c d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, F a b c d := Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ d : δ, ∑ b : β, F a b c d := by
          refine Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

private lemma permAdj_mul_permRows {α : Type*} [Fintype α] {d : ℕ}
    (π : Equiv.Perm α) (A : Matrix α α ℝ) (X : Matrix α (Fin d) ℝ) :
    permAdj π A * permRows π X = permRows π (A * X) := by
  ext i f
  simp only [Matrix.mul_apply, permAdj, permRows]
  exact Equiv.sum_comp π (fun j => A (π i) j * X j f)

private lemma permRows_mul_right {α : Type*} {d1 d2 : ℕ}
    (π : Equiv.Perm α) (X : Matrix α (Fin d1) ℝ) (W : Matrix (Fin d1) (Fin d2) ℝ) :
    permRows π X * W = permRows π (X * W) := by
  ext i f
  simp [Matrix.mul_apply, permRows]

private lemma permRows_affineRow {α : Type*} {d1 d2 : ℕ}
    (π : Equiv.Perm α) (X : Matrix α (Fin d1) ℝ)
    (W : Matrix (Fin d1) (Fin d2) ℝ) (b : Fin d2 → ℝ) :
    affineRow (permRows π X) W b = permRows π (affineRow X W b) := by
  ext i k
  simp [affineRow, permRows, Matrix.mul_apply]

private lemma permRows_reluMat {α β : Type*}
    (π : Equiv.Perm α) (M : Matrix α β ℝ) :
    reluMat (permRows π M) = permRows π (reluMat M) := by
  ext i j
  rfl

private lemma nodeEmbed_permEquiv {α : Type*} {d0 d1 d : ℕ}
    (π : Equiv.Perm α) (X : Matrix α (Fin d0) ℝ)
    (W1 : Matrix (Fin d0) (Fin d1) ℝ) (b1 : Fin d1 → ℝ)
    (W2 : Matrix (Fin d1) (Fin d) ℝ) (b2 : Fin d → ℝ) :
    nodeEmbed (permRows π X) W1 b1 W2 b2 = permRows π (nodeEmbed X W1 b1 W2 b2) := by
  unfold nodeEmbed
  rw [permRows_affineRow, permRows_reluMat, permRows_affineRow, permRows_reluMat]

private lemma covConv_permEquiv {α : Type*} [Fintype α] {d : ℕ}
    (π : Equiv.Perm α) (A_C : Matrix α α ℝ) (X_NE : Matrix α (Fin d) ℝ)
    (W_C : Matrix (Fin d) (Fin d) ℝ) :
    covConv (permAdj π A_C) (permRows π X_NE) W_C =
      permRows π (covConv A_C X_NE W_C) := by
  unfold covConv
  rw [permAdj_mul_permRows, permRows_mul_right, permRows_reluMat]
  ext i f
  rfl

private lemma ncConv_permEquiv {α : Type*} [Fintype α] {d : ℕ}
    (π : Equiv.Perm α) (A_NC : Matrix α α ℝ) (X_C : Matrix α (Fin d) ℝ)
    (W_NC : Matrix (Fin d) (Fin d) ℝ) :
    ncConv (permAdj π A_NC) (permRows π X_C) W_NC =
      permRows π (ncConv A_NC X_C W_NC) := by
  unfold ncConv
  rw [permAdj_mul_permRows, permRows_mul_right, permRows_reluMat]
  ext i f
  rfl

private lemma globalSumPool_permInv {α : Type*} [Fintype α] {d : ℕ}
    (π : Equiv.Perm α) (X : Matrix α (Fin d) ℝ) :
    globalSumPool (permRows π X) = globalSumPool X := by
  ext f
  simp only [globalSumPool, permRows]
  exact Equiv.sum_comp π (fun i => X i f)

private lemma affineRow_smul_zero {β : Type*} {a b : ℕ} {c : ℝ}
    (M : Matrix β (Fin a) ℝ) (W : Matrix (Fin a) (Fin b) ℝ) :
    affineRow (c • M) W 0 = c • affineRow M W 0 := by
  ext i k
  simp [affineRow, Matrix.smul_mul]

private lemma reluMat_smul {β γ : Type*} {c : ℝ} (hc : 0 ≤ c) (M : Matrix β γ ℝ) :
    reluMat (c • M) = c • reluMat M := by
  ext i j
  exact relu_smul hc (M i j)

private lemma lrp0_aug_conservation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ)
    (hnz : ∀ k, preActAff a W b k ≠ 0) :
    lrp0Bias a W b R + ∑ j : ι, lrp0 a W b R j = ∑ k : κ, R k := by
  unfold lrp0Bias lrp0
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hnz k
  have hsum : ∑ j : ι, (a j * W j k / preActAff a W b k) * R k =
      (preActLin a W k / preActAff a W b k) * R k := by
    unfold preActLin
    rw [← Finset.sum_mul, ← Finset.sum_div]
  rw [hsum]
  have hnum : b k + preActLin a W k = preActAff a W b k := rfl
  calc
    b k / preActAff a W b k * R k + preActLin a W k / preActAff a W b k * R k
        = ((b k + preActLin a W k) / preActAff a W b k) * R k := by ring
    _ = (preActAff a W b k / preActAff a W b k) * R k := by rw [hnum]
    _ = R k := by rw [div_self hk, one_mul]

private lemma lrpGlobalPool_total {α : Type*} [Fintype α] {d : ℕ}
    (X_NC : Matrix α (Fin d) ℝ) (R_GP : Fin d → ℝ)
    (hZero : ∀ f, globalSumPool X_NC f = 0 → R_GP f = 0) :
    ∑ i : α, atomAttribution (lrpGlobalPool X_NC R_GP) i = ∑ f : Fin d, R_GP f := by
  unfold atomAttribution lrpGlobalPool
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hgp : globalSumPool X_NC f = 0
  · simp [hgp, hZero f hgp]
  · simp only [hgp, ↓reduceIte]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    change (globalSumPool X_NC f / globalSumPool X_NC f) * R_GP f = R_GP f
    rw [div_self hgp, one_mul]

/-! ### Theorem 1: Bipartite adjacency algebra & PDB 1KAV symmetry collapse (Eq. 1) -/

/-- **Theorem 1 (Bipartite Adjacency Algebra & PDB 1KAV Symmetry-Collapse Audit, Eq. 1)**:
    1. `adjC` is symmetric when `A_LL, A_PP` are symmetric; `adjNC_weighted` is symmetric with
       zero diagonal and entrywise Hadamard-disjoint from `adjC`.
    2. Published Eq. (1) / Par. 7 all-ones `adjNC_allOnes nL nP` satisfies the exact cubic
       minimal identity `A_[NC]^3 = (nL * nP) • A_[NC]` and collapses `A_[NC] * X` to a single
       constant row across all ligand atoms and a single constant row across all protein atoms.
    3. **PDB 1KAV Automorphism Indistinguishability**: Under published all-ones `A_[NC]`, any
       ligand covalent-graph automorphism preserving ligand node features produces strictly
       identical post-NC embeddings and strictly identical pooled LRP atom attributions on
       automorphic atoms (making discrimination of the buried vs. solvent-exposed symmetric
       phosphate groups of ChEMBL1161222 in PDB 1KAV mathematically impossible without spatial
       distance weighting).
    4. **Distance-Weighted Repair**: Replacing all-ones `A_[NC]` with distance-weighted
       `adjNC_weighted witnessA_LP` strictly breaks the symmetry (`1/10 < 2/5` pooled LRP
       attribution for solvent-exposed vs. pocket-buried ligand atom). -/
theorem solution_bipartite_adjacency_algebra_and_1kav_symmetry_collapse :
    (∀ {nL nP : ℕ} (A_LL : Matrix (Fin nL) (Fin nL) ℝ) (A_PP : Matrix (Fin nP) (Fin nP) ℝ)
        (A_LP : Matrix (Fin nL) (Fin nP) ℝ),
      (A_LLᵀ = A_LL ∧ A_PPᵀ = A_PP → (adjC A_LL A_PP)ᵀ = adjC A_LL A_PP) ∧
      (adjNC_weighted A_LP)ᵀ = adjNC_weighted A_LP ∧
      (∀ i, adjNC_weighted A_LP i i = 0) ∧
      (∀ i j, adjC A_LL A_PP i j * adjNC_weighted A_LP i j = 0)) ∧
    (∀ (nL nP : ℕ),
      adjNC_allOnes nL nP * adjNC_allOnes nL nP * adjNC_allOnes nL nP =
        ((nL * nP : ℕ) : ℝ) • adjNC_allOnes nL nP) ∧
    (∀ {nL nP d : ℕ} (X : Matrix (Fin nL ⊕ Fin nP) (Fin d) ℝ),
      (∀ (i1 i2 : Fin nL) (f : Fin d),
        (adjNC_allOnes nL nP * X) (Sum.inl i1) f = (adjNC_allOnes nL nP * X) (Sum.inl i2) f) ∧
      (∀ (p1 p2 : Fin nP) (f : Fin d),
        (adjNC_allOnes nL nP * X) (Sum.inr p1) f = (adjNC_allOnes nL nP * X) (Sum.inr p2) f)) ∧
    (∀ {nL nP d0 d1 d : ℕ} (σ : Equiv.Perm (Fin nL))
        (A_LL : Matrix (Fin nL) (Fin nL) ℝ) (A_PP : Matrix (Fin nP) (Fin nP) ℝ)
        (X : Matrix (Fin nL ⊕ Fin nP) (Fin d0) ℝ)
        (W1 : Matrix (Fin d0) (Fin d1) ℝ) (b1 : Fin d1 → ℝ)
        (W2 : Matrix (Fin d1) (Fin d) ℝ) (b2 : Fin d → ℝ)
        (W_C W_NC : Matrix (Fin d) (Fin d) ℝ) (R_GP : Fin d → ℝ),
      (∀ i j, A_LL (σ i) (σ j) = A_LL i j) →
      (∀ i f, X (Sum.inl (σ i)) f = X (Sum.inl i) f) →
      let X_NE := nodeEmbed X W1 b1 W2 b2
      let X_C  := covConv (adjC A_LL A_PP) X_NE W_C
      let X_NC := ncConv (adjNC_allOnes nL nP) X_C W_NC
      (∀ i f, X_NC (Sum.inl (σ i)) f = X_NC (Sum.inl i) f) ∧
      (∀ i, atomAttribution (lrpGlobalPool X_NC R_GP) (Sum.inl (σ i)) =
            atomAttribution (lrpGlobalPool X_NC R_GP) (Sum.inl i))) ∧
    (let X_C := covConv (adjC witnessA_LL witnessA_PP) witnessX witnessW1
     let X_NC_w := ncConv (adjNC_weighted witnessA_LP) X_C witnessW1
     atomAttribution (lrpGlobalPool X_NC_w ![1]) (Sum.inl 1) = 1 / 10 ∧
     atomAttribution (lrpGlobalPool X_NC_w ![1]) (Sum.inl 0) = 2 / 5 ∧
     atomAttribution (lrpGlobalPool X_NC_w ![1]) (Sum.inl 1) <
       atomAttribution (lrpGlobalPool X_NC_w ![1]) (Sum.inl 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro nL nP A_LL A_PP A_LP
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨hLL, hPP⟩
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [adjC]
      · exact congrFun (congrFun hLL i) j
      · exact congrFun (congrFun hPP i) j
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [adjNC_weighted]
    · intro i
      rcases i with i | i <;> simp [adjNC_weighted]
    · intro i j
      rcases i with i | i <;> rcases j with j | j <;> simp [adjC, adjNC_weighted]
  · intro nL nP
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
    simp [adjNC_allOnes, adjNC_weighted, onesMat, Matrix.mul_apply, Fintype.sum_sum_type,
      Nat.cast_mul, mul_comm]
  · intro nL nP d X
    constructor
    · intro i1 i2 f
      simp [adjNC_allOnes, adjNC_weighted, onesMat, Matrix.mul_apply, Fintype.sum_sum_type]
    · intro p1 p2 f
      simp [adjNC_allOnes, adjNC_weighted, onesMat, Matrix.mul_apply, Fintype.sum_sum_type]
  · intro nL nP d0 d1 d σ A_LL A_PP X W1 b1 W2 b2 W_C W_NC R_GP hAut hFeat
    dsimp only
    set π := liftLigandPerm (nP := nP) σ
    have hX_inv : permRows π X = X := by
      ext i f
      rcases i with i | p
      · exact hFeat i f
      · rfl
    have hAC_inv : permAdj π (adjC A_LL A_PP) = adjC A_LL A_PP := by
      ext i j
      rcases i with i | p <;> rcases j with j | q
      · simpa [π, liftLigandPerm, permAdj, adjC] using hAut i j
      · simp [π, liftLigandPerm, permAdj, adjC]
      · simp [π, liftLigandPerm, permAdj, adjC]
      · simp [π, liftLigandPerm, permAdj, adjC]
    have hANC_inv : permAdj π (adjNC_allOnes nL nP) = adjNC_allOnes nL nP := by
      ext i j
      rcases i with i | p <;> rcases j with j | q <;>
      simp [π, liftLigandPerm, permAdj, adjNC_allOnes, adjNC_weighted, onesMat]
    have hXNE_inv : permRows π (nodeEmbed X W1 b1 W2 b2) = nodeEmbed X W1 b1 W2 b2 := by
      rw [← nodeEmbed_permEquiv, hX_inv]
    have hXC_inv : permRows π (covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C) =
        covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C := by
      rw [← covConv_permEquiv, hAC_inv, hXNE_inv]
    have hXNC_inv : permRows π
        (ncConv (adjNC_allOnes nL nP)
          (covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C) W_NC) =
        ncConv (adjNC_allOnes nL nP)
          (covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C) W_NC := by
      rw [← ncConv_permEquiv, hANC_inv, hXC_inv]
    have hEq : ∀ i f,
        ncConv (adjNC_allOnes nL nP)
          (covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C) W_NC (Sum.inl (σ i)) f =
        ncConv (adjNC_allOnes nL nP)
          (covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C) W_NC (Sum.inl i) f := by
      intro i f
      exact congrFun (congrFun hXNC_inv (Sum.inl i)) f
    refine ⟨hEq, ?_⟩
    intro i
    unfold atomAttribution lrpGlobalPool
    refine Finset.sum_congr rfl ?_
    intro f _
    rw [hEq i f]
  · dsimp only
    have h1 :
        atomAttribution
          (lrpGlobalPool
            (ncConv (adjNC_weighted witnessA_LP)
              (covConv (adjC witnessA_LL witnessA_PP) witnessX witnessW1) witnessW1)
            ![1]) (Sum.inl 1) = 1 / 10 := by
      simp [atomAttribution, lrpGlobalPool, globalSumPool, ncConv, covConv, adjC, adjNC_weighted,
        witnessA_LL, witnessA_PP, witnessA_LP, witnessX, witnessW1, reluMat, relu,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      norm_num
    have h0 :
        atomAttribution
          (lrpGlobalPool
            (ncConv (adjNC_weighted witnessA_LP)
              (covConv (adjC witnessA_LL witnessA_PP) witnessX witnessW1) witnessW1)
            ![1]) (Sum.inl 0) = 2 / 5 := by
      simp [atomAttribution, lrpGlobalPool, globalSumPool, ncConv, covConv, adjC, adjNC_weighted,
        witnessA_LL, witnessA_PP, witnessA_LP, witnessX, witnessW1, reluMat, relu,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      norm_num
    exact ⟨h1, h0, by linarith⟩

/-! ### Theorem 2: Equivariance, invariance, covalent pose blindness & Eq. (6) erratum -/

/-- **Theorem 2 (InteractionNet Equivariance, Invariance, Pose Blindness & Eq. 6 Erratum)**:
    1. **Layer-wise nonnegativity & residual monotonicity**: Every hidden state satisfies
       `0 ≤ X_NE ≤ X_C ≤ X_NC`, `0 ≤ X_GP`, and `0 ≤ X_FC`.
    2. **Exact Permutation Equivariance & Invariance**: Eqs. (2)–(4) are strictly equivariant
       under every atom permutation `π ∈ Equiv.Perm α`, while Eq. (5) sum pooling and the full
       repaired InteractionNet_[C-NC] readout are strictly permutation-invariant.
    3. **Covalent-Only Pose Blindness (Table 1 Explanation)**: Without CV_[NC], the pooled
       molecular vector of InteractionNet_[C] decomposes strictly additively into independent
       ligand and protein subgraph pools, completely blind to 3D intermolecular pose.
    4. **Confirmed Published Erratum 1 (Eq. 6 LHS Variable Collision)**: Eq. (6) prints `X_NC`
       on the LHS (colliding with Eq. 4's `N × d` atom matrix); for every complex with
       `nL ≥ 1, nP ≥ 1`, `N = nL + nP ≥ 2 ≠ 1` (dimensional mismatch), and even in the
       1D scalar case `eq6ScalarRHS 1 1 1 1 0 = 2 ≠ 1` refutes self-consistency. -/
theorem solution_interactionnet_equivariance_invariance_and_eq6_erratum :
    (∀ {α : Type*} [Fintype α] {d0 d1 d dFC dOut : ℕ}
        (p : InteractionNetParams d0 d1 d dFC dOut)
        (A_C A_NC : Matrix α α ℝ) (X : Matrix α (Fin d0) ℝ),
      let X_NE := nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2
      let X_C  := covConv A_C X_NE p.W_C
      let X_NC := ncConv A_NC X_C p.W_NC
      (∀ i f, 0 ≤ X_NE i f ∧ X_NE i f ≤ X_C i f ∧ X_C i f ≤ X_NC i f) ∧
      (∀ f, 0 ≤ globalSumPool X_NC f) ∧
      (∀ o, 0 ≤ interactionNet_CNC p A_C A_NC X o)) ∧
    (∀ {α : Type*} [Fintype α] {d0 d1 d dFC dOut : ℕ}
        (p : InteractionNetParams d0 d1 d dFC dOut)
        (π : Equiv.Perm α) (A_C A_NC : Matrix α α ℝ) (X : Matrix α (Fin d0) ℝ),
      interactionNet_CNC p (permAdj π A_C) (permAdj π A_NC) (permRows π X) =
        interactionNet_CNC p A_C A_NC X) ∧
    (∀ {nL nP d0 d1 d : ℕ}
        (A_LL : Matrix (Fin nL) (Fin nL) ℝ) (A_PP : Matrix (Fin nP) (Fin nP) ℝ)
        (X_L : Matrix (Fin nL) (Fin d0) ℝ) (X_P : Matrix (Fin nP) (Fin d0) ℝ)
        (W1 : Matrix (Fin d0) (Fin d1) ℝ) (b1 : Fin d1 → ℝ)
        (W2 : Matrix (Fin d1) (Fin d) ℝ) (b2 : Fin d → ℝ)
        (W_C : Matrix (Fin d) (Fin d) ℝ) (f : Fin d),
      let X : Matrix (Fin nL ⊕ Fin nP) (Fin d0) ℝ := Sum.elim X_L X_P
      globalSumPool (covConv (adjC A_LL A_PP) (nodeEmbed X W1 b1 W2 b2) W_C) f =
        globalSumPool (covConv A_LL (nodeEmbed X_L W1 b1 W2 b2) W_C) f +
        globalSumPool (covConv A_PP (nodeEmbed X_P W1 b1 W2 b2) W_C) f) ∧
    ((∀ {nL nP : ℕ}, 1 ≤ nL → 1 ≤ nP → Fintype.card (Fin nL ⊕ Fin nP) ≠ 1) ∧
      eq6ScalarRHS 1 1 1 1 0 = 2 ∧ eq6ScalarRHS 1 1 1 1 0 ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ d0 d1 d dFC dOut p A_C A_NC X
    dsimp only
    have hMono : ∀ i f,
        0 ≤ nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2 i f ∧
        nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2 i f ≤
          covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C i f ∧
        covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C i f ≤
          ncConv A_NC (covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C) p.W_NC i f := by
      intro i f
      refine ⟨relu_nonneg _, ?_, ?_⟩
      · simp only [covConv, Matrix.add_apply, reluMat]
        linarith [relu_nonneg ((A_C * nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2 * p.W_C) i f)]
      · simp only [ncConv, Matrix.add_apply, reluMat]
        linarith [relu_nonneg ((A_NC * covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C * p.W_NC) i f)]
    refine ⟨hMono, ?_, ?_⟩
    · intro f
      unfold globalSumPool
      exact Finset.sum_nonneg fun i _ =>
        le_trans (hMono i f).1 (le_trans (hMono i f).2.1 (hMono i f).2.2)
    · intro o
      unfold interactionNet_CNC fcReadout reluVec
      exact relu_nonneg _
  · intro α _ d0 d1 d dFC dOut p π A_C A_NC X
    unfold interactionNet_CNC
    dsimp only
    rw [nodeEmbed_permEquiv, covConv_permEquiv, ncConv_permEquiv, globalSumPool_permInv]
  · intro nL nP d0 d1 d A_LL A_PP X_L X_P W1 b1 W2 b2 W_C f
    dsimp only
    set X : Matrix (Fin nL ⊕ Fin nP) (Fin d0) ℝ := Sum.elim X_L X_P
    have hNEL : ∀ l g,
        nodeEmbed X W1 b1 W2 b2 (Sum.inl l) g =
          nodeEmbed X_L W1 b1 W2 b2 l g := by
      intro l g
      unfold nodeEmbed reluMat affineRow
      simp only [Matrix.mul_apply]
      rfl
    have hNEP : ∀ p g,
        nodeEmbed X W1 b1 W2 b2 (Sum.inr p) g =
          nodeEmbed X_P W1 b1 W2 b2 p g := by
      intro p g
      unfold nodeEmbed reluMat affineRow
      simp only [Matrix.mul_apply]
      rfl
    unfold globalSumPool
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [covConv, Matrix.add_apply, reluMat, hNEL]
      congr 2
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hBlock :
          (adjC A_LL A_PP * nodeEmbed X W1 b1 W2 b2) (Sum.inl l) g =
            (A_LL * nodeEmbed X_L W1 b1 W2 b2) l g := by
        simp [Matrix.mul_apply, Fintype.sum_sum_type, adjC, hNEL]
      rw [hBlock]
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [covConv, Matrix.add_apply, reluMat, hNEP]
      congr 2
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hBlock :
          (adjC A_LL A_PP * nodeEmbed X W1 b1 W2 b2) (Sum.inr p) g =
            (A_PP * nodeEmbed X_P W1 b1 W2 b2) p g := by
        simp [Matrix.mul_apply, Fintype.sum_sum_type, adjC, hNEP]
      rw [hBlock]
  · refine ⟨?_, ?_, ?_⟩
    · intro nL nP hL hP
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · unfold eq6ScalarRHS relu; norm_num
    · unfold eq6ScalarRHS relu; norm_num

/-! ### Theorem 3: LRP-0 conservation, bias absorption & Methods Par. 26 omission audit -/

/-- **Theorem 3 (LRP-0 Conservation, Bias Absorption & Methods Par. 26 Omission Audit, Eq. 7)**:
    1. **Exact Augmented Conservation**: Including the bias unit `j = 0`, LRP-0 satisfies
       `lrp0Bias + ∑ j, lrp0_j = ∑ k, R_k` whenever every affine pre-activation is nonzero.
    2. **Neuron-Only Deficit & Bias-Free Conservation**: Neuron relevance sum equals
       `(∑ k, R_k) - lrp0Bias`, yielding exact neuron-only conservation iff bias absorption
       vanishes (automatically satisfied when `b = 0`), plus invariance under nonzero activation
       rescaling `a ↦ c • a`.
    3. **Confirmed Published Erratum 2 (Methods Par. 26 Node-Embedding Omission Audit)**:
       - *Sufficiency*: When an atom-wise node-embedding layer is bias-free (`b = 0`), every
         individual atom's total attribution is strictly unchanged before vs. after propagation.
       - *Refutation under Eq. (2)'s nonzero bias (`b ≠ 0`)*: On a concrete 2-atom witness with
         equal post-embedding attributions (`1 = 1`), propagating backward through a biased
         node-embedding layer yields strictly unequal atom attributions `1/2` and `3/4`,
         distorting both total conservation and relative atomic rankings. -/
theorem solution_lrp0_conservation_bias_absorption_and_embedding_omission_audit :
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
        (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ),
      (∀ k, preActAff a W b k ≠ 0) →
      lrp0Bias a W b R + ∑ j : ι, lrp0 a W b R j = ∑ k : κ, R k ∧
      ∑ j : ι, lrp0 a W b R j = (∑ k : κ, R k) - lrp0Bias a W b R) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
        (a : ι → ℝ) (W : ι → κ → ℝ) (R : κ → ℝ) (c : ℝ),
      (∀ k, preActLin a W k ≠ 0) →
      c ≠ 0 →
      ∑ j : ι, lrp0 a W 0 R j = ∑ k : κ, R k ∧
      lrp0 (fun j => c * a j) W 0 R = lrp0 a W 0 R) ∧
    (∀ {α : Type*} {dIn dOut : ℕ}
        (X : Matrix α (Fin dIn) ℝ) (W : Matrix (Fin dIn) (Fin dOut) ℝ)
        (R_out : Matrix α (Fin dOut) ℝ),
      (∀ i k, preActLin (X i) (fun j' k' => W j' k') k ≠ 0) →
      ∀ i, atomAttribution (atomWiseLRP0 X W 0 R_out) i = atomAttribution R_out i) ∧
    (let X_emb : Matrix (Fin 2) (Fin 1) ℝ := !![1; 3]
     let W_emb : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let b_emb : Fin 1 → ℝ := ![1]
     let R_out : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
     atomAttribution R_out 0 = atomAttribution R_out 1 ∧
     atomAttribution (atomWiseLRP0 X_emb W_emb b_emb R_out) 0 = 1 / 2 ∧
     atomAttribution (atomWiseLRP0 X_emb W_emb b_emb R_out) 1 = 3 / 4 ∧
     atomAttribution (atomWiseLRP0 X_emb W_emb b_emb R_out) 0 ≠
       atomAttribution (atomWiseLRP0 X_emb W_emb b_emb R_out) 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι κ _ _ a W b R hnz
    have h := lrp0_aug_conservation a W b R hnz
    exact ⟨h, by linarith⟩
  · intro ι κ _ _ a W R c hnz hc
    have haff : ∀ k, preActAff a W 0 k ≠ 0 := by
      intro k
      simpa [preActAff] using hnz k
    have hcons : ∑ j : ι, lrp0 a W 0 R j = ∑ k : κ, R k := by
      have h := lrp0_aug_conservation a W 0 R haff
      have hb : lrp0Bias a W 0 R = 0 := by simp [lrp0Bias]
      linarith
    refine ⟨hcons, ?_⟩
    ext j
    unfold lrp0
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpre : preActAff (fun j' => c * a j') W 0 k = c * preActLin a W k := by
      simp only [preActAff, preActLin, Pi.zero_apply, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => by ring
    have hpre0 : preActAff a W 0 k = preActLin a W k := by
      simp [preActAff]
    rw [hpre, hpre0]
    have hk := hnz k
    field_simp [hc, hk]
  · intro α dIn dOut X W R_out hnz i
    unfold atomAttribution atomWiseLRP0
    have haff : ∀ k, preActAff (X i) (fun j' k' => W j' k') 0 k ≠ 0 := by
      intro k
      simpa [preActAff] using hnz i k
    have h := lrp0_aug_conservation (X i) (fun j' k' => W j' k') 0 (R_out i) haff
    have hb : lrp0Bias (X i) (fun j' k' => W j' k') 0 (R_out i) = 0 := by simp [lrp0Bias]
    linarith
  · dsimp only
    have h0 :
        atomAttribution
          (atomWiseLRP0 (!![(1 : ℝ); 3]) !![1] ![1] !![1; 1]) 0 = 1 / 2 := by
      simp [atomAttribution, atomWiseLRP0, lrp0, preActAff, preActLin]
      norm_num
    have h1 :
        atomAttribution
          (atomWiseLRP0 (!![(1 : ℝ); 3]) !![1] ![1] !![1; 1]) 1 = 3 / 4 := by
      simp [atomAttribution, atomWiseLRP0, lrp0, preActAff, preActLin]
      norm_num
    refine ⟨?_, h0, h1, ?_⟩
    · simp [atomAttribution]
    · rw [h0, h1]; norm_num

/-! ### Theorem 4: LRP-ε leakage, un-signed `+ε` pole erratum & sign-stabilized repair -/

/-- **Theorem 4 (LRP-ε Conservation Leakage, Un-signed `+ε` Pole Erratum & Sign-Stabilized Repair, Eq. 8)**:
    1. **Strict Conservation Leakage on Active Positive Neurons**: For `ε > 0` and positive
       pre-activations `z_k^aff > 0`, even augmented LRP-ε (neurons + bias) strictly leaks
       `∑ k, (ε / (ε + z_k^aff)) * R_k`, attenuating relevance by `50%` per layer at
       Cho et al.'s `ε = 1/4, z = 1/4` and decaying geometrically as `(z / (ε + z))^L`.
    2. **Confirmed Published Erratum 3 (Un-signed `+ε` Pathologies in Eq. 8 at `ε = 0.25`)**:
       Published Eq. (8)'s un-signed denominator `ε + z` exhibits: (a) an exact zero-denominator
       pole at `z = -1/4`, (b) exact sign inversion of total relevance on `(-ε, 0)` (`-2/3` at
       `z = -1/10`), and (c) unbounded amplification `> M` as `z → (-ε)⁻` (`+6` at `z = -3/10`).
    3. **Sign-Stabilized Repair (`z + ε · sgn_+(z)`)**: Globally on `ℝ` for every `ε > 0`,
       `|d_rep| = |z| + ε ≥ ε > 0` (pole-free), `z / d_rep = |z| / (|z| + ε) ∈ [0, 1)` (no sign
       flip, strict contraction), uniform coefficient bound `|a w / d_rep| ≤ |a w| / ε`, and
       exact non-flipping layer contraction identity.
    4. **Scale-Equivariance Breakdown**: Fixed `ε > 0` breaks positive scaling equivariance
       `(c z) / (ε + c z) ≠ z / (ε + z)` for every `c > 0, c ≠ 1`. -/
theorem solution_lrp_eps_leakage_pole_erratum_and_sign_stabilized_repair :
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
        (ε : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ),
      0 < ε →
      (∀ k, 0 < preActAff a W b k) →
      (∀ k, 0 < R k) →
      lrpEpsPubBias ε a W b R + ∑ j : ι, lrpEpsPub ε a W b R j =
        ∑ k : κ, (preActAff a W b k / (ε + preActAff a W b k)) * R k ∧
      (∑ k : κ, R k) - (lrpEpsPubBias ε a W b R + ∑ j : ι, lrpEpsPub ε a W b R j) =
        ∑ k : κ, (ε / (ε + preActAff a W b k)) * R k ∧
      lrpEpsPubBias ε a W b R + ∑ j : ι, lrpEpsPub ε a W b R j < ∑ k : κ, R k) ∧
    ((1 / 4 : ℝ) / lrpEpsPubDenom choEps (1 / 4) = 1 / 2 ∧
      ∀ (ε z : ℝ) (L : ℕ), 0 < ε → 0 < z → 1 ≤ L → (z / (ε + z)) ^ L < 1) ∧
    (lrpEpsPubDenom choEps (-1 / 4) = 0 ∧
      (-1 / 10 : ℝ) / lrpEpsPubDenom choEps (-1 / 10) = -2 / 3 ∧
      (-3 / 10 : ℝ) / lrpEpsPubDenom choEps (-3 / 10) = 6 ∧
      ∀ M : ℝ, ∃ z : ℝ, z < -choEps ∧ M < z / lrpEpsPubDenom choEps z) ∧
    (∀ (ε z : ℝ), 0 < ε →
      |lrpEpsRepDenom ε z| = |z| + ε ∧
      ε ≤ |lrpEpsRepDenom ε z| ∧
      lrpEpsRepDenom ε z ≠ 0 ∧
      z / lrpEpsRepDenom ε z = |z| / (|z| + ε) ∧
      0 ≤ z / lrpEpsRepDenom ε z ∧
      z / lrpEpsRepDenom ε z < 1 ∧
      ∀ (a w : ℝ), |a * w / lrpEpsRepDenom ε z| ≤ |a * w| / ε) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
        (ε : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ),
      0 < ε →
      lrpEpsRepBias ε a W b R + ∑ j : ι, lrpEpsRep ε a W b R j =
        ∑ k : κ, (|preActAff a W b k| / (|preActAff a W b k| + ε)) * R k) ∧
    (∀ (ε z c : ℝ), 0 < ε → 0 < z → 0 < c → c ≠ 1 →
      (c * z) / (ε + c * z) ≠ z / (ε + z)) := by
  have hRepCore : ∀ (ε z : ℝ), 0 < ε →
      |lrpEpsRepDenom ε z| = |z| + ε ∧
      ε ≤ |lrpEpsRepDenom ε z| ∧
      lrpEpsRepDenom ε z ≠ 0 ∧
      z / lrpEpsRepDenom ε z = |z| / (|z| + ε) ∧
      0 ≤ z / lrpEpsRepDenom ε z ∧
      z / lrpEpsRepDenom ε z < 1 := by
    intro ε z hε
    by_cases hz : 0 ≤ z
    · have hd : lrpEpsRepDenom ε z = z + ε := by simp [lrpEpsRepDenom, sgnPlus, hz]
      have hd_pos : 0 < z + ε := by linarith
      rw [hd, abs_of_nonneg hz, abs_of_pos hd_pos]
      refine ⟨rfl, by linarith, hd_pos.ne', rfl, div_nonneg hz hd_pos.le,
        (div_lt_one hd_pos).2 (by linarith)⟩
    · push Not at hz
      have hd : lrpEpsRepDenom ε z = z - ε := by
        simp [lrpEpsRepDenom, sgnPlus, not_le.mpr hz]
        ring
      have hd_neg : z - ε < 0 := by linarith
      have habs_z : |z| = -z := abs_of_neg hz
      have habs_d : |z - ε| = -z + ε := by rw [abs_of_neg hd_neg]; ring
      have hden_pos : 0 < -z + ε := by linarith
      have hdiv : z / (z - ε) = (-z) / (-z + ε) := by
        field_simp [hd_neg.ne, hden_pos.ne']
        ring
      rw [hd, habs_d, habs_z, hdiv]
      refine ⟨rfl, by linarith, hd_neg.ne, rfl, div_nonneg (by linarith) hden_pos.le,
        (div_lt_one hden_pos).2 (by linarith)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι κ _ _ _ ε a W b R hε hpos hR
    have hSum : lrpEpsPubBias ε a W b R + ∑ j : ι, lrpEpsPub ε a W b R j =
        ∑ k : κ, (preActAff a W b k / (ε + preActAff a W b k)) * R k := by
      unfold lrpEpsPubBias lrpEpsPub lrpEpsPubDenom
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlin : ∑ j : ι, (a j * W j k / (ε + preActAff a W b k)) * R k =
          (preActLin a W k / (ε + preActAff a W b k)) * R k := by
        unfold preActLin
        rw [← Finset.sum_mul, ← Finset.sum_div]
      rw [hlin]
      have haff : b k + preActLin a W k = preActAff a W b k := rfl
      calc
        b k / (ε + preActAff a W b k) * R k +
            preActLin a W k / (ε + preActAff a W b k) * R k
            = ((b k + preActLin a W k) / (ε + preActAff a W b k)) * R k := by ring
        _ = (preActAff a W b k / (ε + preActAff a W b k)) * R k := by rw [haff]
    have hDiff : (∑ k : κ, R k) - (lrpEpsPubBias ε a W b R + ∑ j : ι, lrpEpsPub ε a W b R j) =
        ∑ k : κ, (ε / (ε + preActAff a W b k)) * R k := by
      rw [hSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hden : ε + preActAff a W b k ≠ 0 := by linarith [hpos k]
      field_simp [hden]
      ring
    have hLeakPos : 0 < ∑ k : κ, (ε / (ε + preActAff a W b k)) * R k := by
      refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
      have hden : 0 < ε + preActAff a W b k := by linarith [hpos k]
      exact mul_pos (div_pos hε hden) (hR k)
    exact ⟨hSum, hDiff, by linarith⟩
  · refine ⟨?_, ?_⟩
    · unfold lrpEpsPubDenom choEps; norm_num
    · intro ε z L hε hz hL
      have hden : 0 < ε + z := by linarith
      have hlt : z / (ε + z) < 1 := (div_lt_one hden).2 (by linarith)
      have hnn : 0 ≤ z / (ε + z) := div_nonneg hz.le hden.le
      exact pow_lt_one₀ hnn hlt (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold lrpEpsPubDenom choEps; norm_num
    · unfold lrpEpsPubDenom choEps; norm_num
    · unfold lrpEpsPubDenom choEps; norm_num
    · intro M
      set δ : ℝ := 1 / (4 * (max M 1 + 1))
      have hMpos : 0 < max M 1 + 1 := by linarith [le_max_right M 1]
      have hδpos : 0 < δ := by positivity
      refine ⟨-choEps - δ, by linarith, ?_⟩
      unfold lrpEpsPubDenom choEps
      have hden : (1 / 4 : ℝ) + (-(1 / 4) - δ) = -δ := by ring
      rw [hden]
      have hval : (-(1 / 4 : ℝ) - δ) / (-δ) = 1 + 1 / (4 * δ) := by
        field_simp [hδpos.ne']
        ring
      rw [hval]
      have hinv : 1 / (4 * δ) = max M 1 + 1 := by
        dsimp only [δ]
        field_simp [hMpos.ne']
      rw [hinv]
      linarith [le_max_left M 1]
  · intro ε z hε
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRepCore ε z hε
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    intro a w
    rw [abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hε h2
  · intro ι κ _ _ ε a W b R hε
    unfold lrpEpsRepBias lrpEpsRep
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlin : ∑ j : ι, (a j * W j k / lrpEpsRepDenom ε (preActAff a W b k)) * R k =
        (preActLin a W k / lrpEpsRepDenom ε (preActAff a W b k)) * R k := by
      unfold preActLin
      rw [← Finset.sum_mul, ← Finset.sum_div]
    rw [hlin]
    have haff : b k + preActLin a W k = preActAff a W b k := rfl
    have hquot := (hRepCore ε (preActAff a W b k) hε).2.2.2.1
    calc
      b k / lrpEpsRepDenom ε (preActAff a W b k) * R k +
          preActLin a W k / lrpEpsRepDenom ε (preActAff a W b k) * R k
          = ((b k + preActLin a W k) / lrpEpsRepDenom ε (preActAff a W b k)) * R k := by ring
      _ = (preActAff a W b k / lrpEpsRepDenom ε (preActAff a W b k)) * R k := by rw [haff]
      _ = (|preActAff a W b k| / (|preActAff a W b k| + ε)) * R k := by rw [hquot]
  · intro ε z c hε hz hc hc1 hEq
    have hd1 : 0 < ε + c * z := by positivity
    have hd2 : 0 < ε + z := by linarith
    have hcross : (c * z) * (ε + z) = z * (ε + c * z) := by
      exact (div_eq_div_iff hd1.ne' hd2.ne').1 hEq
    have hdiff : ε * z * (c - 1) = 0 := by linarith
    have hprod : ε * z ≠ 0 := (mul_pos hε hz).ne'
    rcases mul_eq_zero.1 hdiff with h0 | hc0
    · exact hprod h0
    · exact hc1 (sub_eq_zero.1 hc0)

/-! ### Theorem 5: LRP-γ positivity floor, mixed-sign pole audit & LRP-z⁺ convergence -/

private lemma preAct_eq_pos_sub_neg {ι : Type*} [Fintype ι] (a w : ι → ℝ) :
    ∑ j : ι, a j * w j = posPartSum a w - negPartSum a w := by
  unfold posPartSum negPartSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw := w_eq_wPos_sub_wNeg (w j)
  calc
    a j * w j = a j * (wPos (w j) - wNeg (w j)) := by rw [← hw]
    _ = a j * wPos (w j) - a j * wNeg (w j) := by ring

private lemma gammaDenom_eq_parts {ι : Type*} [Fintype ι] (γ : ℝ) (a w : ι → ℝ) :
    ∑ j : ι, a j * lrpGammaWeight γ (w j) =
      (1 + γ) * posPartSum a w - negPartSum a w := by
  unfold posPartSum negPartSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lrpGammaWeight_eq_parts]
  ring

private lemma gammaDenom_ge_active {ι : Type*} [Fintype ι]
    {γ : ℝ} {a w : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hγ : 0 ≤ γ) (hz : 0 < ∑ j : ι, a j * w j) :
    (1 + γ) * (∑ j : ι, a j * w j) ≤ ∑ j : ι, a j * lrpGammaWeight γ (w j) ∧
    0 < ∑ j : ι, a j * lrpGammaWeight γ (w j) := by
  have hN : 0 ≤ negPartSum a w :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (wNeg_nonneg (w j))
  rw [preAct_eq_pos_sub_neg] at hz
  rw [gammaDenom_eq_parts, preAct_eq_pos_sub_neg]
  have h1 : (1 + γ) * (posPartSum a w - negPartSum a w) ≤
      (1 + γ) * posPartSum a w - negPartSum a w := by
    nlinarith
  have h2 : 0 < (1 + γ) * (posPartSum a w - negPartSum a w) := by
    nlinarith
  exact ⟨h1, lt_of_lt_of_le h2 h1⟩

/-- **Theorem 5 (LRP-γ Positivity Floor, Mixed-Sign Pole Audit & LRP-z⁺ Convergence, Eq. 9)**:
    1. **Exact Decomposition & Safe Active-ReLU Floor**: For any neuron,
       `D(γ) = (1 + γ) P - N = z + γ P`. On any active bias-free ReLU neuron with nonnegative
       inputs (`a_j ≥ 0, z > 0, γ ≥ 0`, as in InteractionNet CV_[C]/CV_[NC]), `D(γ) ≥ (1 + γ) z > 0`
       (`≥ 101 z` at Cho et al.'s `γ = 100`), guaranteeing zero poles.
    2. **Exact Conservation & Positive-Weight Collapse**: Whenever `lrpGammaDenom ≠ 0`,
       LRP-γ conserves relevance exactly (`lrpGammaBias + ∑ j, lrpGamma_j = ∑ k, R_k`), and when
       `b = 0` and all `W j k ≥ 0`, LRP-γ collapses identically to LRP-0 for every `γ ≥ 0`.
    3. **Mixed-Sign Cancellation Poles at `γ = 100`**: Outside the nonnegative-input active
       regime, `D(100)` hits an exact zero pole both for negative pre-activation (`z = -100`)
       AND for a strictly active positive neuron (`z = +100 > 0`) when inputs carry mixed signs!
    4. **Exact Quantitative `γ → ∞` Convergence to LRP-z⁺**: On every active bias-free neuron
       with `a_j ≥ 0, z > 0, γ > 0`, the `ℓ¹` distance between LRP-γ and LRP-z⁺ shares equals
       **exactly** `2 N / ((1 + γ) P - N) < 2 / γ` (`< 2%` at `γ = 100`), negative-weight share
       is strictly `< 1 / γ` (`< 1%` at `γ = 100`), and attenuates monotonically in `γ`. -/
theorem solution_lrp_gamma_positivity_pole_audit_and_zplus_convergence :
    (∀ {ι : Type*} [Fintype ι] (γ : ℝ) (a w : ι → ℝ),
      ∑ j : ι, a j * lrpGammaWeight γ (w j) = (1 + γ) * posPartSum a w - negPartSum a w ∧
      ∑ j : ι, a j * lrpGammaWeight γ (w j) = (∑ j : ι, a j * w j) + γ * posPartSum a w ∧
      ((∀ j, 0 ≤ a j) → 0 ≤ γ → 0 < ∑ j : ι, a j * w j →
        (1 + γ) * (∑ j : ι, a j * w j) ≤ ∑ j : ι, a j * lrpGammaWeight γ (w j) ∧
        0 < ∑ j : ι, a j * lrpGammaWeight γ (w j))) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
        (γ : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (b : κ → ℝ) (R : κ → ℝ),
      (∀ k, lrpGammaDenom γ a W b k ≠ 0) →
      lrpGammaBias γ a W b R + ∑ j : ι, lrpGamma γ a W b R j = ∑ k : κ, R k) ∧
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
        (γ : ℝ) (a : ι → ℝ) (W : ι → κ → ℝ) (R : κ → ℝ),
      0 ≤ γ → (∀ j k, 0 ≤ W j k) → (∀ k, preActLin a W k ≠ 0) →
      lrpGamma γ a W 0 R = lrp0 a W 0 R) ∧
    ((let a : Fin 2 → ℝ := ![1, 1]
      let w : Fin 2 → ℝ := ![1, -101]
      ∑ j : Fin 2, a j * w j = -100 ∧
      ∑ j : Fin 2, a j * lrpGammaWeight choGamma (w j) = 0) ∧
     (let a : Fin 2 → ℝ := ![-1, -101]
      let w : Fin 2 → ℝ := ![1, -1]
      ∑ j : Fin 2, a j * w j = 100 ∧
      ∑ j : Fin 2, a j * lrpGammaWeight choGamma (w j) = 0)) ∧
    (∀ {ι : Type*} [Fintype ι] (γ : ℝ) (a w : ι → ℝ),
      (∀ j, 0 ≤ a j) → 0 < γ → 0 < ∑ j : ι, a j * w j →
      ∑ j : ι, |lrpGammaShare γ a w j - lrpZPlusShare a w j| =
        2 * negPartSum a w / ((1 + γ) * posPartSum a w - negPartSum a w) ∧
      ∑ j : ι, |lrpGammaShare γ a w j - lrpZPlusShare a w j| < 2 / γ ∧
      negPartSum a w / ((1 + γ) * posPartSum a w - negPartSum a w) < 1 / γ ∧
      (∀ γ2 : ℝ, γ ≤ γ2 →
        negPartSum a w / ((1 + γ2) * posPartSum a w - negPartSum a w) ≤
          negPartSum a w / ((1 + γ) * posPartSum a w - negPartSum a w))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ γ a w
    refine ⟨gammaDenom_eq_parts γ a w, ?_, ?_⟩
    · rw [gammaDenom_eq_parts, preAct_eq_pos_sub_neg]; ring
    · intro ha hγ hz
      exact gammaDenom_ge_active ha hγ hz
  · intro ι κ _ _ γ a W b R hnz
    unfold lrpGammaBias lrpGamma
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hnz k
    have hsum : ∑ j : ι, (a j * lrpGammaWeight γ (W j k) / lrpGammaDenom γ a W b k) * R k =
        ((∑ j : ι, a j * lrpGammaWeight γ (W j k)) / lrpGammaDenom γ a W b k) * R k := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
    rw [hsum]
    have hdef : lrpGammaWeight γ (b k) + ∑ j : ι, a j * lrpGammaWeight γ (W j k) =
        lrpGammaDenom γ a W b k := rfl
    calc
      lrpGammaWeight γ (b k) / lrpGammaDenom γ a W b k * R k +
          (∑ j : ι, a j * lrpGammaWeight γ (W j k)) / lrpGammaDenom γ a W b k * R k
          = ((lrpGammaWeight γ (b k) + ∑ j : ι, a j * lrpGammaWeight γ (W j k)) /
              lrpGammaDenom γ a W b k) * R k := by ring
      _ = (lrpGammaDenom γ a W b k / lrpGammaDenom γ a W b k) * R k := by rw [hdef]
      _ = R k := by rw [div_self hk, one_mul]
  · intro ι κ _ _ γ a W R hγ hW hnz
    ext j
    unfold lrpGamma lrp0
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1g : (1 + γ : ℝ) ≠ 0 := by linarith
    have hnum : a j * lrpGammaWeight γ (W j k) = (1 + γ) * (a j * W j k) := by
      rw [lrpGammaWeight_of_nonneg γ (hW j k)]; ring
    have hden : lrpGammaDenom γ a W 0 k = (1 + γ) * preActAff a W 0 k := by
      unfold lrpGammaDenom preActAff preActLin
      simp only [Pi.zero_apply, lrpGammaWeight_of_nonneg γ (le_refl 0), mul_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [lrpGammaWeight_of_nonneg γ (hW j' k)]; ring
    rw [hnum, hden]
    have haff : preActAff a W 0 k ≠ 0 := by simpa [preActAff] using hnz k
    field_simp [h1g, haff]
  · constructor
    · dsimp only
      constructor
      · simp [Fin.sum_univ_two]; norm_num
      · simp [Fin.sum_univ_two, lrpGammaWeight, wPos, choGamma]; norm_num
    · dsimp only
      constructor
      · simp [Fin.sum_univ_two]; norm_num
      · simp [Fin.sum_univ_two, lrpGammaWeight, wPos, choGamma]; norm_num
  · intro ι _ γ a w ha hγ hz
    set P := posPartSum a w
    set N := negPartSum a w
    set D := (1 + γ) * P - N
    have hN_nn : 0 ≤ N := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (wNeg_nonneg (w j))
    have hPN : N < P := by
      have h := preAct_eq_pos_sub_neg a w
      linarith
    have hP_pos : 0 < P := lt_of_le_of_lt hN_nn hPN
    have hD_eq : ∑ j : ι, a j * lrpGammaWeight γ (w j) = D := gammaDenom_eq_parts γ a w
    have hD_pos : 0 < D := (gammaDenom_ge_active ha hγ.le hz).2 |> fun h => hD_eq ▸ h
    have hTerm : ∀ j : ι,
        |lrpGammaShare γ a w j - lrpZPlusShare a w j| =
          (a j * wPos (w j) / P) * (N / D) + a j * wNeg (w j) / D := by
      intro j
      unfold lrpGammaShare lrpZPlusShare
      rw [hD_eq]
      change |a j * lrpGammaWeight γ (w j) / D - a j * wPos (w j) / P| = _
      by_cases hw : 0 ≤ w j
      · have hneg0 : wNeg (w j) = 0 := by unfold wNeg; exact max_eq_left (by linarith)
        have hposw : wPos (w j) = w j := max_eq_right hw
        have hgw : lrpGammaWeight γ (w j) = (1 + γ) * wPos (w j) := by
          rw [lrpGammaWeight_of_nonneg γ hw, hposw]
        have hdiff :
            a j * lrpGammaWeight γ (w j) / D - a j * wPos (w j) / P =
              (a j * wPos (w j) / P) * (N / D) := by
          rw [hgw]
          have hPD : (1 + γ) * P - D = N := by dsimp only [D]; ring
          field_simp [hD_pos.ne', hP_pos.ne']
          linear_combination a j * wPos (w j) * hPD
        have hnn : 0 ≤ (a j * wPos (w j) / P) * (N / D) :=
          mul_nonneg (div_nonneg (mul_nonneg (ha j) (wPos_nonneg _)) hP_pos.le)
            (div_nonneg hN_nn hD_pos.le)
        rw [hdiff, abs_of_nonneg hnn, hneg0]
        ring
      · push Not at hw
        have hpos0 : wPos (w j) = 0 := max_eq_left hw.le
        have hnegw : wNeg (w j) = -w j := by unfold wNeg; exact max_eq_right (by linarith)
        have hgw : lrpGammaWeight γ (w j) = -wNeg (w j) := by
          rw [lrpGammaWeight_of_nonpos γ hw.le, hnegw]; ring
        rw [hgw, hpos0]
        have hnn : 0 ≤ a j * wNeg (w j) / D :=
          div_nonneg (mul_nonneg (ha j) (wNeg_nonneg _)) hD_pos.le
        have hsimp : a j * (-wNeg (w j)) / D - a j * 0 / P = -(a j * wNeg (w j) / D) := by ring
        rw [hsimp, abs_neg, abs_of_nonneg hnn]
        ring
    have hL1 : ∑ j : ι, |lrpGammaShare γ a w j - lrpZPlusShare a w j| = 2 * N / D := by
      simp_rw [hTerm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div]
      change (P / P) * (N / D) + N / D = 2 * N / D
      rw [div_self hP_pos.ne', one_mul]
      ring
    have hBound1 : N / D < 1 / γ := by
      rw [div_lt_div_iff₀ hD_pos hγ]
      have : N * γ < (1 + γ) * P - N := by nlinarith
      simpa [D] using this
    have hBound2 : 2 * N / D < 2 / γ := by
      have h1 : 2 * N / D = 2 * (N / D) := by ring
      have h2 : 2 / γ = 2 * (1 / γ) := by ring
      rw [h1, h2]
      linarith
    refine ⟨hL1, hL1.symm ▸ hBound2, hBound1, ?_⟩
    intro γ2 hγ2
    have hD2_ge : D ≤ (1 + γ2) * P - N := by
      dsimp only [D]
      nlinarith
    exact div_le_div_of_nonneg_left hN_nn hD_pos hD2_ge

/-! ### Theorem 6: Residual GNN & pooling LRP conservation and intermolecular transfer -/

private lemma graphConv_preAct_eq {α : Type*} [Fintype α] {d : ℕ}
    (A : Matrix α α ℝ) (X : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (i : α) (f : Fin d) :
    (A * X * W) i f = ∑ j : α, ∑ g : Fin d, A i j * X j g * W g f := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma graphConvGammaDenom_ge_active {α : Type*} [Fintype α] {d : ℕ}
    {γ : ℝ} {A : Matrix α α ℝ} {X : Matrix α (Fin d) ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hγ : 0 ≤ γ) (hA : ∀ i j, 0 ≤ A i j) (hX : ∀ i f, 0 ≤ X i f)
    {i : α} {f : Fin d} (hH : 0 < relu ((A * X * W) i f)) :
    (1 + γ) * relu ((A * X * W) i f) ≤ graphConvGammaDenom γ A X W i f ∧
    0 < graphConvGammaDenom γ A X W i f := by
  have hz : 0 < (A * X * W) i f := by
    by_contra hle
    push Not at hle
    rw [relu_of_nonpos hle] at hH
    exact lt_irrefl 0 hH
  rw [relu_of_pos hz]
  let a : α × Fin d → ℝ := fun p => A i p.1 * X p.1 p.2
  let w : α × Fin d → ℝ := fun p => W p.2 f
  have ha : ∀ p, 0 ≤ a p := fun p => mul_nonneg (hA i p.1) (hX p.1 p.2)
  have hz' : 0 < ∑ p : α × Fin d, a p * w p := by
    rw [Fintype.sum_prod_type]
    simpa [a, w, ← graphConv_preAct_eq] using hz
  have hden' : ∑ p : α × Fin d, a p * lrpGammaWeight γ (w p) =
      graphConvGammaDenom γ A X W i f := by
    rw [Fintype.sum_prod_type]
    rfl
  have h := gammaDenom_ge_active ha hγ hz'
  rw [hden'] at h
  have hsum_eq : ∑ p : α × Fin d, a p * w p = (A * X * W) i f := by
    rw [Fintype.sum_prod_type, graphConv_preAct_eq]
  rw [hsum_eq] at h
  exact h

private lemma lrpResSkip_add_conv {α : Type*} [Fintype α] {d : ℕ}
    (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_out : Matrix α (Fin d) ℝ)
    (hZero : ∀ i f, X_in i f + relu ((A * X_in * W) i f) = 0 → R_out i f = 0)
    (i : α) (f : Fin d) :
    lrpResSkip A X_in W R_out i f + lrpResConv A X_in W R_out i f = R_out i f := by
  unfold lrpResSkip lrpResConv
  dsimp only
  by_cases hd : X_in i f + relu ((A * X_in * W) i f) = 0
  · simp [hd, hZero i f hd]
  · simp only [hd, ↓reduceIte]
    field_simp [hd]

private lemma lrpResConv_eq_zero_of_relu_zero {α : Type*} [Fintype α] {d : ℕ}
    (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_out : Matrix α (Fin d) ℝ) {i : α} {f : Fin d}
    (hH : relu ((A * X_in * W) i f) = 0) :
    lrpResConv A X_in W R_out i f = 0 := by
  unfold lrpResConv
  dsimp only
  rw [hH]
  split_ifs <;> simp

private lemma lrpGraphConvMsg_sum {α : Type*} [Fintype α] {d : ℕ}
    {γ : ℝ} {A : Matrix α α ℝ} {X_in : Matrix α (Fin d) ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    {R_out : Matrix α (Fin d) ℝ}
    (hγ : 0 ≤ γ) (hA : ∀ i j, 0 ≤ A i j) (hX : ∀ i f, 0 ≤ X_in i f) :
    ∑ j : α, ∑ g : Fin d,
      lrpGraphConvMsg γ A X_in W (lrpResConv A X_in W R_out) j g =
      ∑ i : α, ∑ f : Fin d, lrpResConv A X_in W R_out i f := by
  unfold lrpGraphConvMsg
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
  by_cases hH : relu ((A * X_in * W) i f) = 0
  · have hRc : lrpResConv A X_in W R_out i f = 0 :=
      lrpResConv_eq_zero_of_relu_zero A X_in W R_out hH
    simp [hRc]
  · have hHpos : 0 < relu ((A * X_in * W) i f) :=
      lt_of_le_of_ne (relu_nonneg _) (Ne.symm hH)
    have hden : graphConvGammaDenom γ A X_in W i f ≠ 0 :=
      (graphConvGammaDenom_ge_active hγ hA hX hHpos).2.ne'
    simp only [hden, ↓reduceIte]
    have hpull :
        ∑ j : α, ∑ g : Fin d,
          (A i j * X_in j g * lrpGammaWeight γ (W g f) /
            graphConvGammaDenom γ A X_in W i f) * lrpResConv A X_in W R_out i f =
        ((∑ j : α, ∑ g : Fin d, A i j * X_in j g * lrpGammaWeight γ (W g f)) /
          graphConvGammaDenom γ A X_in W i f) * lrpResConv A X_in W R_out i f := by
      simp_rw [← Finset.sum_mul, ← Finset.sum_div]
    rw [hpull]
    change (graphConvGammaDenom γ A X_in W i f / graphConvGammaDenom γ A X_in W i f) *
        lrpResConv A X_in W R_out i f = lrpResConv A X_in W R_out i f
    rw [div_self hden, one_mul]

private lemma lrpResGraphConv_total {α : Type*} [Fintype α] {d : ℕ}
    {γ : ℝ} {A : Matrix α α ℝ} {X_in : Matrix α (Fin d) ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    {R_out : Matrix α (Fin d) ℝ}
    (hγ : 0 ≤ γ) (hA : ∀ i j, 0 ≤ A i j) (hX : ∀ i f, 0 ≤ X_in i f)
    (hZero : ∀ i f, X_in i f + relu ((A * X_in * W) i f) = 0 → R_out i f = 0) :
    ∑ j : α, atomAttribution (lrpResGraphConv γ A X_in W R_out) j =
      ∑ i : α, atomAttribution R_out i := by
  unfold atomAttribution lrpResGraphConv
  simp only [Matrix.add_apply, Finset.sum_add_distrib]
  rw [lrpGraphConvMsg_sum hγ hA hX]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => lrpResSkip_add_conv A X_in W R_out hZero i f

private lemma lrpResGraphConv_zero_of_act_zero {α : Type*} [Fintype α] {d : ℕ}
    (γ : ℝ) (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (R_out : Matrix α (Fin d) ℝ) {j : α} {g : Fin d} (hX0 : X_in j g = 0) :
    lrpResGraphConv γ A X_in W R_out j g = 0 := by
  unfold lrpResGraphConv
  rw [Matrix.add_apply]
  unfold lrpResSkip lrpGraphConvMsg
  simp [hX0]

/-- **Theorem 6 (Residual GNN & Global-Pooling LRP Conservation and Intermolecular Transfer, Eqs. 3–5)**:
    1. **Global Sum-Pool LRP**: Exact `γ`-invariance (LRP-γ equals LRP-0 for all `γ ≥ 0`),
       exact atom-sum conservation `∑ i, atomAttribution R_NC i = ∑ f, R_GP f`, and identical
       attribution for identically embedded atoms.
    2. **Unconditional Residual Graph-Convolution Conservation**: For `γ ≥ 0, A ≥ 0, X_in ≥ 0`,
       every active conv channel automatically satisfies `graphConvGammaDenom ≥ (1 + γ) H > 0`
       and total complex relevance is strictly conserved across `lrpResGraphConv`.
    3. **Intramolecular Isolation (CV_[C]) vs. 100% Intermolecular Swap (CV_[NC])**:
       - Under covalent `adjC A_LL A_PP`, total ligand relevance and total protein relevance
         are **separately conserved** (zero cross-molecule transfer).
       - Under bipartite `adjNC_weighted A_LP`, the skip branch remains intramolecular while
         the message branch transfers 100% across the interface: ligand input relevance equals
         `skip_L + conv_P` and protein input relevance equals `skip_P + conv_L`.
    4. **End-to-End Core Conservation (Eqs. 3–5)**: Composing `lrpGlobalPool`,
       `lrpResGraphConv (CV_[NC])`, and `lrpResGraphConv (CV_[C])` preserves total relevance
       `∑ i, atomAttribution R_NE i = ∑ f, R_GP f` with zero leakage. -/
theorem solution_residual_gnn_and_pooling_lrp_conservation_and_transfer :
    (∀ {α : Type*} [Fintype α] {d : ℕ} (γ : ℝ)
        (X_NC : Matrix α (Fin d) ℝ) (R_GP : Fin d → ℝ),
      0 ≤ γ →
      (∀ i f, globalSumPool X_NC f ≠ 0 →
        lrpGlobalPool X_NC R_GP i f =
          (X_NC i f * lrpGammaWeight γ 1 /
            ∑ i' : α, X_NC i' f * lrpGammaWeight γ 1) * R_GP f) ∧
      ((∀ f, globalSumPool X_NC f = 0 → R_GP f = 0) →
        ∑ i : α, atomAttribution (lrpGlobalPool X_NC R_GP) i = ∑ f : Fin d, R_GP f) ∧
      (∀ i1 i2, (∀ f, X_NC i1 f = X_NC i2 f) →
        atomAttribution (lrpGlobalPool X_NC R_GP) i1 =
          atomAttribution (lrpGlobalPool X_NC R_GP) i2)) ∧
    (∀ {α : Type*} [Fintype α] {d : ℕ} (γ : ℝ)
        (A : Matrix α α ℝ) (X_in : Matrix α (Fin d) ℝ)
        (W : Matrix (Fin d) (Fin d) ℝ) (R_out : Matrix α (Fin d) ℝ),
      0 ≤ γ → (∀ i j, 0 ≤ A i j) → (∀ i f, 0 ≤ X_in i f) →
      (∀ i f, X_in i f + relu ((A * X_in * W) i f) = 0 → R_out i f = 0) →
      (∀ i f, 0 < relu ((A * X_in * W) i f) →
        (1 + γ) * relu ((A * X_in * W) i f) ≤ graphConvGammaDenom γ A X_in W i f) ∧
      ∑ j : α, atomAttribution (lrpResGraphConv γ A X_in W R_out) j =
        ∑ i : α, atomAttribution R_out i) ∧
    (∀ {nL nP d : ℕ} (γ : ℝ)
        (A_LL : Matrix (Fin nL) (Fin nL) ℝ) (A_PP : Matrix (Fin nP) (Fin nP) ℝ)
        (A_LP : Matrix (Fin nL) (Fin nP) ℝ)
        (X_in : Matrix (Fin nL ⊕ Fin nP) (Fin d) ℝ)
        (W : Matrix (Fin d) (Fin d) ℝ)
        (R_out : Matrix (Fin nL ⊕ Fin nP) (Fin d) ℝ),
      0 ≤ γ →
      (∀ i j, 0 ≤ A_LL i j) → (∀ i j, 0 ≤ A_PP i j) → (∀ i j, 0 ≤ A_LP i j) →
      (∀ i f, 0 ≤ X_in i f) →
      ((∀ i f, X_in i f + relu ((adjC A_LL A_PP * X_in * W) i f) = 0 → R_out i f = 0) →
        ∑ l : Fin nL,
          atomAttribution (lrpResGraphConv γ (adjC A_LL A_PP) X_in W R_out) (Sum.inl l) =
          ∑ l : Fin nL, atomAttribution R_out (Sum.inl l) ∧
        ∑ p : Fin nP,
          atomAttribution (lrpResGraphConv γ (adjC A_LL A_PP) X_in W R_out) (Sum.inr p) =
          ∑ p : Fin nP, atomAttribution R_out (Sum.inr p)) ∧
      ((∀ i f, X_in i f + relu ((adjNC_weighted A_LP * X_in * W) i f) = 0 → R_out i f = 0) →
        ∑ l : Fin nL,
          atomAttribution (lrpResGraphConv γ (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l) =
          (∑ l : Fin nL,
            atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)) +
          (∑ p : Fin nP,
            atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p)) ∧
        ∑ p : Fin nP,
          atomAttribution (lrpResGraphConv γ (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p) =
          (∑ p : Fin nP,
            atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p)) +
          (∑ l : Fin nL,
            atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)))) ∧
    (∀ {α : Type*} [Fintype α] {d : ℕ} (γ : ℝ)
        (A_C A_NC : Matrix α α ℝ) (X_NE : Matrix α (Fin d) ℝ)
        (W_C W_NC : Matrix (Fin d) (Fin d) ℝ) (R_GP : Fin d → ℝ),
      0 ≤ γ → (∀ i j, 0 ≤ A_C i j) → (∀ i j, 0 ≤ A_NC i j) → (∀ i f, 0 ≤ X_NE i f) →
      let X_C  := covConv A_C X_NE W_C
      let X_NC := ncConv A_NC X_C W_NC
      (∀ f, globalSumPool X_NC f = 0 → R_GP f = 0) →
      let R_NC := lrpGlobalPool X_NC R_GP
      let R_C  := lrpResGraphConv γ A_NC X_C W_NC R_NC
      let R_NE := lrpResGraphConv γ A_C X_NE W_C R_C
      ∑ i : α, atomAttribution R_NE i = ∑ f : Fin d, R_GP f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ d γ X_NC R_GP hγ
    refine ⟨?_, lrpGlobalPool_total X_NC R_GP, ?_⟩
    · intro i f hgp
      unfold lrpGlobalPool
      simp only [hgp, ↓reduceIte]
      have h1g : (1 + γ : ℝ) ≠ 0 := by linarith
      have hgw : lrpGammaWeight γ 1 = 1 + γ := by
        rw [lrpGammaWeight_of_nonneg γ zero_le_one]; ring
      rw [hgw, ← Finset.sum_mul]
      change (X_NC i f / globalSumPool X_NC f) * R_GP f =
        (X_NC i f * (1 + γ) / (globalSumPool X_NC f * (1 + γ))) * R_GP f
      field_simp [hgp, h1g]
    · intro i1 i2 hEq
      unfold atomAttribution lrpGlobalPool
      refine Finset.sum_congr rfl fun f _ => by rw [hEq f]
  · intro α _ d γ A X_in W R_out hγ hA hX hZero
    exact ⟨fun i f hH => (graphConvGammaDenom_ge_active hγ hA hX hH).1,
      lrpResGraphConv_total hγ hA hX hZero⟩
  · intro nL nP d γ A_LL A_PP A_LP X_in W R_out hγ hALL hAPP hALP hX
    have hAC_nn : ∀ i j, 0 ≤ adjC A_LL A_PP i j := by
      intro i j
      rcases i with i | i <;> rcases j with j | j <;> simp [adjC, hALL, hAPP]
    have hANC_nn : ∀ i j, 0 ≤ adjNC_weighted A_LP i j := by
      intro i j
      rcases i with i | i <;> rcases j with j | j <;> simp [adjNC_weighted, hALP]
    constructor
    · intro hZero
      have hMsgL :
          ∑ l : Fin nL, ∑ g : Fin d,
            lrpGraphConvMsg γ (adjC A_LL A_PP) X_in W
              (lrpResConv (adjC A_LL A_PP) X_in W R_out) (Sum.inl l) g =
          ∑ i : Fin nL, ∑ f : Fin d,
            lrpResConv (adjC A_LL A_PP) X_in W R_out (Sum.inl i) f := by
        unfold lrpGraphConvMsg
        simp_rw [Fintype.sum_sum_type]
        have hCross0 : ∀ (l : Fin nL) (g : Fin d) (p : Fin nP) (f : Fin d),
            (if graphConvGammaDenom γ (adjC A_LL A_PP) X_in W (Sum.inr p) f = 0 then 0
             else (adjC A_LL A_PP (Sum.inr p) (Sum.inl l) * X_in (Sum.inl l) g *
               lrpGammaWeight γ (W g f) /
               graphConvGammaDenom γ (adjC A_LL A_PP) X_in W (Sum.inr p) f) *
               lrpResConv (adjC A_LL A_PP) X_in W R_out (Sum.inr p) f) = 0 := by
          intro l g p f
          simp [adjC]
        simp_rw [hCross0, Finset.sum_const_zero, add_zero]
        rw [sum4_swap]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
        by_cases hH : relu ((adjC A_LL A_PP * X_in * W) (Sum.inl i) f) = 0
        · have hRc := lrpResConv_eq_zero_of_relu_zero (adjC A_LL A_PP) X_in W R_out hH
          simp [hRc]
        · have hHpos : 0 < relu ((adjC A_LL A_PP * X_in * W) (Sum.inl i) f) :=
            lt_of_le_of_ne (relu_nonneg _) (Ne.symm hH)
          have hden : graphConvGammaDenom γ (adjC A_LL A_PP) X_in W (Sum.inl i) f ≠ 0 :=
            (graphConvGammaDenom_ge_active hγ hAC_nn hX hHpos).2.ne'
          simp only [hden, ↓reduceIte]
          simp_rw [← Finset.sum_mul, ← Finset.sum_div]
          have hDenL :
              ∑ l : Fin nL, ∑ g : Fin d,
                adjC A_LL A_PP (Sum.inl i) (Sum.inl l) * X_in (Sum.inl l) g *
                  lrpGammaWeight γ (W g f) =
              graphConvGammaDenom γ (adjC A_LL A_PP) X_in W (Sum.inl i) f := by
            unfold graphConvGammaDenom
            rw [Fintype.sum_sum_type]
            simp [adjC]
          rw [hDenL, div_self hden, one_mul]
      have hLig :
          ∑ l : Fin nL,
            atomAttribution (lrpResGraphConv γ (adjC A_LL A_PP) X_in W R_out) (Sum.inl l) =
          ∑ l : Fin nL, atomAttribution R_out (Sum.inl l) := by
        unfold atomAttribution lrpResGraphConv
        simp only [Matrix.add_apply, Finset.sum_add_distrib]
        rw [hMsgL, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ =>
          lrpResSkip_add_conv (adjC A_LL A_PP) X_in W R_out hZero (Sum.inl l) f
      have hTot := lrpResGraphConv_total hγ hAC_nn hX hZero
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hTot
      exact ⟨hLig, by linarith⟩
    · intro hZero
      have hMsgL :
          ∑ l : Fin nL, ∑ g : Fin d,
            lrpGraphConvMsg γ (adjNC_weighted A_LP) X_in W
              (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l) g =
          ∑ p : Fin nP, ∑ f : Fin d,
            lrpResConv (adjNC_weighted A_LP) X_in W R_out (Sum.inr p) f := by
        unfold lrpGraphConvMsg
        simp_rw [Fintype.sum_sum_type]
        have hSame0 : ∀ (l : Fin nL) (g : Fin d) (i : Fin nL) (f : Fin d),
            (if graphConvGammaDenom γ (adjNC_weighted A_LP) X_in W (Sum.inl i) f = 0 then 0
             else (adjNC_weighted A_LP (Sum.inl i) (Sum.inl l) * X_in (Sum.inl l) g *
               lrpGammaWeight γ (W g f) /
               graphConvGammaDenom γ (adjNC_weighted A_LP) X_in W (Sum.inl i) f) *
               lrpResConv (adjNC_weighted A_LP) X_in W R_out (Sum.inl i) f) = 0 := by
          intro l g i f
          simp [adjNC_weighted]
        simp_rw [hSame0, Finset.sum_const_zero, zero_add]
        rw [sum4_swap]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun f _ => ?_
        by_cases hH : relu ((adjNC_weighted A_LP * X_in * W) (Sum.inr p) f) = 0
        · have hRc := lrpResConv_eq_zero_of_relu_zero (adjNC_weighted A_LP) X_in W R_out hH
          simp [hRc]
        · have hHpos : 0 < relu ((adjNC_weighted A_LP * X_in * W) (Sum.inr p) f) :=
            lt_of_le_of_ne (relu_nonneg _) (Ne.symm hH)
          have hden : graphConvGammaDenom γ (adjNC_weighted A_LP) X_in W (Sum.inr p) f ≠ 0 :=
            (graphConvGammaDenom_ge_active hγ hANC_nn hX hHpos).2.ne'
          simp only [hden, ↓reduceIte]
          simp_rw [← Finset.sum_mul, ← Finset.sum_div]
          have hDenP :
              ∑ l : Fin nL, ∑ g : Fin d,
                adjNC_weighted A_LP (Sum.inr p) (Sum.inl l) * X_in (Sum.inl l) g *
                  lrpGammaWeight γ (W g f) =
              graphConvGammaDenom γ (adjNC_weighted A_LP) X_in W (Sum.inr p) f := by
            unfold graphConvGammaDenom
            rw [Fintype.sum_sum_type]
            simp [adjNC_weighted]
          rw [hDenP, div_self hden, one_mul]
      have hLigSwap :
          ∑ l : Fin nL,
            atomAttribution (lrpResGraphConv γ (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l) =
          (∑ l : Fin nL,
            atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)) +
          (∑ p : Fin nP,
            atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p)) := by
        unfold atomAttribution lrpResGraphConv
        simp only [Matrix.add_apply, Finset.sum_add_distrib]
        rw [hMsgL]
      have hTot := lrpResGraphConv_total hγ hANC_nn hX hZero
      have hSkipConvTot :
          (∑ l : Fin nL,
            atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)) +
          (∑ p : Fin nP,
            atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p)) +
          ((∑ l : Fin nL,
            atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)) +
          (∑ p : Fin nP,
            atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p))) =
          (∑ l : Fin nL, atomAttribution R_out (Sum.inl l)) +
          (∑ p : Fin nP, atomAttribution R_out (Sum.inr p)) := by
        have hSplit : ∀ i : Fin nL ⊕ Fin nP,
            atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) i +
            atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) i =
            atomAttribution R_out i := by
          intro i
          unfold atomAttribution
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun f _ =>
            lrpResSkip_add_conv (adjNC_weighted A_LP) X_in W R_out hZero i f
        have hL :
            (∑ l : Fin nL, atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)) +
            (∑ l : Fin nL, atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inl l)) =
            ∑ l : Fin nL, atomAttribution R_out (Sum.inl l) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => hSplit (Sum.inl l)
        have hP :
            (∑ p : Fin nP, atomAttribution (lrpResSkip (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p)) +
            (∑ p : Fin nP, atomAttribution (lrpResConv (adjNC_weighted A_LP) X_in W R_out) (Sum.inr p)) =
            ∑ p : Fin nP, atomAttribution R_out (Sum.inr p) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => hSplit (Sum.inr p)
        linarith
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hTot
      exact ⟨hLigSwap, by linarith⟩
  · intro α _ d γ A_C A_NC X_NE W_C W_NC R_GP hγ hAC hANC hXNE
    dsimp only
    intro hZeroGP
    set X_C := covConv A_C X_NE W_C
    set X_NC := ncConv A_NC X_C W_NC
    set R_NC := lrpGlobalPool X_NC R_GP
    set R_C := lrpResGraphConv γ A_NC X_C W_NC R_NC
    set R_NE := lrpResGraphConv γ A_C X_NE W_C R_C
    have hXC_nn : ∀ i f, 0 ≤ X_C i f := fun i f => by
      simp only [X_C, covConv, Matrix.add_apply, reluMat]
      linarith [hXNE i f, relu_nonneg ((A_C * X_NE * W_C) i f)]
    have hZeroNC : ∀ i f, X_C i f + relu ((A_NC * X_C * W_NC) i f) = 0 → R_NC i f = 0 := by
      intro i f h0
      have hXNC0 : X_NC i f = 0 := h0
      unfold R_NC lrpGlobalPool
      simp [hXNC0]
    have hZeroC : ∀ i f, X_NE i f + relu ((A_C * X_NE * W_C) i f) = 0 → R_C i f = 0 := by
      intro i f h0
      have hXC0 : X_C i f = 0 := h0
      exact lrpResGraphConv_zero_of_act_zero γ A_NC X_C W_NC R_NC hXC0
    calc
      ∑ i : α, atomAttribution R_NE i
          = ∑ i : α, atomAttribution R_C i := lrpResGraphConv_total hγ hAC hXNE hZeroC
      _ = ∑ i : α, atomAttribution R_NC i := lrpResGraphConv_total hγ hANC hXC_nn hZeroNC
      _ = ∑ f : Fin d, R_GP f := lrpGlobalPool_total X_NC R_GP hZeroGP

/-! ### Theorem 7: Homogeneous ReLU, HasDerivAt Gradient × Input & Euler completeness -/

private lemma preAct_coordPerturb {m : ℕ}
    (x : Fin m → ℝ) (w : Fin m → ℝ) (b : ℝ) (j : Fin m) (t : ℝ) :
    b + ∑ j' : Fin m, coordPerturb x j t j' * w j' =
      (b + ∑ j' : Fin m, x j' * w j') + t * w j := by
  have hdiff :
      (∑ j' : Fin m, coordPerturb x j t j' * w j') - (∑ j' : Fin m, x j' * w j') =
        t * w j := by
    rw [← Finset.sum_sub_distrib]
    have hsingle : ∀ j' : Fin m,
        coordPerturb x j t j' * w j' - x j' * w j' =
          if j' = j then t * w j else 0 := by
      intro j'
      by_cases h : j' = j
      · subst h; simp [coordPerturb]; ring
      · simp [coordPerturb, h]
    simp_rw [hsingle]
    simp
  linarith

private lemma hasDerivAt_relu_affine {z w : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun t => relu (z + t * w)) (if 0 < z then w else 0) 0 := by
  have hcont : Continuous (fun t : ℝ => z + t * w) := by fun_prop
  by_cases hpos : 0 < z
  · simp only [hpos, ↓reduceIte]
    have hopen : IsOpen {t : ℝ | 0 < z + t * w} := isOpen_lt continuous_const hcont
    have hmem : (0 : ℝ) ∈ {t : ℝ | 0 < z + t * w} := by simp [hpos]
    have heq : (fun t => relu (z + t * w)) =ᶠ[nhds 0] (fun t => z + t * w) :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun t ht => relu_of_pos ht
    have hlin : HasDerivAt (fun t : ℝ => z + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add z
    exact hlin.congr_of_eventuallyEq heq
  · have hneg : z < 0 := lt_of_le_of_ne (not_lt.1 hpos) hz
    simp only [hpos, ↓reduceIte]
    have hopen : IsOpen {t : ℝ | z + t * w < 0} := isOpen_lt hcont continuous_const
    have hmem : (0 : ℝ) ∈ {t : ℝ | z + t * w < 0} := by simp [hneg]
    have heq : (fun t => relu (z + t * w)) =ᶠ[nhds 0] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun t (ht : z + t * w < 0) =>
        relu_of_nonpos ht.le
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq

/-- **Theorem 7 (Homogeneous ReLU Positive Homogeneity, Exact `HasDerivAt` Gradient × Input
    Equivalence of LRP-0 & Euler Completeness, Eqs. 2–9)**:
    1. **Positive 1-Homogeneity**: Every bias-free 2-layer ReLU network AND the full bias-free
       InteractionNet (`b_NE1 = b_NE2 = b_FC1 = b_FC2 = 0`) are positively 1-homogeneous in `X`.
    2. **Exact Calculus Partial Derivatives**: Away from ReLU kinks (`z_k^aff ≠ 0`), each
       coordinate slice `t ↦ twoLayerReLU (x + t e_j)` has exact Mathlib `HasDerivAt`
       derivative equal to `twoLayerGrad x W b1 v j`.
    3. **Exact 2-Layer LRP-0 = Gradient × Input Equivalence**: Initialized at `R_out = f(x) ≠ 0`
       away from kinks, `twoLayerLRP0Input j = x j * twoLayerGrad j` identically (for both
       homogeneous and biased networks!).
    4. **Euler Completeness & Exact Bias/LRP-ε Defects**:
       - `∑ j, twoLayerLRP0Input j = f(x) - (b_2 + ∑_{k active} v_k b_{1,k})`, yielding exact
         completeness `∑ j, R_j = f(x)` for homogeneous bias-free ReLU networks.
       - Replacing layer-2 LRP-0 with LRP-ε (`ε > 0`, `f(x) > 0`) scales every attribution away
         from Gradient × Input by the exact multiplicative contraction factor `f(x) / (ε + f(x))`. -/
theorem solution_homogeneous_relu_lrp0_gradient_times_input_and_euler :
    (∀ {m n : ℕ} (c : ℝ) (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (v : Fin n → ℝ),
      0 ≤ c →
      twoLayerReLU (fun j => c * x j) W 0 v 0 = c * twoLayerReLU x W 0 v 0) ∧
    (∀ {α : Type*} [Fintype α] {d0 d1 d dFC dOut : ℕ}
        (p : InteractionNetParams d0 d1 d dFC dOut)
        (A_C A_NC : Matrix α α ℝ) (X : Matrix α (Fin d0) ℝ) (c : ℝ),
      0 ≤ c →
      p.b_NE1 = 0 → p.b_NE2 = 0 → p.b_FC1 = 0 → p.b_FC2 = 0 →
      interactionNet_CNC p A_C A_NC (c • X) =
        fun o => c * interactionNet_CNC p A_C A_NC X o) ∧
    (∀ {m n : ℕ} (x : Fin m → ℝ) (W : Fin m → Fin n → ℝ)
        (b1 : Fin n → ℝ) (v : Fin n → ℝ) (b2 : ℝ),
      (∀ k, b1 k + ∑ j : Fin m, x j * W j k ≠ 0) →
      (∀ j : Fin m,
        HasDerivAt (fun t => twoLayerReLU (coordPerturb x j t) W b1 v b2)
          (twoLayerGrad x W b1 v j) 0) ∧
      (twoLayerReLU x W b1 v b2 ≠ 0 →
        (∀ j : Fin m, twoLayerLRP0Input x W b1 v b2 j = x j * twoLayerGrad x W b1 v j) ∧
        ∑ j : Fin m, twoLayerLRP0Input x W b1 v b2 j =
          twoLayerReLU x W b1 v b2 -
            (b2 + ∑ k : Fin n, if 0 < b1 k + ∑ j : Fin m, x j * W j k then v k * b1 k else 0)) ∧
      (∀ (ε : ℝ), 0 < ε → 0 < twoLayerReLU x W b1 v b2 →
        ∀ j : Fin m,
          twoLayerLRPEpsInput ε x W b1 v b2 j =
            (twoLayerReLU x W b1 v b2 / (ε + twoLayerReLU x W b1 v b2)) *
              (x j * twoLayerGrad x W b1 v j))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n c x W v hc
    unfold twoLayerReLU
    simp only [Pi.zero_apply, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlin : ∑ j : Fin m, c * x j * W j k = c * ∑ j : Fin m, x j * W j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, relu_smul hc]
    ring
  · intro α _ d0 d1 d dFC dOut p A_C A_NC X c hc hb1 hb2 hbf1 hbf2
    have hNE : nodeEmbed (c • X) p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2 =
        c • nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2 := by
      unfold nodeEmbed
      rw [hb1, hb2, affineRow_smul_zero, reluMat_smul hc, affineRow_smul_zero, reluMat_smul hc]
    have hC : covConv A_C (c • nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C =
        c • covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C := by
      unfold covConv
      rw [Matrix.mul_smul, Matrix.smul_mul, reluMat_smul hc, smul_add]
    have hNC : ncConv A_NC
        (c • covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C) p.W_NC =
        c • ncConv A_NC
          (covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C) p.W_NC := by
      unfold ncConv
      rw [Matrix.mul_smul, Matrix.smul_mul, reluMat_smul hc, smul_add]
    have hGP : ∀ (M : Matrix α (Fin d) ℝ),
        globalSumPool (c • M) = fun f => c * globalSumPool M f := by
      intro M
      ext f
      unfold globalSumPool
      simp [Finset.mul_sum]
    have hVM : ∀ {a b : ℕ} (v : Fin a → ℝ) (W : Matrix (Fin a) (Fin b) ℝ),
        vecMatMul (fun j => c * v j) W = fun k => c * vecMatMul v W k := by
      intro a b v W
      ext k
      unfold vecMatMul
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold interactionNet_CNC
    dsimp only
    rw [hNE, hC, hNC, hGP]
    set x_gp := globalSumPool
      (ncConv A_NC (covConv A_C (nodeEmbed X p.W_NE1 p.b_NE1 p.W_NE2 p.b_NE2) p.W_C) p.W_NC)
    unfold fcReadout reluVec
    rw [hbf1, hbf2]
    ext o
    simp only [Pi.zero_apply, add_zero]
    rw [hVM]
    have hmid : (fun j => relu (c * vecMatMul x_gp p.W_FC1 j)) =
        fun j => c * relu (vecMatMul x_gp p.W_FC1 j) := by
      ext j; exact relu_smul hc _
    rw [hmid, hVM, relu_smul hc]
  · intro m n x W b1 v b2 hNoKink
    have hDeriv : ∀ j : Fin m,
        HasDerivAt (fun t => twoLayerReLU (coordPerturb x j t) W b1 v b2)
          (twoLayerGrad x W b1 v j) 0 := by
      intro j
      have hfun : (fun t => twoLayerReLU (coordPerturb x j t) W b1 v b2) =
          fun t => b2 + ∑ k : Fin n,
            v k * relu ((b1 k + ∑ j' : Fin m, x j' * W j' k) + t * W j k) := by
        ext t
        unfold twoLayerReLU
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [preAct_coordPerturb x (fun j' => W j' k) (b1 k) j t]
      rw [hfun]
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt
            (fun t => v k * relu ((b1 k + ∑ j' : Fin m, x j' * W j' k) + t * W j k))
            (if 0 < b1 k + ∑ j' : Fin m, x j' * W j' k then v k * W j k else 0) 0 := by
        intro k _
        have hr := hasDerivAt_relu_affine (w := W j k) (hNoKink k)
        have hm := hr.const_mul (v k)
        by_cases hp : 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
        · simpa [hp] using hm
        · simpa [hp] using hm
      have hsum := HasDerivAt.fun_sum hterm
      simpa [twoLayerGrad] using hsum.const_add b2
    have hDenEq : b2 + ∑ k : Fin n, twoLayerHiddenAct x W b1 k * v k =
        twoLayerReLU x W b1 v b2 := by
      unfold twoLayerReLU twoLayerHiddenAct
      congr 1
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine ⟨hDeriv, ?_, ?_⟩
    · intro hf_ne
      have hGradEq : ∀ j : Fin m,
          twoLayerLRP0Input x W b1 v b2 j = x j * twoLayerGrad x W b1 v j := by
        intro j
        unfold twoLayerLRP0Input twoLayerGrad
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hz : 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
        · simp only [hz, ↓reduceIte]
          have hhid : twoLayerLRP0Hidden x W b1 v b2 k =
              (b1 k + ∑ j' : Fin m, x j' * W j' k) * v k := by
            unfold twoLayerLRP0Hidden
            dsimp only
            rw [hDenEq, div_mul_cancel₀ _ hf_ne]
            unfold twoLayerHiddenAct
            rw [relu_of_pos hz]
          rw [hhid]
          have hzne : b1 k + ∑ j' : Fin m, x j' * W j' k ≠ 0 := hz.ne'
          field_simp [hzne]
        · simp [hz]
      refine ⟨hGradEq, ?_⟩
      simp_rw [hGradEq]
      unfold twoLayerGrad
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hReLUDecomp :
          twoLayerReLU x W b1 v b2 =
            b2 + ∑ k : Fin n,
              if 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
              then v k * (b1 k + ∑ j' : Fin m, x j' * W j' k)
              else 0 := by
        unfold twoLayerReLU
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hz : 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
        · simp [hz, relu_of_pos hz]
        · have hle : b1 k + ∑ j' : Fin m, x j' * W j' k ≤ 0 := not_lt.1 hz
          simp [hz, relu_of_nonpos hle]
      rw [hReLUDecomp]
      have hActive :
          (∑ k : Fin n, ∑ j : Fin m,
            x j * (if 0 < b1 k + ∑ j' : Fin m, x j' * W j' k then v k * W j k else 0)) +
          (∑ k : Fin n,
            if 0 < b1 k + ∑ j' : Fin m, x j' * W j' k then v k * b1 k else 0) =
          ∑ k : Fin n,
            if 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
            then v k * (b1 k + ∑ j' : Fin m, x j' * W j' k)
            else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hz : 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
        · simp only [hz, ↓reduceIte]
          have hmul : ∑ j : Fin m, x j * (v k * W j k) =
              v k * ∑ j : Fin m, x j * W j k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hmul]
          ring
        · simp [hz]
      linarith
    · intro ε hε hf_pos j
      unfold twoLayerLRPEpsInput twoLayerGrad
      dsimp only
      rw [hDenEq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hz : 0 < b1 k + ∑ j' : Fin m, x j' * W j' k
      · simp only [hz, ↓reduceIte]
        have hact : twoLayerHiddenAct x W b1 k = b1 k + ∑ j' : Fin m, x j' * W j' k :=
          relu_of_pos hz
        rw [hact]
        have hzne : b1 k + ∑ j' : Fin m, x j' * W j' k ≠ 0 := hz.ne'
        have hden : ε + twoLayerReLU x W b1 v b2 ≠ 0 := by linarith
        field_simp [hzne, hden]
      · simp [hz]

end

end BioProblems.InteractionNetLRPBindingAttribution
