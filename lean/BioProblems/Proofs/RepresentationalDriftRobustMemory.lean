import BioProblems.Statements.RepresentationalDriftRobustMemory

/-!
# Proofs for Stability Through Plasticity: Finding Robust Memories Through Representational Drift

Complete machine-checked Lean 4 proofs for Maanasa Natrajan and James E. Fitzgerald (2025),
*PNAS* 122:e2500077122 (DOI:10.1073/pnas.2500077122, PMID:41201824, PMC12625983).
-/

namespace BioProblems.RepresentationalDriftRobustMemory

/-! ### Helper lemmas for Statement 1 -/

private lemma clippedReLU_eq_min_max {α v : ℝ} (hα : 0 < α) :
    clippedReLU α v = min (max v 0) α := by
  unfold clippedReLU
  split_ifs with h1 h2
  · rw [max_eq_right h1, min_eq_left (le_of_lt hα)]
  · push Not at h1
    rw [max_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)]
  · push Not at h1 h2
    rw [max_eq_left (le_of_lt h1), min_eq_right h2]

private lemma clippedReLU_of_le_zero {α v : ℝ} (hv : v ≤ 0) :
    clippedReLU α v = 0 := by
  unfold clippedReLU
  simp [hv]

private lemma clippedReLU_of_ge_alpha {α v : ℝ} (hα : 0 < α) (hv : α ≤ v) :
    clippedReLU α v = α := by
  unfold clippedReLU
  have h1 : ¬ v ≤ 0 := by linarith
  have h2 : ¬ v < α := by linarith
  simp [h1, h2]

private lemma clippedReLU_of_mem_Icc {α v : ℝ} (hv0 : 0 ≤ v) (hvα : v ≤ α) :
    clippedReLU α v = v := by
  unfold clippedReLU
  split_ifs with h1 h2
  · linarith
  · rfl
  · linarith

private lemma clippedReLU_lipschitz {α u v : ℝ} (hα : 0 < α) :
    |clippedReLU α u - clippedReLU α v| ≤ |u - v| := by
  unfold clippedReLU
  split_ifs with hu1 hu2 hv1 hv2 hv1 hv2 hv1 hv2 <;>
    rw [abs_le] <;>
    constructor <;>
    linarith [le_abs_self (u - v), neg_le_abs (u - v)]

private lemma batch_eq_eta_entry {Nx Ny P : ℕ} {hP : P ≤ Nx}
    {U : Matrix (Fin Ny) (Fin Nx) ℝ} {X : Matrix (Fin Nx) (Fin P) ℝ}
    {Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ}
    (hB : IsExtendedBasis hP X Xext XextInv) (j : Fin Ny) (μ : Fin P) :
    (U * X) j μ = (U * Xext) j (Fin.castLE hP μ) := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [hB.2.2 k μ]

private lemma sum_partition_three {Ny : ℕ} {I S E : Finset (Fin Ny)}
    (hP : IsNeuronPartition I S E) (f : Fin Ny → ℝ) :
    ∑ j : Fin Ny, f j = (∑ j ∈ I, f j) + (∑ j ∈ S, f j) + (∑ j ∈ E, f j) := by
  have h1 : Disjoint (I ∪ S) E := Finset.disjoint_union_left.mpr ⟨hP.2.1, hP.2.2.1⟩
  rw [← hP.2.2.2, Finset.sum_union h1, Finset.sum_union hP.1]

private lemma card_partition_three {Ny : ℕ} {I S E : Finset (Fin Ny)}
    (hP : IsNeuronPartition I S E) :
    I.card + S.card + E.card = Ny := by
  have h1 : Disjoint (I ∪ S) E := Finset.disjoint_union_left.mpr ⟨hP.2.1, hP.2.2.1⟩
  have h2 : (I ∪ S ∪ E).card = Ny := by
    rw [hP.2.2.2, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hP.1] at h2
  exact h2

private lemma fold_min_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    s.fold min (1 : ℝ) f ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans (min_le_right _ _) ih

private lemma fold_min_le_of_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : s.fold min (1 : ℝ) f ≤ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih his)

private lemma le_fold_min {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) {a : ℝ}
    (h1 : a ≤ 1) (hf : ∀ i ∈ s, a ≤ f i) : a ≤ s.fold min (1 : ℝ) f := by
  induction s using Finset.induction_on with
  | empty => simpa
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    exact le_min (hf b (Finset.mem_insert_self b s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_eq_fold_min_of_lt_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (h : s.fold min (1 : ℝ) f < 1) :
    ∃ i ∈ s, f i = s.fold min (1 : ℝ) f := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
    rw [Finset.fold_insert ha] at h ⊢
    rcases le_total (f a) (s.fold min (1 : ℝ) f) with hle | hle
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      rw [min_eq_left hle]
    · rw [min_eq_right hle] at h ⊢
      obtain ⟨i, hi, heq⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, heq⟩

private lemma neuronHitStep_nonneg {α vi di : ℝ} (hv0 : 0 ≤ vi) (hvα : vi ≤ α) :
    0 ≤ neuronHitStep α vi di := by
  unfold neuronHitStep
  split_ifs with h1 h2
  · exact div_nonneg hv0 (by linarith)
  · exact div_nonneg (by linarith) (le_of_lt h2)
  · norm_num

private lemma neuronHitStep_mem_Icc {α vi di t : ℝ} (hv0 : 0 ≤ vi) (hvα : vi ≤ α)
    (ht0 : 0 ≤ t) (ht : t ≤ neuronHitStep α vi di) :
    0 ≤ vi + t * di ∧ vi + t * di ≤ α := by
  unfold neuronHitStep at ht
  split_ifs at ht with h1 h2
  · have hpos : 0 < -di := by linarith
    have hmul : t * (-di) ≤ vi := (le_div_iff₀ hpos).mp ht
    constructor <;> nlinarith
  · have hmul : t * di ≤ α - vi := (le_div_iff₀ h2).mp ht
    constructor <;> nlinarith
  · have hd0 : di = 0 := by linarith
    rw [hd0, mul_zero, add_zero]
    exact ⟨hv0, hvα⟩

private lemma neuronHitStep_hit_and_cross {α vi di : ℝ}
    (h_lt : neuronHitStep α vi di < 1) :
    (vi + neuronHitStep α vi di * di = 0 ∨ vi + neuronHitStep α vi di * di = α) ∧
    ∀ t : ℝ, neuronHitStep α vi di < t → vi + t * di < 0 ∨ α < vi + t * di := by
  unfold neuronHitStep at h_lt ⊢
  split_ifs at h_lt ⊢ with h1 h2
  · have hdi_ne : di ≠ 0 := ne_of_lt h1
    have hpos : 0 < -di := by linarith
    refine ⟨Or.inl ?_, fun t ht => Or.inl ?_⟩
    · field_simp [hdi_ne]; ring
    · have hmul : vi < t * (-di) := (div_lt_iff₀ hpos).mp ht
      linarith
  · have hne : di ≠ 0 := ne_of_gt h2
    refine ⟨Or.inr ?_, fun t ht => Or.inr ?_⟩
    · field_simp [hne]; ring
    · have hmul : α - vi < t * di := (div_lt_iff₀ h2).mp ht
      linarith
  · linarith

theorem solution_eta_basis_and_restricted_drift_invariance :
    StatementEtaBasisAndRestrictedDriftInvariance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α u v hα
    have hmin := clippedReLU_eq_min_max (v := v) hα
    refine ⟨hmin, ?_, ?_, ?_, clippedReLU_lipschitz hα⟩
    · rw [hmin]
      exact le_min (le_max_right v 0) (le_of_lt hα)
    · rw [hmin]
      exact min_le_right _ _
    · intro huv
      rw [clippedReLU_eq_min_max hα, hmin]
      exact min_le_min_right α (max_le_max_right 0 huv)
  · intro Nx Ny Nz P hP α W U X Xext XextInv b hB
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, hB.1, Matrix.mul_one]
    · ext i μ
      unfold batchReadout etaReadout
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [batch_eq_eta_entry hB j μ]
  · intro Nx Ny Nz P hP α W b η δη hα hstep
    ext r μ
    obtain ⟨I, S, E, hpart, hI, hS, hE, hker⟩ := hstep μ
    unfold etaReadout
    have hdiff :
        (∑ j : Fin Ny, W r j * clippedReLU α ((η + δη) j (Fin.castLE hP μ) + b j)) -
          (∑ j : Fin Ny, W r j * clippedReLU α (η j (Fin.castLE hP μ) + b j)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      rw [sum_partition_three hpart]
      have hSI :
          ∑ j ∈ I, (W r j * clippedReLU α ((η + δη) j (Fin.castLE hP μ) + b j) -
            W r j * clippedReLU α (η j (Fin.castLE hP μ) + b j)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        have h1 := (hI j hj).1
        have h2 := (hI j hj).2
        simp only [Matrix.add_apply]
        have h2' : η j (Fin.castLE hP μ) + δη j (Fin.castLE hP μ) + b j ≤ 0 := h2
        rw [clippedReLU_of_le_zero h1, clippedReLU_of_le_zero h2']
        ring
      have hSS :
          ∑ j ∈ S, (W r j * clippedReLU α ((η + δη) j (Fin.castLE hP μ) + b j) -
            W r j * clippedReLU α (η j (Fin.castLE hP μ) + b j)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        have h1 := (hS j hj).1
        have h2 := (hS j hj).2
        simp only [Matrix.add_apply]
        rw [clippedReLU_of_ge_alpha hα h1, clippedReLU_of_ge_alpha hα h2]
        ring
      have hSE :
          ∑ j ∈ E, (W r j * clippedReLU α ((η + δη) j (Fin.castLE hP μ) + b j) -
            W r j * clippedReLU α (η j (Fin.castLE hP μ) + b j)) = 0 := by
        have hrew :
            ∑ j ∈ E, (W r j * clippedReLU α ((η + δη) j (Fin.castLE hP μ) + b j) -
              W r j * clippedReLU α (η j (Fin.castLE hP μ) + b j)) =
            ∑ j ∈ E, W r j * δη j (Fin.castLE hP μ) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          obtain ⟨h1, h2, h3, h4⟩ := hE j hj
          simp only [Matrix.add_apply]
          rw [clippedReLU_of_mem_Icc h1 h2, clippedReLU_of_mem_Icc h3 h4]
          ring
        rw [hrew]
        exact hker r
      rw [hSI, hSS, hSE]
      ring
    linarith
  · intro Ny Nz α W E v d hα hv hker
    dsimp only
    set τ := engagedMaxStep α E v d
    have hτ0 : 0 ≤ τ :=
      le_fold_min E _ (by norm_num) (fun i hi => neuronHitStep_nonneg (hv i hi).1 (hv i hi).2)
    have hτ1 : τ ≤ 1 := fold_min_le_one E _
    refine ⟨hτ0, hτ1, ?_, ?_⟩
    · intro t ht0 htτ
      refine ⟨?_, ?_⟩
      · intro i hi
        have hle : t ≤ neuronHitStep α (v i) (d i) :=
          le_trans htτ (fold_min_le_of_mem E _ hi)
        exact neuronHitStep_mem_Icc (hv i hi).1 (hv i hi).2 ht0 hle
      · intro r
        have hpull : ∑ i ∈ E, W r i * (t * d i) = t * ∑ i ∈ E, W r i * d i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
        rw [hpull, hker r, mul_zero]
    · intro hlt
      obtain ⟨i, hi, heq⟩ := exists_eq_fold_min_of_lt_one E _ hlt
      change neuronHitStep α (v i) (d i) = τ at heq
      have hhit := neuronHitStep_hit_and_cross (α := α) (vi := v i) (di := d i) (heq.symm ▸ hlt)
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · rw [← heq]
        exact hhit.1
      · intro t ht
        refine ⟨i, hi, hhit.2 t ?_⟩
        rwa [heq]
  · intro Nx Ny Nz P I S E hP hpart hcard
    have hterm : ∀ μ : Fin P, (I μ).card + (S μ).card + ((E μ).card - Nz) = Ny - Nz := by
      intro μ
      have hc := card_partition_three (hpart μ)
      have hle := hcard μ
      omega
    have hsum : ∑ μ : Fin P, ((I μ).card + (S μ).card + ((E μ).card - Nz)) = P * (Ny - Nz) := by
      simp [hterm]
    rw [hsum]
    cases P with
    | zero => simp
    | succ P' =>
      have hNzNy : Nz ≤ Ny := by
        have hc := card_partition_three (hpart ⟨0, Nat.succ_pos P'⟩)
        have hle := hcard ⟨0, Nat.succ_pos P'⟩
        omega
      have h1 : Ny * (Nx - (P' + 1)) + (P' + 1) * (Ny - Nz) + (P' + 1) * Nz = Ny * Nx := by
        have hsub1 : (P' + 1) * (Ny - Nz) + (P' + 1) * Nz = (P' + 1) * Ny := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hNzNy]
        rw [Nat.add_assoc, hsub1, Nat.mul_comm (P' + 1) Ny, ← Nat.mul_add, Nat.sub_add_cancel hP]
      omega
  · intro Ny Nz I S hNzNy hpart
    have hc := card_partition_three hpart
    simp only [Finset.card_empty, add_zero] at hc
    omega

/-! ### Helper lemmas and proof for Statement 2 -/

private lemma columnReplace_mul_X_of_ne {Nx Ny P : ℕ} {hP : P ≤ Nx}
    {U : Matrix (Fin Ny) (Fin Nx) ℝ} {X : Matrix (Fin Nx) (Fin P) ℝ}
    {Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ}
    (hB : IsExtendedBasis hP X Xext XextInv) (ν μ : Fin P) (hμν : μ ≠ ν)
    (col : Fin Ny → ℝ) (j : Fin Ny) :
    ((etaColumnReplace (U * Xext) (Fin.castLE hP ν) col * XextInv) * X) j μ =
      (U * X) j μ := by
  set η' := etaColumnReplace (U * Xext) (Fin.castLE hP ν) col
  rw [batch_eq_eta_entry hB j μ, batch_eq_eta_entry hB j μ]
  rw [Matrix.mul_assoc, hB.2.1, Matrix.mul_one]
  unfold η' etaColumnReplace
  have hne : Fin.castLE hP μ ≠ Fin.castLE hP ν := by
    intro h
    apply hμν
    have hval : (Fin.castLE hP μ).val = (Fin.castLE hP ν).val := congrArg Fin.val h
    exact Fin.ext hval
  simp [hne]

private lemma columnReplace_mul_X_self {Nx Ny P : ℕ} {hP : P ≤ Nx}
    {U : Matrix (Fin Ny) (Fin Nx) ℝ} {X : Matrix (Fin Nx) (Fin P) ℝ}
    {Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ}
    (hB : IsExtendedBasis hP X Xext XextInv) (ν : Fin P)
    (col : Fin Ny → ℝ) (j : Fin Ny) :
    ((etaColumnReplace (U * Xext) (Fin.castLE hP ν) col * XextInv) * X) j ν = col j := by
  set η' := etaColumnReplace (U * Xext) (Fin.castLE hP ν) col
  rw [batch_eq_eta_entry hB j ν, Matrix.mul_assoc, hB.2.1, Matrix.mul_one]
  simp [η', etaColumnReplace]

theorem solution_allocation_zero_interference_and_orthogonality :
    StatementAllocationZeroInterferenceAndOrthogonality := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Nx Ny Nz P hP α W U X Xext XextInv b ν col hB
    dsimp only
    intro μ hμν
    refine ⟨?_, ?_⟩
    · intro j
      exact columnReplace_mul_X_of_ne hB ν μ hμν col j
    · intro i
      unfold batchReadout
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [columnReplace_mul_X_of_ne hB ν μ hμν col j]
  · intro Ny α lam z w b v _ hdis
    funext i
    unfold etaGradStep clippedReLUDeriv
    have hnd : ¬ (0 < v i + b i ∧ v i + b i < α) := by
      rcases hdis i with h1 | h2 <;> intro ⟨ha, hb⟩ <;> linarith
    simp [hnd]
  · intro Ny α lam z w b hα
    dsimp only
    intro hin
    set v0 : Fin Ny → ℝ := fun i => α / 2 - b i
    set J0 := scalarResidual α w b v0 z
    set SW := ∑ i : Fin Ny, (w i) ^ 2
    set v1 := etaGradStep α lam w b v0 z
    have hv0_eq : ∀ i : Fin Ny, v0 i + b i = α / 2 := fun i => by simp [v0]
    have hderiv1 : ∀ i : Fin Ny, clippedReLUDeriv α (v0 i + b i) = 1 := by
      intro i
      rw [hv0_eq i]
      unfold clippedReLUDeriv
      have h1 : 0 < α / 2 := by linarith
      have h2 : α / 2 < α := by linarith
      simp [h1, h2]
    have hv1_eq : ∀ i : Fin Ny, v1 i + b i = α / 2 - 2 * lam * J0 * w i := by
      intro i
      unfold v1 etaGradStep
      rw [hderiv1 i]
      have h0 : v0 i = α / 2 - b i := rfl
      rw [h0]
      ring
    have hJ0_eq : J0 = (∑ i : Fin Ny, w i * (α / 2)) - z := by
      unfold J0 scalarResidual
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hv0_eq i, clippedReLU_of_mem_Icc (by linarith) (by linarith)]
    have hJ1 : scalarResidual α w b v1 z = (1 - 2 * lam * SW) * J0 := by
      unfold scalarResidual
      have hsum :
          ∑ i : Fin Ny, w i * clippedReLU α (v1 i + b i) =
            (∑ i : Fin Ny, w i * (α / 2)) - 2 * lam * J0 * SW := by
        have hterm :
            ∑ i : Fin Ny, w i * clippedReLU α (v1 i + b i) =
              ∑ i : Fin Ny, (w i * (α / 2) - 2 * lam * J0 * (w i) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hv1_eq i, clippedReLU_of_mem_Icc (le_of_lt (hin i).1) (le_of_lt (hin i).2)]
          ring
        rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum]
      linarith [hJ0_eq]
    refine ⟨hJ1, ?_, ?_, ?_⟩
    · rw [hJ1]; ring
    · intro hSW hJ0ne hlam0 hlam1
      rw [hJ1]
      have hfac_lt : (1 - 2 * lam * SW) ^ 2 < 1 := by
        have h2 : 2 * lam * SW < 2 := by
          have h := mul_lt_mul_of_pos_right hlam1 hSW
          rw [div_mul_cancel₀ _ (ne_of_gt hSW)] at h
          linarith
        have h1 : 0 < 2 * lam * SW := by positivity
        nlinarith
      have hJ2 : 0 < J0 ^ 2 := sq_pos_of_ne_zero hJ0ne
      nlinarith
    · intro hSW hlam
      rw [hJ1, hlam]
      have hSWne : SW ≠ 0 := ne_of_gt hSW
      field_simp [hSWne]
      ring
  · intro Nx Ny α lam zν w b U xν xμ
    dsimp only
    have hmul :
        ∀ (y : Fin Nx → ℝ) (i : Fin Ny),
          ((uGradDelta α lam w b U xν zν).mulVec y) i =
            -2 * lam * scalarResidual α w b (U.mulVec xν) zν *
              w i * clippedReLUDeriv α ((U.mulVec xν) i + b i) *
              (∑ j : Fin Nx, xν j * y j) := by
      intro y i
      simp only [Matrix.mulVec, dotProduct, uGradDelta]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    refine ⟨hmul xμ, ?_, ?_⟩
    · intro horth i
      rw [hmul xμ i, horth, mul_zero]
    · intro c hc i
      rw [hmul xν i]
      have hsq : ∑ j : Fin Nx, xν j * xν j = c := by
        rw [← hc]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      rw [hsq]
      unfold etaGradStep
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fig4InputMat, fig4InputInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [fig4InputMat, fig4InputInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · simp [fig4InputMat, Fin.sum_univ_two]; norm_num
    · dsimp only
      refine ⟨?_, ?_, ?_⟩
      · unfold scalarResidual clippedReLU
        simp [Fin.sum_univ_two]
        norm_num
      · unfold scalarResidual clippedReLU
        simp [Fin.sum_univ_two]
        norm_num
      · intro δ hδ0 hδ1
        have hbounds := abs_le.mp hδ1
        have hd1 : 0 ≤ (2 : ℝ) + δ ∧ (2 : ℝ) + δ ≤ 5 := by constructor <;> linarith
        have hs1 : 0 ≤ (4 : ℝ) + δ ∧ (4 : ℝ) + δ ≤ 5 := by constructor <;> linarith
        have hs2 : (-10 : ℝ) + δ ≤ 0 := by linarith
        constructor
        · unfold scalarResidual
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            add_zero, one_mul]
          rw [clippedReLU_of_mem_Icc hd1.1 hd1.2]
          have hrew : (2 + δ) + (2 + δ) - 4 = 2 * δ := by ring
          rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · unfold scalarResidual
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            add_zero, one_mul]
          rw [clippedReLU_of_mem_Icc hs1.1 hs1.2, clippedReLU_of_le_zero hs2]
          have hrew : (4 + δ) + 0 - 4 = δ := by ring
          rw [hrew]

/-! ### Helper lemmas and proof for Statement 3 (Published Errata Audit) -/

private lemma hasDerivAt_clippedReLU {α η1 : ℝ} (h0 : 0 < η1) (hα : η1 < α) :
    HasDerivAt (clippedReLU α) 1 η1 := by
  have hev : clippedReLU α =ᶠ[nhds η1] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, hα⟩] with t ht
    exact clippedReLU_of_mem_Icc (le_of_lt ht.1) (le_of_lt ht.2)
  exact (hasDerivAt_id η1).congr_of_eventuallyEq hev

theorem solution_published_errata_audit :
    StatementPublishedErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α w1 w2 z2 η1 η2 h0 hα
    have hcd1 : clippedReLUDeriv α η1 = 1 := by
      unfold clippedReLUDeriv
      simp [h0, hα]
    have hbase : HasDerivAt (fun t => toyResidual2 α w1 w2 z2 t η2) (eq10ExactDerivJ2 α w1 η1) η1 := by
      unfold toyResidual2 eq10ExactDerivJ2
      rw [hcd1, mul_one]
      have h1 := (hasDerivAt_clippedReLU h0 hα).const_mul w1
      rw [mul_one] at h1
      exact (h1.add_const (w2 * clippedReLU α η2)).sub_const z2
    have hsq :
        HasDerivAt (fun t => (toyResidual2 α w1 w2 z2 t η2) ^ 2)
          (eq10ExactDerivJ2Sq α w1 w2 z2 η1 η2) η1 := by
      have hp := hbase.fun_pow 2
      have hEq :
          (2 : ℝ) * toyResidual2 α w1 w2 z2 η1 η2 ^ (2 - 1) * eq10ExactDerivJ2 α w1 η1 =
            eq10ExactDerivJ2Sq α w1 w2 z2 η1 η2 := by
        unfold eq10ExactDerivJ2 eq10ExactDerivJ2Sq
        rw [hcd1]
        ring
      simpa only [Nat.cast_ofNat, hEq] using hp
    refine ⟨hbase, hsq, ?_, ?_⟩
    · unfold eq10PrintedDerivJ2 eq10ExactDerivJ2
      rw [hcd1]
      ring
    · intro hw1
      unfold eq10PrintedDerivJ2 eq10ExactDerivJ2
      rw [hcd1]
      constructor
      · intro heq
        have hdiff : (2 * toyResidual2 α w1 w2 z2 η1 η2 - 1) * w1 = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · linarith
        · exact absurd h2 hw1
      · intro hJ
        rw [hJ]
        ring
  · dsimp only
    unfold eq10ExactDerivJ2 eq10PrintedDerivJ2 eq10ExactDerivJ2Sq toyResidual2 clippedReLU clippedReLUDeriv
    norm_num
  · intro Ny Nz M W k hker
    refine ⟨?_, ?_⟩
    · intro r c
      unfold driftEngagedExact
      calc ∑ i : Fin Ny, W r i * ∑ j : Fin M, c j * k i j
          = ∑ i : Fin Ny, ∑ j : Fin M, c j * (W r i * k i j) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
        _ = ∑ j : Fin M, ∑ i : Fin Ny, c j * (W r i * k i j) := Finset.sum_comm
        _ = ∑ j : Fin M, c j * ∑ i : Fin Ny, W r i * k i j := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [← Finset.mul_sum]
        _ = 0 := by
              refine Finset.sum_eq_zero ?_
              intro j _
              rw [hker r j, mul_zero]
    · intro r c
      unfold driftEngagedPrintedI186
      calc ∑ i : Fin Ny, W r i * ∑ j : Fin M, c i j * k i j
          = ∑ i : Fin Ny, ∑ j : Fin M, W r i * k i j * c i j := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
        _ = ∑ j : Fin M, ∑ i : Fin Ny, W r i * k i j * c i j := Finset.sum_comm
  · dsimp only
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_gt1 : 1 < Real.sqrt 2 := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hstep_pos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
    have hstep_lt : 1 / (2 * Real.sqrt 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two]
    · simp [hsq2_sq]
    · unfold scalarResidual driftEngagedExact
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero, one_mul, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      have h1 : (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
      have h2 : (1 / 2 : ℝ) * -(1 / Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by ring
      rw [h1, h2]
      rw [clippedReLU_of_mem_Icc (by linarith) (by linarith),
          clippedReLU_of_mem_Icc (by linarith) (by linarith)]
      ring
    · unfold scalarResidual driftEngagedPrintedI186
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero, one_mul, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      have h1 : (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
      have h2 : (-(1 / 2 : ℝ)) * -(1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
      rw [h1, h2]
      rw [clippedReLU_of_mem_Icc (by linarith) (by linarith)]
      field_simp [ne_of_gt hsq2_pos]
      ring
    · simp [Fin.sum_univ_two, hsq2_sq]
      norm_num
  · intro Nx σ M hpos
    have hmode : ∀ μ : Fin Nx, ∑ j : Fin Nx, (σ ^ 2 / etaWeightScaleSq M μ) * (M μ j) ^ 2 = σ ^ 2 := by
      intro μ
      rw [← Finset.mul_sum]
      change (σ ^ 2 / etaWeightScaleSq M μ) * etaWeightScaleSq M μ = σ ^ 2
      exact div_mul_cancel₀ _ (ne_of_gt (hpos μ))
    refine ⟨hmode, ?_, ?_⟩
    · unfold inducedWeightEntryVar
      rw [Finset.sum_comm]
      simp [hmode]
    · intro hMtM hMMt j
      have hrow1 : ∀ μ : Fin Nx, etaWeightScaleSq M μ = 1 := by
        intro μ
        have h := congrFun (congrFun hMMt μ) μ
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
        unfold etaWeightScaleSq
        have hsq : ∑ k : Fin Nx, (M μ k) ^ 2 = ∑ k : Fin Nx, M μ k * M μ k := by
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
        rw [hsq]
        exact h
      have hcol1 : ∑ μ : Fin Nx, (M μ j) ^ 2 = 1 := by
        have h := congrFun (congrFun hMtM j) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
        have hsq : ∑ μ : Fin Nx, (M μ j) ^ 2 = ∑ μ : Fin Nx, M μ j * M μ j := by
          refine Finset.sum_congr rfl ?_
          intro μ _
          ring
        rw [hsq]
        exact h
      unfold inducedWeightEntryVar
      simp only [hrow1, div_one]
      rw [← Finset.mul_sum, hcol1, mul_one]
  · intro σ
    constructor
    · unfold inducedWeightEntryVar etaWeightScaleSq fig4InputInv
      simp [Fin.sum_univ_two]
      ring
    · unfold inducedWeightEntryVar etaWeightScaleSq fig4InputInv
      simp [Fin.sum_univ_two]
      ring

/-! ### Helper lemmas and proof for Statement 4 (Entropic Volume & Susceptibility) -/

private lemma stratumVol_pos {Ny k : ℕ} {R z : ℝ} (hk1 : 1 ≤ k) (hkNy : k ≤ Ny)
    (hR : 0 < R) (hz : 0 < z) :
    0 < stratumVol Ny k R z := by
  unfold stratumVol
  have hch : (0 : ℝ) < (Nat.choose Ny k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkNy
  have hsq : (0 : ℝ) < Real.sqrt (k : ℝ) := by
    exact Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
  have hfac : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  positivity

private lemma totalManifoldVol_pos {Ny : ℕ} {R z : ℝ} (hNy : 1 ≤ Ny) (hR : 0 < R) (hz : 0 < z) :
    0 < totalManifoldVol Ny R z := by
  unfold totalManifoldVol
  refine Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hNy⟩⟩
  have hmem := Finset.mem_Icc.mp hk
  exact stratumVol_pos hmem.1 hmem.2 hR hz

private lemma stratumVol_ratio {Ny k : ℕ} {R z : ℝ} (hk1 : 1 ≤ k) (hkNy : k < Ny)
    (hR : 0 < R) (hz : 0 < z) :
    stratumVol Ny (k + 1) R z / stratumVol Ny k R z =
      ((Ny - k : ℝ) / ((k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)))) * (z / R) := by
  unfold stratumVol
  have hchoose_nat : Nat.choose Ny (k + 1) * (k + 1) = Nat.choose Ny k * (Ny - k) := by
    have h := Nat.choose_succ_right_eq Ny k
    linarith
  have hchoose : (Nat.choose Ny (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (Nat.choose Ny k : ℝ) * ((Ny : ℝ) - (k : ℝ)) := by
    have hcast : ((Nat.choose Ny (k + 1) * (k + 1) : ℕ) : ℝ) =
        ((Nat.choose Ny k * (Ny - k) : ℕ) : ℝ) := by exact_mod_cast hchoose_nat
    push_cast [Nat.cast_sub (le_of_lt hkNy)] at hcast
    exact hcast
  have hfac_nat : Nat.factorial k = k * Nat.factorial (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ]
  have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
    exact_mod_cast hfac_nat
  have hk_sub : k + 1 - 1 = k := by omega
  have hpow_z : z ^ k = z * z ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ, mul_comm]
  have hpow_R : R ^ (Ny - k) = R * R ^ (Ny - (k + 1)) := by
    have hsub : Ny - k = (Ny - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  have hch_pos : (0 : ℝ) < (Nat.choose Ny k : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hkNy)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k - 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqkp1_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hkp1_pos
  have hsq_mul : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) =
      Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_mul (le_of_lt hk_pos) ((k : ℝ) + 1)
  have hsqkp1_sq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
    Real.mul_self_sqrt (le_of_lt hkp1_pos)
  rw [hk_sub, hfac, hpow_z, hpow_R, hsq_mul]
  have hch_rew : (Nat.choose Ny (k + 1) : ℝ) =
      (Nat.choose Ny k : ℝ) * ((Ny : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) := by
    rw [eq_div_iff (ne_of_gt hkp1_pos)]
    exact hchoose
  rw [hch_rew]
  have hzpow_ne : z ^ (k - 1) ≠ 0 := by positivity
  have hRpow_ne : R ^ (Ny - (k + 1)) ≠ 0 := by positivity
  have hcast_kp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast_kp1]
  field_simp [ne_of_gt hch_pos, ne_of_gt hfac_pos, ne_of_gt hk_pos, ne_of_gt hkp1_pos,
    ne_of_gt hsqk_pos, ne_of_gt hsqkp1_pos, ne_of_gt hR, hzpow_ne, hRpow_ne]
  nlinarith [hsqkp1_sq]

private lemma hasDerivAt_stratumVol {Ny k : ℕ} {R z : ℝ} (hkNy : k ≤ Ny) (hR : 0 < R) :
    HasDerivAt (fun r => stratumVol Ny k r z)
      ((((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z) R := by
  unfold stratumVol
  set c : ℝ := (Nat.choose Ny k : ℝ) * Real.sqrt (k : ℝ) / (Nat.factorial (k - 1) : ℝ) * z ^ (k - 1)
  have hp : HasDerivAt (fun r : ℝ => r ^ (Ny - k)) (((Ny - k : ℕ) : ℝ) * R ^ (Ny - k - 1)) R :=
    hasDerivAt_pow (Ny - k) R
  have hc := hp.const_mul c
  have hEq :
      c * (((Ny - k : ℕ) : ℝ) * R ^ (Ny - k - 1)) =
        (((Ny : ℝ) - (k : ℝ)) / R) * (c * R ^ (Ny - k)) := by
    rw [Nat.cast_sub hkNy]
    by_cases hkn : k = Ny
    · subst hkn; simp
    · have hlt : k < Ny := lt_of_le_of_ne hkNy hkn
      have hpow : R ^ (Ny - k) = R * R ^ (Ny - k - 1) := by
        have hsub : Ny - k = (Ny - k - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ, mul_comm]
      rw [hpow]
      field_simp [ne_of_gt hR]
  simpa only [hEq] using hc

private lemma variance_eq_moment_diff {Ny : ℕ} {R z : ℝ} (hNy : 1 ≤ Ny) (hR : 0 < R) (hz : 0 < z) :
    let D := totalManifoldVol Ny R z
    let N := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k R z
    let M2 := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) ^ 2 * stratumVol Ny k R z
    varianceEngagedCount Ny R z = (M2 * D - N ^ 2) / D ^ 2 := by
  dsimp only
  set D := totalManifoldVol Ny R z
  set N := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k R z
  set M2 := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) ^ 2 * stratumVol Ny k R z
  have hD : D ≠ 0 := ne_of_gt (totalManifoldVol_pos hNy hR hz)
  unfold varianceEngagedCount expectedEngagedCount
  change (∑ k ∈ Finset.Icc 1 Ny, ((k : ℝ) - N / D) ^ 2 * stratumVol Ny k R z) / D =
    (M2 * D - N ^ 2) / D ^ 2
  have hexp :
      ∑ k ∈ Finset.Icc 1 Ny, ((k : ℝ) - N / D) ^ 2 * stratumVol Ny k R z =
        M2 - 2 * (N / D) * N + (N / D) ^ 2 * D := by
    have h1 :
        ∑ k ∈ Finset.Icc 1 Ny, ((k : ℝ) - N / D) ^ 2 * stratumVol Ny k R z =
          ∑ k ∈ Finset.Icc 1 Ny,
            ((k : ℝ) ^ 2 * stratumVol Ny k R z -
             2 * (N / D) * ((k : ℝ) * stratumVol Ny k R z) +
             (N / D) ^ 2 * stratumVol Ny k R z) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hexp]
  field_simp [hD]
  ring

theorem solution_entropic_volume_concentration_and_sparsity_bias :
    StatementEntropicVolumeConcentrationAndSparsityBias := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n R r hn hR hr0 hrR
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_sub : n - 1 + 1 = n := by omega
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_sub
    have h0pow : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    have hRne : R ≠ 0 := ne_of_gt hR
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrew : (fun x : ℝ => ballRadialPDF n R x) =
          (fun x : ℝ => ((n : ℝ) / R ^ n) * x ^ (n - 1)) := by
        funext x; unfold ballRadialPDF; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, hn_sub, h0pow, sub_zero, hn_cast]
      field_simp [ne_of_gt hn_pos, hRne]
    · have hrew : (fun x : ℝ => ballRadialPDF n R x) =
          (fun x : ℝ => ((n : ℝ) / R ^ n) * x ^ (n - 1)) := by
        funext x; unfold ballRadialPDF; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, hn_sub, h0pow, sub_zero,
          hn_cast, div_pow]
      field_simp [ne_of_gt hn_pos, hRne]
    · have hrew : (fun x : ℝ => x * ballRadialPDF n R x) =
          (fun x : ℝ => ((n : ℝ) / R ^ n) * x ^ n) := by
        funext x
        unfold ballRadialPDF
        have hxpow : x * x ^ (n - 1) = x ^ n := by
          conv_rhs => rw [← hn_sub]
          rw [pow_succ, mul_comm]
        calc x * ((n : ℝ) * x ^ (n - 1) / R ^ n)
            = ((n : ℝ) / R ^ n) * (x * x ^ (n - 1)) := by ring
          _ = ((n : ℝ) / R ^ n) * x ^ n := by rw [hxpow]
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, pow_succ]
      have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hRne, hnp1]
    · have hrew : (fun x : ℝ => x ^ 2 * ballRadialPDF n R x) =
          (fun x : ℝ => ((n : ℝ) / R ^ n) * x ^ (n + 1)) := by
        funext x
        unfold ballRadialPDF
        have hxpow : x ^ 2 * x ^ (n - 1) = x ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc x ^ 2 * ((n : ℝ) * x ^ (n - 1) / R ^ n)
            = ((n : ℝ) / R ^ n) * (x ^ 2 * x ^ (n - 1)) := by ring
          _ = ((n : ℝ) / R ^ n) * x ^ (n + 1) := by rw [hxpow]
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
      have hRpow : R ^ (n + 1 + 1) = R ^ n * R ^ 2 := by rw [← pow_add]
      rw [hRpow]
      push_cast
      have hnp2 : (n : ℝ) + 2 ≠ 0 := by linarith
      field_simp [hRne, hnp2]
      ring
  · intro n1 n2 R r hn1 hn12 hr0 hrR
    have hR0 : 0 < R := lt_trans hr0 hrR
    have hrat_pos : 0 < r / R := div_pos hr0 hR0
    have hrat_lt : r / R < 1 := (div_lt_one hR0).mpr hrR
    constructor
    · exact pow_lt_pow_right_of_lt_one₀ hrat_pos hrat_lt hn12
    · have hn1_lt : (n1 : ℝ) < (n2 : ℝ) := by exact_mod_cast hn12
      have hd1 : 0 < (n1 : ℝ) + 1 := by positivity
      have hd2 : 0 < (n2 : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hd1 hd2]
      nlinarith
  · intro n ε hε0 hε1
    have h1 : 1 - ε ≤ Real.exp (-ε) := by
      have h := Real.add_one_le_exp (-ε)
      linarith
    have h2 : (1 - ε) ^ n ≤ (Real.exp (-ε)) ^ n :=
      pow_le_pow_left₀ (by linarith) h1 n
    rw [← Real.exp_nat_mul] at h2
    have hmul : (n : ℝ) * -ε = -ε * (n : ℝ) := by ring
    rwa [hmul] at h2
  · norm_num
  · intro R z hz hzR
    have hR0 : 0 < R := lt_trans hz hzR
    have hd_pos : 0 < diskDenseLen z := by
      unfold diskDenseLen
      positivity
    have hs_pos : 0 < diskSparseLen R z := by
      unfold diskSparseLen
      have hsub : 0 < R ^ 2 - z ^ 2 := by nlinarith
      positivity
    have hsq_s : (diskSparseLen R z) ^ 2 = 4 * (R ^ 2 - z ^ 2) := by
      unfold diskSparseLen
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      norm_num
    have hsq_d : (diskDenseLen z) ^ 2 = 2 * z ^ 2 := by
      unfold diskDenseLen
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hrc_pos : 0 < Real.sqrt (3 / 2) * z := by positivity
    have hsq_rc : (Real.sqrt (3 / 2) * z) ^ 2 = (3 / 2 : ℝ) * z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hlt
        have hsq : (diskSparseLen R z) ^ 2 < (diskDenseLen z) ^ 2 := by nlinarith
        rw [hsq_s, hsq_d] at hsq
        nlinarith [hsq_rc]
      · intro hlt
        have hsq : R ^ 2 < (Real.sqrt (3 / 2) * z) ^ 2 := by nlinarith
        rw [hsq_rc] at hsq
        nlinarith [hsq_s, hsq_d]
    · constructor
      · intro heq
        have hsq : (diskSparseLen R z) ^ 2 = (diskDenseLen z) ^ 2 := by rw [heq]
        rw [hsq_s, hsq_d] at hsq
        have hRsq : R ^ 2 = (Real.sqrt (3 / 2) * z) ^ 2 := by linarith [hsq_rc]
        nlinarith
      · intro heq
        have hsq : (diskSparseLen R z) ^ 2 = (diskDenseLen z) ^ 2 := by
          rw [hsq_s, hsq_d, heq, hsq_rc]
          ring
        nlinarith
    · constructor
      · intro hlt
        have hsq : (diskDenseLen z) ^ 2 < (diskSparseLen R z) ^ 2 := by nlinarith
        rw [hsq_s, hsq_d] at hsq
        nlinarith [hsq_rc]
      · intro hlt
        have hsq : (Real.sqrt (3 / 2) * z) ^ 2 < R ^ 2 := by nlinarith
        rw [hsq_rc] at hsq
        nlinarith [hsq_s, hsq_d]
  · intro R1 R2 z hz hz1 h12
    have hD : 0 < diskDenseLen z := by unfold diskDenseLen; positivity
    have hS1 : 0 < diskSparseLen R1 z := by
      unfold diskSparseLen
      have : 0 < R1 ^ 2 - z ^ 2 := by nlinarith
      positivity
    have hS2 : 0 < diskSparseLen R2 z := by
      unfold diskSparseLen
      have : 0 < R2 ^ 2 - z ^ 2 := by nlinarith
      positivity
    have hS12 : diskSparseLen R1 z < diskSparseLen R2 z := by
      unfold diskSparseLen
      have hsub : R1 ^ 2 - z ^ 2 < R2 ^ 2 - z ^ 2 := by nlinarith
      have hsq : Real.sqrt (R1 ^ 2 - z ^ 2) < Real.sqrt (R2 ^ 2 - z ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) hsub
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro Ny k R z hk1 hkNy hR hz
    exact stratumVol_ratio hk1 hkNy hR hz
  · intro Ny R z hNy hR hz
    refine ⟨?_, ?_⟩
    · intro hRlarge k hk1 hkNy
      have hVk : 0 < stratumVol Ny k R z := stratumVol_pos hk1 (le_of_lt hkNy) hR hz
      have hrat := stratumVol_ratio hk1 hkNy hR hz
      rw [← div_lt_one hVk, hrat]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hNy_sub : (Ny : ℝ) - (k : ℝ) ≤ (Ny : ℝ) - 1 := by linarith
      have hprod_ge : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
      have hsq_ge : Real.sqrt 2 ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) :=
        Real.sqrt_le_sqrt hprod_ge
      have hden_ge : Real.sqrt 2 ≤ (k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by
        calc Real.sqrt 2 ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := hsq_ge
          _ = 1 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by ring
          _ ≤ (k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hk_ge1 (Real.sqrt_nonneg _)
      have hden_pos : 0 < (k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by positivity
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hnum_nn : 0 ≤ (Ny : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (Ny : ℝ) := by exact_mod_cast (le_of_lt hkNy)
        linarith
      have hfrac : ((Ny : ℝ) - (k : ℝ)) / ((k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) ≤
          ((Ny : ℝ) - 1) / Real.sqrt 2 := by
        rw [div_le_div_iff₀ hden_pos hsq2_pos]
        calc ((Ny : ℝ) - (k : ℝ)) * Real.sqrt 2
            ≤ ((Ny : ℝ) - 1) * Real.sqrt 2 := mul_le_mul_of_nonneg_right hNy_sub (le_of_lt hsq2_pos)
          _ ≤ ((Ny : ℝ) - 1) * ((k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hden_ge (by
              have : (2 : ℝ) ≤ (Ny : ℝ) := by exact_mod_cast hNy
              linarith)
      have hprod_lt :
          ((Ny : ℝ) - (k : ℝ)) / ((k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) * (z / R) < 1 := by
        have hstep1 :
            ((Ny : ℝ) - (k : ℝ)) / ((k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) * (z / R) ≤
              (((Ny : ℝ) - 1) / Real.sqrt 2) * (z / R) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        have hstep2 : (((Ny : ℝ) - 1) / Real.sqrt 2) * (z / R) < 1 := by
          rw [show (((Ny : ℝ) - 1) / Real.sqrt 2) * (z / R) =
              (((Ny : ℝ) - 1) / Real.sqrt 2 * z) / R by ring]
          exact (div_lt_one hR).mpr hRlarge
        exact lt_of_le_of_lt hstep1 hstep2
      exact hprod_lt
    · intro hRsmall
      have hV1 : 0 < stratumVol Ny 1 R z := stratumVol_pos (le_refl 1) (by omega) hR hz
      have hrat := stratumVol_ratio (Ny := Ny) (k := 1) (le_refl 1) (by omega) hR hz
      rw [← one_lt_div hV1, hrat]
      have hrew :
          (((Ny : ℝ) - (1 : ℕ)) / ((1 : ℕ) * Real.sqrt ((1 : ℕ) * ((1 : ℕ) + 1)))) * (z / R) =
            (((Ny : ℝ) - 1) / Real.sqrt 2 * z) / R := by
        push_cast
        have h2 : (1 : ℝ) * (1 + 1) = 2 := by norm_num
        rw [h2]
        ring
      rw [hrew]
      exact (one_lt_div hR).mpr hRsmall
  · intro Ny R z hNy hR hz
    have hD_pos : 0 < totalManifoldVol Ny R z := totalManifoldVol_pos (by omega) hR hz
    have hvar_pos : 0 < varianceEngagedCount Ny R z := by
      unfold varianceEngagedCount
      refine div_pos ?_ hD_pos
      set E := expectedEngagedCount Ny R z
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 Ny := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
      have h2_mem : (2 : ℕ) ∈ Finset.Icc 1 Ny := Finset.mem_Icc.mpr ⟨by omega, hNy⟩
      have hV1 : 0 < stratumVol Ny 1 R z := stratumVol_pos (le_refl 1) (by omega) hR hz
      have hV2 : 0 < stratumVol Ny 2 R z := stratumVol_pos (by omega) hNy hR hz
      have hnn : ∀ k ∈ Finset.Icc 1 Ny, 0 ≤ ((k : ℝ) - E) ^ 2 * stratumVol Ny k R z := by
        intro k hk
        have hm := Finset.mem_Icc.mp hk
        exact mul_nonneg (sq_nonneg _) (le_of_lt (stratumVol_pos hm.1 hm.2 hR hz))
      by_cases hE1 : E = 1
      · refine Finset.sum_pos' hnn ⟨2, h2_mem, ?_⟩
        rw [hE1]
        have hsq : ((2 : ℝ) - 1) ^ 2 = 1 := by norm_num
        push_cast
        rw [hsq, one_mul]
        exact hV2
      · refine Finset.sum_pos' hnn ⟨1, h1_mem, ?_⟩
        have hsq : 0 < ((1 : ℝ) - E) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hE1))
        push_cast
        exact mul_pos hsq hV1
    refine ⟨hvar_pos, ?_⟩
    set D := totalManifoldVol Ny R z
    set N := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k R z
    set M2 := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) ^ 2 * stratumVol Ny k R z
    have hD_deriv :
        HasDerivAt (fun r => totalManifoldVol Ny r z) (((Ny : ℝ) * D - N) / R) R := by
      unfold totalManifoldVol
      have hsum :
          HasDerivAt (fun r => ∑ k ∈ Finset.Icc 1 Ny, stratumVol Ny k r z)
            (∑ k ∈ Finset.Icc 1 Ny, (((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z) R := by
        have h := HasDerivAt.fun_sum (u := Finset.Icc 1 Ny)
          (A := fun k r => stratumVol Ny k r z)
          (A' := fun k => (((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z)
          (fun k hk => hasDerivAt_stratumVol (Finset.mem_Icc.mp hk).2 hR)
        simpa using h
      have hEq :
          ∑ k ∈ Finset.Icc 1 Ny, (((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z =
            ((Ny : ℝ) * D - N) / R := by
        have h1 :
            ∑ k ∈ Finset.Icc 1 Ny, (((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z =
              (1 / R) * ∑ k ∈ Finset.Icc 1 Ny,
                ((Ny : ℝ) * stratumVol Ny k R z - (k : ℝ) * stratumVol Ny k R z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (1 / R) * ((Ny : ℝ) * D - N) = ((Ny : ℝ) * D - N) / R
        ring
      rwa [hEq] at hsum
    have hN_deriv :
        HasDerivAt (fun r => ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k r z)
          (((Ny : ℝ) * N - M2) / R) R := by
      have hsum :
          HasDerivAt (fun r => ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k r z)
            (∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z)) R := by
        have h := HasDerivAt.fun_sum (u := Finset.Icc 1 Ny)
          (A := fun k r => (k : ℝ) * stratumVol Ny k r z)
          (A' := fun k => (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z))
          (fun k hk => (hasDerivAt_stratumVol (Finset.mem_Icc.mp hk).2 hR).const_mul (k : ℝ))
        simpa using h
      have hEq :
          ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z) =
            ((Ny : ℝ) * N - M2) / R := by
        have h1 :
            ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / R) * stratumVol Ny k R z) =
              (1 / R) * ∑ k ∈ Finset.Icc 1 Ny,
                ((Ny : ℝ) * ((k : ℝ) * stratumVol Ny k R z) -
                  (k : ℝ) ^ 2 * stratumVol Ny k R z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (1 / R) * ((Ny : ℝ) * N - M2) = ((Ny : ℝ) * N - M2) / R
        ring
      rwa [hEq] at hsum
    have hdiv := hN_deriv.fun_div hD_deriv (ne_of_gt hD_pos)
    have hvar_eq : varianceEngagedCount Ny R z = (M2 * D - N ^ 2) / D ^ 2 :=
      variance_eq_moment_diff (Ny := Ny) (R := R) (z := z) (by omega) hR hz
    have hfinal :
        (((Ny : ℝ) * N - M2) / R * D - N * (((Ny : ℝ) * D - N) / R)) / D ^ 2 =
          -varianceEngagedCount Ny R z / R := by
      rw [hvar_eq]
      field_simp [ne_of_gt hR, ne_of_gt hD_pos]
      ring
    exact hfinal ▸ hdiv
  · intro Ny R1 R2 z hNy hR1 h12 hz
    have hderiv_all : ∀ r ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x => expectedEngagedCount Ny x z) (-varianceEngagedCount Ny r z / r) r ∧
        0 < varianceEngagedCount Ny r z := by
      intro r hr
      have hr0 : 0 < r := hr
      have hD_pos : 0 < totalManifoldVol Ny r z := totalManifoldVol_pos (by omega) hr0 hz
      have hvar_pos : 0 < varianceEngagedCount Ny r z := by
        unfold varianceEngagedCount
        refine div_pos ?_ hD_pos
        set E := expectedEngagedCount Ny r z
        have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 Ny := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
        have h2_mem : (2 : ℕ) ∈ Finset.Icc 1 Ny := Finset.mem_Icc.mpr ⟨by omega, hNy⟩
        have hV1 : 0 < stratumVol Ny 1 r z := stratumVol_pos (le_refl 1) (by omega) hr0 hz
        have hV2 : 0 < stratumVol Ny 2 r z := stratumVol_pos (by omega) hNy hr0 hz
        have hnn : ∀ k ∈ Finset.Icc 1 Ny, 0 ≤ ((k : ℝ) - E) ^ 2 * stratumVol Ny k r z := by
          intro k hk
          have hm := Finset.mem_Icc.mp hk
          exact mul_nonneg (sq_nonneg _) (le_of_lt (stratumVol_pos hm.1 hm.2 hr0 hz))
        by_cases hE1 : E = 1
        · refine Finset.sum_pos' hnn ⟨2, h2_mem, ?_⟩
          rw [hE1]
          have hsq : ((2 : ℝ) - 1) ^ 2 = 1 := by norm_num
          push_cast; rw [hsq, one_mul]; exact hV2
        · refine Finset.sum_pos' hnn ⟨1, h1_mem, ?_⟩
          have hsq : 0 < ((1 : ℝ) - E) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hE1))
          push_cast; exact mul_pos hsq hV1
      refine ⟨?_, hvar_pos⟩
      set D := totalManifoldVol Ny r z
      set N := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k r z
      set M2 := ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) ^ 2 * stratumVol Ny k r z
      have hD_deriv :
          HasDerivAt (fun x => totalManifoldVol Ny x z) (((Ny : ℝ) * D - N) / r) r := by
        unfold totalManifoldVol
        have hsum :
            HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 Ny, stratumVol Ny k x z)
              (∑ k ∈ Finset.Icc 1 Ny, (((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z) r := by
          have h := HasDerivAt.fun_sum (u := Finset.Icc 1 Ny)
            (A := fun k x => stratumVol Ny k x z)
            (A' := fun k => (((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z)
            (fun k hk => hasDerivAt_stratumVol (Finset.mem_Icc.mp hk).2 hr0)
          simpa using h
        have hEq :
            ∑ k ∈ Finset.Icc 1 Ny, (((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z =
              ((Ny : ℝ) * D - N) / r := by
          have h1 :
              ∑ k ∈ Finset.Icc 1 Ny, (((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z =
                (1 / r) * ∑ k ∈ Finset.Icc 1 Ny,
                  ((Ny : ℝ) * stratumVol Ny k r z - (k : ℝ) * stratumVol Ny k r z) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _; ring
          rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change (1 / r) * ((Ny : ℝ) * D - N) = ((Ny : ℝ) * D - N) / r; ring
        rwa [hEq] at hsum
      have hN_deriv :
          HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k x z)
            (((Ny : ℝ) * N - M2) / r) r := by
        have hsum :
            HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k x z)
              (∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z)) r := by
          have h := HasDerivAt.fun_sum (u := Finset.Icc 1 Ny)
            (A := fun k x => (k : ℝ) * stratumVol Ny k x z)
            (A' := fun k => (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z))
            (fun k hk => (hasDerivAt_stratumVol (Finset.mem_Icc.mp hk).2 hr0).const_mul (k : ℝ))
          simpa using h
        have hEq :
            ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z) =
              ((Ny : ℝ) * N - M2) / r := by
          have h1 :
              ∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * ((((Ny : ℝ) - (k : ℝ)) / r) * stratumVol Ny k r z) =
                (1 / r) * ∑ k ∈ Finset.Icc 1 Ny,
                  ((Ny : ℝ) * ((k : ℝ) * stratumVol Ny k r z) -
                    (k : ℝ) ^ 2 * stratumVol Ny k r z) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _; ring
          rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change (1 / r) * ((Ny : ℝ) * N - M2) = ((Ny : ℝ) * N - M2) / r; ring
        rwa [hEq] at hsum
      have hdiv := hN_deriv.fun_div hD_deriv (ne_of_gt hD_pos)
      have hvar_eq : varianceEngagedCount Ny r z = (M2 * D - N ^ 2) / D ^ 2 :=
        variance_eq_moment_diff (Ny := Ny) (R := r) (z := z) (by omega) hr0 hz
      have hfinal :
          (((Ny : ℝ) * N - M2) / r * D - N * (((Ny : ℝ) * D - N) / r)) / D ^ 2 =
            -varianceEngagedCount Ny r z / r := by
        rw [hvar_eq]; field_simp [ne_of_gt hr0, ne_of_gt hD_pos]; ring
      exact hfinal ▸ hdiv
    have hanti : StrictAntiOn (fun x => expectedEngagedCount Ny x z) (Set.Ioi (0 : ℝ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
      · intro r hr
        exact (hderiv_all r hr).1.continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ioi] at hr
        have hd := hderiv_all r hr
        rw [hd.1.deriv]
        have hr0 : 0 < r := hr
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hd.2) hr0
    exact hanti hR1 (lt_trans hR1 h12) h12

/-! ### Proof for Statement 5 (Robustness vs. Learnability Trade-Off & Dynamic Resolution) -/

theorem solution_robustness_learnability_tradeoff_and_resolution :
    StatementRobustnessLearnabilityTradeoffAndResolution := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ny α w v dv E hα hE hEc
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl E]
    have hcompl :
        ∑ j ∈ Eᶜ, (w j * clippedReLU α (v j + dv j) - w j * clippedReLU α (v j)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hnot : j ∉ E := Finset.mem_compl.mp hj
      rcases hEc j hnot with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [clippedReLU_of_le_zero h1, clippedReLU_of_le_zero h2]; ring
      · rw [clippedReLU_of_ge_alpha hα h1, clippedReLU_of_ge_alpha hα h2]; ring
    rw [hcompl, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hE j hj
    rw [clippedReLU_of_mem_Icc h1 h2, clippedReLU_of_mem_Icc h3 h4]
    ring
  · intro α δ v dv hα hδ hmargin
    rcases hmargin with hlo | hhi
    · have hv0 : clippedReLU α v = 0 := clippedReLU_of_le_zero (by linarith)
      rw [hv0, sub_zero]
      constructor
      · unfold clippedReLU
        split_ifs with h1 h2
        · rw [abs_zero]; exact le_max_right _ _
        · rw [abs_of_pos (by linarith)]
          exact le_trans (by linarith [le_abs_self dv]) (le_max_left _ _)
        · rw [abs_of_pos hα]
          exact le_trans (by linarith [le_abs_self dv]) (le_max_left _ _)
      · intro hdv
        have hle := (abs_le.mp hdv).2
        exact clippedReLU_of_le_zero (by linarith)
    · have hvα : clippedReLU α v = α := clippedReLU_of_ge_alpha hα (by linarith)
      rw [hvα]
      constructor
      · unfold clippedReLU
        split_ifs with h1 h2
        · rw [zero_sub, abs_neg, abs_of_pos hα]
          exact le_trans (by linarith [neg_le_abs dv]) (le_max_left _ _)
        · rw [abs_of_neg (by linarith)]
          exact le_trans (by linarith [neg_le_abs dv]) (le_max_left _ _)
        · rw [sub_self, abs_zero]; exact le_max_right _ _
      · intro hdv
        have hge := (abs_le.mp hdv).1
        exact clippedReLU_of_ge_alpha hα (by linarith)
  · intro fPre fPost C hPost0 hlt _ hC0
    have hPre0 : 0 < fPre := lt_trans hPost0 hlt
    have hsqPre : 0 < Real.sqrt fPre := Real.sqrt_pos.mpr hPre0
    have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC0
    have hrat_pos : 0 < fPost / fPre := div_pos hPost0 hPre0
    have hrat_lt : fPost / fPre < 1 := (div_lt_one hPre0).mpr hlt
    have hsq_rat_pos : 0 < Real.sqrt (fPost / fPre) := Real.sqrt_pos.mpr hrat_pos
    have hsq_rat_lt : Real.sqrt (fPost / fPre) < 1 := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
      rw [h1]
      exact Real.sqrt_lt_sqrt (le_of_lt hrat_pos) hrat_lt
    refine ⟨?_, ?_, ?_⟩
    · unfold normalizedDriftRobustness
      rw [Real.sqrt_mul (le_of_lt hPre0) C, Real.sqrt_mul (le_of_lt hPost0) C,
          Real.sqrt_div (le_of_lt hPost0) fPre]
      field_simp [ne_of_gt hsqPre, ne_of_gt hsqC]
    · unfold normalizedDriftRobustness; linarith
    · unfold normalizedDriftRobustness; linarith
  · intro fPre fPost1 fPost2 h1 h12 h2Pre
    have hPre0 : 0 < fPre := lt_trans (lt_trans h1 h12) h2Pre
    unfold normalizedDriftRobustness
    have hdiv : fPost1 / fPre < fPost2 / fPre := div_lt_div_of_pos_right h12 hPre0
    have hsq : Real.sqrt (fPost1 / fPre) < Real.sqrt (fPost2 / fPre) :=
      Real.sqrt_lt_sqrt (by positivity) hdiv
    linarith
  · intro Nx Ny σU J w x E
    refine ⟨?_, ?_⟩
    · unfold learnabilityGradSq engagedReadoutPower
      calc ∑ j : Fin Ny, ∑ k : Fin Nx,
              (2 * J * w j * (if j ∈ E then (1 : ℝ) else 0) * x k) ^ 2
          = ∑ j : Fin Ny,
              (4 * J ^ 2 * (w j) ^ 2 * (if j ∈ E then (1 : ℝ) else 0)) *
                (∑ k : Fin Nx, (x k) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k _
            split_ifs <;> ring
        _ = (∑ j : Fin Ny, 4 * J ^ 2 * (w j) ^ 2 * (if j ∈ E then (1 : ℝ) else 0)) *
              (∑ k : Fin Nx, (x k) ^ 2) := by
            rw [← Finset.sum_mul]
        _ = (4 * J ^ 2 * ∑ j : Fin Ny, (if j ∈ E then (w j) ^ 2 else 0)) *
              (∑ k : Fin Nx, (x k) ^ 2) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _
            split_ifs <;> ring
        _ = 4 * J ^ 2 * (∑ k : Fin Nx, (x k) ^ 2) * ∑ j ∈ E, (w j) ^ 2 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            ring
    · unfold learnabilityGradSq pertReadoutMSE
      ring
  · intro Nx Ny σU J w x E1 E2 hσ hJ hx
    have hσ2 : 0 < σU ^ 2 := sq_pos_of_pos hσ
    have hJ2 : 0 < 4 * J ^ 2 := by positivity
    have hcV : 0 < σU ^ 2 * (∑ k : Fin Nx, (x k) ^ 2) := mul_pos hσ2 hx
    have hcL : 0 < 4 * J ^ 2 * (∑ k : Fin Nx, (x k) ^ 2) := mul_pos hJ2 hx
    refine ⟨?_, ?_⟩
    · unfold pertReadoutMSE learnabilityGradSq
      constructor
      · intro h
        have hG : engagedReadoutPower w E1 = 0 := by
          rcases mul_eq_zero.mp h with h1 | h2
          · exact absurd h1 (ne_of_gt hcV)
          · exact h2
        rw [hG, mul_zero]
      · intro h
        have hG : engagedReadoutPower w E1 = 0 := by
          rcases mul_eq_zero.mp h with h1 | h2
          · exact absurd h1 (ne_of_gt hcL)
          · exact h2
        rw [hG, mul_zero]
    · unfold pertReadoutMSE learnabilityGradSq
      constructor
      · intro hlt
        have hG : engagedReadoutPower w E1 < engagedReadoutPower w E2 :=
          lt_of_mul_lt_mul_left hlt (le_of_lt hcL)
        exact mul_lt_mul_of_pos_left hG hcV
      · intro hlt
        have hG : engagedReadoutPower w E1 < engagedReadoutPower w E2 :=
          lt_of_mul_lt_mul_left hlt (le_of_lt hcV)
        exact mul_lt_mul_of_pos_left hG hcL
  · intro Nx Ny Nz P hP α σU Jν W w b U X Xext XextInv μ ν Edrift
      hB hμν _ hσ hJν hxμ hxν ⟨j0, hj0not, hwj0⟩
    dsimp only
    have hG_lt : engagedReadoutPower w Edrift < engagedReadoutPower w Finset.univ := by
      unfold engagedReadoutPower
      rw [← Finset.sum_add_sum_compl Edrift]
      have hpos : 0 < ∑ j ∈ Edriftᶜ, (w j) ^ 2 := by
        refine Finset.sum_pos' (fun j _ => sq_nonneg _)
          ⟨j0, Finset.mem_compl.mpr hj0not, sq_pos_of_ne_zero hwj0⟩
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      unfold batchReadout
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [columnReplace_mul_X_of_ne hB ν μ hμν _ j]
    · intro j
      rw [columnReplace_mul_X_self hB ν _ j]
      ring
    · unfold pertReadoutMSE
      have hc : 0 < σU ^ 2 * (∑ k : Fin Nx, (X k μ) ^ 2) := mul_pos (sq_pos_of_pos hσ) hxμ
      exact mul_lt_mul_of_pos_left hG_lt hc
    · unfold learnabilityGradSq
      have hc : 0 < 4 * Jν ^ 2 * (∑ k : Fin Nx, (X k ν) ^ 2) :=
        mul_pos (by positivity) hxν
      exact mul_lt_mul_of_pos_left hG_lt hc

end BioProblems.RepresentationalDriftRobustMemory
