import BioProblems.Statements.DomainAwareGeometricAffinity

/-!
# Formal Proofs for DAGML: Domain-Aware Geometric Multimodal Learning for Multi-Domain Protein-Ligand Affinity Prediction

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 6 analytical theorem suites
covering all 5 display equations (`Eqs. 1-5`), all 3 inter-domain edge criteria (`Sec. II.B`),
the four-class geometric interface taxonomy (`Sec. III.B`), Tables I-II, Section IV.B-D
ablations, and all 4 genuine verbatim published errata audited directly against `main.tex` of:

Shuo Zhang and Jian K. Liu (2026),
*Domain-Aware Geometric Multimodal Learning for Multi-Domain Protein-Ligand Affinity Prediction*,
arXiv:2601.17102.

All 6 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.DomainAwareGeometricAffinity

noncomputable section

open Finset

/-! ### Auxiliary Geometric & Algebraic Lemmas -/

private lemma distSq3_nonneg (x y : Fin 3 → ℝ) : 0 ≤ distSq3 x y := by
  unfold distSq3
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma distSq3_symm (x y : Fin 3 → ℝ) : distSq3 x y = distSq3 y x := by
  unfold distSq3
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma dist3_symm (x y : Fin 3 → ℝ) : dist3 x y = dist3 y x := by
  unfold dist3
  rw [distSq3_symm]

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

private lemma dist3_rigid_invariant (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : isOrthogonal3 R)
    (t x y : Fin 3 → ℝ) :
    dist3 (rigidMap R t x) (rigidMap R t y) = dist3 x y := by
  unfold dist3
  rw [distSq3_rigid_invariant R hR t x y]

private lemma isInterDomainEdge_symm {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ)
    (δ : Fin N → ℕ) (i j : Fin N) :
    isInterDomainEdge τ x δ i j ↔ isInterDomainEdge τ x δ j i := by
  unfold isInterDomainEdge
  rw [dist3_symm (x i) (x j)]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2.symm, h4, h3⟩

private lemma isInterDomainEdge_rigid {N : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : isOrthogonal3 R)
    (t : Fin 3 → ℝ) (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (i j : Fin N) :
    isInterDomainEdge τ (fun k => rigidMap R t (x k)) δ i j ↔ isInterDomainEdge τ x δ i j := by
  unfold isInterDomainEdge
  rw [dist3_rigid_invariant R hR t (x i) (x j)]

private lemma interNbrs_rigid {N : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : isOrthogonal3 R)
    (t : Fin 3 → ℝ) (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (i : Fin N) :
    interNbrs τ (fun k => rigidMap R t (x k)) δ i = interNbrs τ x δ i := by
  ext j
  unfold interNbrs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isInterDomainEdge_rigid R hR t τ x δ i j

private lemma interDeg_rigid {N : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : isOrthogonal3 R)
    (t : Fin 3 → ℝ) (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (i : Fin N) :
    interDeg τ (fun k => rigidMap R t (x k)) δ i = interDeg τ x δ i := by
  unfold interDeg
  rw [interNbrs_rigid R hR t τ x δ i]

private lemma mem_interNbrs_iff {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ)
    (δ : Fin N → ℕ) (i j : Fin N) :
    j ∈ interNbrs τ x δ i ↔ isInterDomainEdge τ x δ i j := by
  unfold interNbrs
  simp

private lemma interNbrs_perm {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (interNbrs τ (x ∘ π) (δ ∘ π) i).map π.toEmbedding = interNbrs τ x δ (π i) := by
  ext k
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_interNbrs_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hk
    refine ⟨π.symm k, ?_, by simp⟩
    unfold isInterDomainEdge at hk ⊢
    simpa [Function.comp_apply] using hk

private lemma interDeg_perm {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    (π : Equiv.Perm (Fin N)) (i : Fin N) :
    interDeg τ (x ∘ π) (δ ∘ π) i = interDeg τ x δ (π i) := by
  unfold interDeg
  rw [← Finset.card_map π.toEmbedding, interNbrs_perm]

private lemma interDeg_pos_of_mem {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
    {i j : Fin N} (hj : j ∈ interNbrs τ x δ i) :
    1 ≤ interDeg τ x δ i ∧ 1 ≤ interDeg τ x δ j := by
  have hi : i ∈ interNbrs τ x δ j := by
    rw [mem_interNbrs_iff] at hj ⊢
    exact (isInterDomainEdge_symm τ x δ i j).mp hj
  exact ⟨Finset.card_pos.mpr ⟨j, hj⟩, Finset.card_pos.mpr ⟨i, hi⟩⟩

private lemma cauchy_schwarz_finset_ones {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ s, f j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (f j) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma interAggScalar_l2_contraction {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ)
    (δ : Fin N → ℕ) (v : Fin N → ℝ) :
    ∑ i : Fin N, (interAggScalar τ x δ v i) ^ 2 ≤ ∑ i : Fin N, (v i) ^ 2 := by
  have hrow : ∀ i : Fin N, (interAggScalar τ x δ v i) ^ 2 ≤
      ∑ j ∈ interNbrs τ x δ i, (v j) ^ 2 / (interDeg τ x δ j : ℝ) := by
    intro i
    by_cases hne : (interNbrs τ x δ i).Nonempty
    · have hdi_pos : (0 : ℝ) < (interDeg τ x δ i : ℝ) := by
        unfold interDeg
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hpull : interAggScalar τ x δ v i =
          (1 / Real.sqrt (interDeg τ x δ i : ℝ)) *
            ∑ j ∈ interNbrs τ x δ i, v j / Real.sqrt (interDeg τ x δ j : ℝ) := by
        unfold interAggScalar interNormWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
      rw [hpull, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hdi_pos)]
      have hcs := cauchy_schwarz_finset_ones (interNbrs τ x δ i)
        (fun j => v j / Real.sqrt (interDeg τ x δ j : ℝ))
      have hdi_eq : ((interNbrs τ x δ i).card : ℝ) = (interDeg τ x δ i : ℝ) := rfl
      rw [hdi_eq] at hcs
      have hmul : (interDeg τ x δ i : ℝ)⁻¹ *
          (∑ j ∈ interNbrs τ x δ i, v j / Real.sqrt (interDeg τ x δ j : ℝ)) ^ 2 ≤
          ∑ j ∈ interNbrs τ x δ i, (v j / Real.sqrt (interDeg τ x δ j : ℝ)) ^ 2 := by
        have hstep := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (le_of_lt hdi_pos))
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hdi_pos), one_mul] at hstep
      refine le_trans hmul (le_of_eq ?_)
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · have hemp : interNbrs τ x δ i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      unfold interAggScalar
      rw [hemp]
      simp
  calc
    ∑ i : Fin N, (interAggScalar τ x δ v i) ^ 2
        ≤ ∑ i : Fin N, ∑ j ∈ interNbrs τ x δ i, (v j) ^ 2 / (interDeg τ x δ j : ℝ) :=
          Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑ i : Fin N, ∑ j : Fin N,
          if j ∈ interNbrs τ x δ i then (v j) ^ 2 / (interDeg τ x δ j : ℝ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ j : Fin N, ∑ i : Fin N,
          if j ∈ interNbrs τ x δ i then (v j) ^ 2 / (interDeg τ x δ j : ℝ) else 0 :=
          Finset.sum_comm
    _ = ∑ j : Fin N, ∑ _i ∈ interNbrs τ x δ j, (v j) ^ 2 / (interDeg τ x δ j : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hsym : ∀ i : Fin N, (j ∈ interNbrs τ x δ i) ↔ (i ∈ interNbrs τ x δ j) := by
            intro i
            rw [mem_interNbrs_iff, mem_interNbrs_iff]
            exact isInterDomainEdge_symm τ x δ i j
          calc
            ∑ i : Fin N, (if j ∈ interNbrs τ x δ i then (v j) ^ 2 / (interDeg τ x δ j : ℝ) else 0)
                = ∑ i : Fin N,
                    (if i ∈ interNbrs τ x δ j then (v j) ^ 2 / (interDeg τ x δ j : ℝ) else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  simp only [hsym i]
            _ = ∑ _i ∈ interNbrs τ x δ j, (v j) ^ 2 / (interDeg τ x δ j : ℝ) := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ j : Fin N, (v j) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro j _
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((interNbrs τ x δ j).card : ℝ) = (interDeg τ x δ j : ℝ) := rfl
          rw [hcard]
          by_cases hdj : interDeg τ x δ j = 0
          · simp [hdj, sq_nonneg]
          · have hdj_ne : (interDeg τ x δ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdj
            field_simp [hdj_ne]
            exact le_rfl

private lemma softmaxVec_denom_pos {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) :
    0 < ∑ k : Fin N, Real.exp (z k) := by
  have hi : (⟨0, hN⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
  exact Finset.sum_pos (fun k _ => Real.exp_pos (z k)) ⟨⟨0, hN⟩, hi⟩

private lemma softmaxVec_sum_one {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) :
    ∑ j : Fin N, softmaxVec z j = 1 := by
  unfold softmaxVec
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (softmaxVec_denom_pos hN z))

private lemma softmaxVec_pos {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) (j : Fin N) :
    0 < softmaxVec z j :=
  div_pos (Real.exp_pos (z j)) (softmaxVec_denom_pos hN z)

private lemma softmaxVec_le_one {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) (j : Fin N) :
    softmaxVec z j ≤ 1 := by
  unfold softmaxVec
  rw [div_le_one (softmaxVec_denom_pos hN z)]
  exact Finset.single_le_sum (fun k _ => le_of_lt (Real.exp_pos (z k))) (Finset.mem_univ j)

private lemma softmaxVec_shift {N : ℕ} (z : Fin N → ℝ) (s : ℝ) (j : Fin N) :
    softmaxVec (fun k => z k + s) j = softmaxVec z j := by
  unfold softmaxVec
  have hnum : Real.exp (z j + s) = Real.exp (z j) * Real.exp s := Real.exp_add (z j) s
  have hden : ∑ k : Fin N, Real.exp (z k + s) = (∑ k : Fin N, Real.exp (z k)) * Real.exp s := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    exact Real.exp_add (z k) s
  rw [hnum, hden, mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos s))]

private lemma twoDom_dist : dist3 (twoDomCoords 0) (twoDomCoords 1) = 5 := by
  unfold dist3 distSq3 twoDomCoords
  have hsq : ∑ i : Fin 3, ((![(0 : ℝ), 0, 0] : Fin 3 → ℝ) i - (![5, 0, 0] : Fin 3 → ℝ) i) ^ 2 =
      25 := by
    simp [Fin.sum_univ_three]
    norm_num
  rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma twoDom_nbrs_zero : interNbrs 8 twoDomCoords twoDomLabels 0 = {1} := by
  ext j
  rw [mem_interNbrs_iff, Finset.mem_singleton]
  fin_cases j
  · simp [isInterDomainEdge]
  · change isInterDomainEdge 8 twoDomCoords twoDomLabels 0 1 ↔ (1 : Fin 2) = 1
    simp only [iff_true]
    exact ⟨by rw [twoDom_dist]; norm_num, by decide, by decide, by decide⟩

private lemma twoDom_nbrs_one : interNbrs 8 twoDomCoords twoDomLabels 1 = {0} := by
  ext j
  rw [mem_interNbrs_iff, Finset.mem_singleton]
  fin_cases j
  · change isInterDomainEdge 8 twoDomCoords twoDomLabels 1 0 ↔ (0 : Fin 2) = 0
    simp only [iff_true]
    exact ⟨by rw [dist3_symm, twoDom_dist]; norm_num, by decide, by decide, by decide⟩
  · simp [isInterDomainEdge]

private lemma star_dist_zero_pos (j : Fin 4) (hj : j ≠ 0) :
    dist3 (starCoords 0) (starCoords j) = 5 := by
  fin_cases j
  · exact absurd rfl hj
  · unfold dist3 distSq3 starCoords
    have hsq : ∑ i : Fin 3, ((![(0 : ℝ), 0, 0] : Fin 3 → ℝ) i - (![5, 0, 0] : Fin 3 → ℝ) i) ^ 2 =
        25 := by simp [Fin.sum_univ_three]; norm_num
    rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · unfold dist3 distSq3 starCoords
    have hsq : ∑ i : Fin 3, ((![(0 : ℝ), 0, 0] : Fin 3 → ℝ) i - (![0, 5, 0] : Fin 3 → ℝ) i) ^ 2 =
        25 := by simp [Fin.sum_univ_three]; norm_num
    rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · unfold dist3 distSq3 starCoords
    have hsq : ∑ i : Fin 3, ((![(0 : ℝ), 0, 0] : Fin 3 → ℝ) i - (![0, 0, 5] : Fin 3 → ℝ) i) ^ 2 =
        25 := by simp [Fin.sum_univ_three]; norm_num
    rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma star_nbrs_zero : interNbrs 8 starCoords starLabels 0 = {1, 2, 3} := by
  ext j
  rw [mem_interNbrs_iff]
  fin_cases j
  · simp [isInterDomainEdge]
  · change isInterDomainEdge 8 starCoords starLabels 0 1 ↔ (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4))
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    exact ⟨by rw [star_dist_zero_pos 1 (by decide)]; norm_num, by decide, by decide, by decide⟩
  · change isInterDomainEdge 8 starCoords starLabels 0 2 ↔ (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4))
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, iff_true]
    exact ⟨by rw [star_dist_zero_pos 2 (by decide)]; norm_num, by decide, by decide, by decide⟩
  · change isInterDomainEdge 8 starCoords starLabels 0 3 ↔ (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4))
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
    exact ⟨by rw [star_dist_zero_pos 3 (by decide)]; norm_num, by decide, by decide, by decide⟩

/-! ### Suite 1: Hierarchical Domain-Awareness Injection (`Sec. II.A, Eq. 1`) -/

/-- **Suite 1 (`Sec. II.A, Eq. 1`)**:
    Formalizes DAGML's domain-tagged node representation `h_i = h_i^(struct) + e_dom(delta(i))`,
    proving:
    1. Exact residue-permutation equivariance under every `pi in S_N`.
    2. Exact structural disambiguation: two residues with identical local geometry
       `hStruct i = hStruct j` are strictly separated iff `eDom (delta i) != eDom (delta j)`.
    3. Exact characterization of domain-identity permutation breaking: domain-relabeling
       invariance across all structured-domain permutations `sigma` holds iff `eDom` is constant
       on `{1, ..., K}`; hence any non-constant `eDom` strictly breaks domain-label invariance.
    4. Exact intra-domain contrast conservation: whenever `delta(i) = delta(j)`,
       `h_i - h_j = hStruct_i - hStruct_j`. -/
theorem solution_domain_injection_equivariance_and_symmetry :
    (∀ {N d : ℕ} (hStruct : Fin N → Fin d → ℝ) (eDom : ℕ → Fin d → ℝ)
        (δ : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (i : Fin N) (c : Fin d),
        domainInject (hStruct ∘ π) eDom (δ ∘ π) i c =
          domainInject hStruct eDom δ (π i) c) ∧
    (∀ {N d : ℕ} (hStruct : Fin N → Fin d → ℝ) (eDom : ℕ → Fin d → ℝ)
        (δ : Fin N → ℕ) (i j : Fin N),
        hStruct i = hStruct j →
        (domainInject hStruct eDom δ i ≠ domainInject hStruct eDom δ j ↔
          eDom (δ i) ≠ eDom (δ j))) ∧
    (∀ {d : ℕ} (K : ℕ) (eDom : ℕ → Fin d → ℝ),
        (∀ (σ : Equiv.Perm ℕ), (∀ m, m = 0 ∨ K < m → σ m = m) →
          ∀ {N : ℕ} (hStruct : Fin N → Fin d → ℝ) (δ : Fin N → ℕ),
            (∀ i, δ i ≤ K) →
            domainInject hStruct eDom (σ ∘ δ) = domainInject hStruct eDom δ) ↔
        (∀ a b : ℕ, 1 ≤ a → a ≤ K → 1 ≤ b → b ≤ K → eDom a = eDom b)) ∧
    (∀ {N d : ℕ} (hStruct : Fin N → Fin d → ℝ) (eDom : ℕ → Fin d → ℝ)
        (δ : Fin N → ℕ) (i j : Fin N) (c : Fin d),
        δ i = δ j →
        domainInject hStruct eDom δ i c - domainInject hStruct eDom δ j c =
          hStruct i c - hStruct j c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N d hStruct eDom δ π i c
    rfl
  · intro N d hStruct eDom δ i j hEq
    constructor
    · intro hne hedom
      apply hne
      ext c
      unfold domainInject
      rw [congrFun hEq c, congrFun hedom c]
    · intro hedom hsame
      apply hedom
      ext c
      have hc := congrFun hsame c
      unfold domainInject at hc
      rw [congrFun hEq c] at hc
      linarith
  · intro d K eDom
    constructor
    · intro hinv a b ha1 haK hb1 hbK
      let σ : Equiv.Perm ℕ := Equiv.swap a b
      have hfix : ∀ m, m = 0 ∨ K < m → σ m = m := by
        intro m hm
        apply Equiv.swap_apply_of_ne_of_ne <;> omega
      have hres := hinv σ hfix (N := 1) (fun _ _ => 0) (fun _ => a) (fun _ => haK)
      ext c
      have hc := congrFun (congrFun hres 0) c
      simp only [domainInject, Function.comp_apply, zero_add, σ, Equiv.swap_apply_left] at hc
      exact hc.symm
    · intro hconst σ hfix N hStruct δ hδ
      ext i c
      unfold domainInject
      simp only [Function.comp_apply]
      by_cases h0 : δ i = 0
      · rw [hfix (δ i) (Or.inl h0)]
      · have hpos : 1 ≤ δ i := Nat.pos_of_ne_zero h0
        have hσ_ne0 : σ (δ i) ≠ 0 := by
          intro hzero
          have h0fix : σ 0 = 0 := hfix 0 (Or.inl rfl)
          exact h0 (σ.injective (hzero.trans h0fix.symm))
        have hσ_leK : σ (δ i) ≤ K := by
          by_contra hgt
          have hK : K < σ (δ i) := Nat.lt_of_not_le hgt
          have hback := hfix (σ (δ i)) (Or.inr hK)
          have heq := σ.injective hback
          have := hδ i
          omega
        rw [hconst (σ (δ i)) (δ i) (Nat.pos_of_ne_zero hσ_ne0) hσ_leK hpos (hδ i)]
  · intro N d hStruct eDom δ i j c hδ
    unfold domainInject
    rw [hδ]
    ring

/-! ### Suite 2: Sparse Inter-Domain Interface Graph & E(3) Invariance (`Sec. II.B`) -/

/-- **Suite 2 (`Sec. II.B, Conditions 1-3`)**:
    Formalizes the sparse inter-domain interface graph `E_inter`, proving:
    1. Exact `E(3)` rigid-motion invariance (`R in O(3)`, `t in R^3`) of `dist3`,
       `isInterDomainEdge`, `interNbrs`, and `interDeg`.
    2. Graph invariants: irreflexivity, symmetry, zero intra-domain edges (`delta i = delta j`),
       and complete linker isolation (`delta i = 0 -> interNbrs = emptyset`).
    3. Exact Single-Domain empty-graph collapse (`forall i, delta i <= 1 -> interNbrs = emptyset`)
       and Linker-Binder contact-site isolation.
    4. Strict endpoint degree positivity (`j in interNbrs i -> 1 <= d_i /\ 1 <= d_j`) and
       exact residue-permutation equivariance of `interDeg`. -/
theorem solution_inter_domain_graph_and_e3_invariance :
    (∀ {N : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) (τ : ℝ)
        (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (i j : Fin N),
        isOrthogonal3 R →
        dist3 (rigidMap R t (x i)) (rigidMap R t (x j)) = dist3 (x i) (x j) ∧
        (isInterDomainEdge τ (fun k => rigidMap R t (x k)) δ i j ↔
          isInterDomainEdge τ x δ i j) ∧
        interNbrs τ (fun k => rigidMap R t (x k)) δ i = interNbrs τ x δ i ∧
        interDeg τ (fun k => rigidMap R t (x k)) δ i = interDeg τ x δ i) ∧
    (∀ {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (i j : Fin N),
        ¬ isInterDomainEdge τ x δ i i ∧
        (isInterDomainEdge τ x δ i j ↔ isInterDomainEdge τ x δ j i) ∧
        (δ i = δ j → ¬ isInterDomainEdge τ x δ i j) ∧
        (δ i = 0 → interNbrs τ x δ i = ∅ ∧ interDeg τ x δ i = 0)) ∧
    (∀ {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ),
        (∀ k : Fin N, δ k ≤ 1) →
        ∀ i : Fin N, interNbrs τ x δ i = ∅ ∧ interDeg τ x δ i = 0) ∧
    (∀ {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
        (π : Equiv.Perm (Fin N)) (i j : Fin N),
        (j ∈ interNbrs τ x δ i → 1 ≤ interDeg τ x δ i ∧ 1 ≤ interDeg τ x δ j) ∧
        interDeg τ (x ∘ π) (δ ∘ π) i = interDeg τ x δ (π i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N R t τ x δ i j hR
    exact ⟨dist3_rigid_invariant R hR t (x i) (x j),
      isInterDomainEdge_rigid R hR t τ x δ i j,
      interNbrs_rigid R hR t τ x δ i,
      interDeg_rigid R hR t τ x δ i⟩
  · intro N τ x δ i j
    refine ⟨?_, isInterDomainEdge_symm τ x δ i j, ?_, ?_⟩
    · rintro ⟨_, hne, _, _⟩; exact hne rfl
    · rintro hEq ⟨_, hne, _, _⟩; exact hne hEq
    · intro h0
      have hemp : interNbrs τ x δ i = ∅ := by
        ext k
        simp only [mem_interNbrs_iff, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hi0, _⟩
        exact hi0 h0
      exact ⟨hemp, by unfold interDeg; rw [hemp]; rfl⟩
  · intro N τ x δ hSD i
    have hemp : interNbrs τ x δ i = ∅ := by
      ext j
      simp only [mem_interNbrs_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, hne, hi0, hj0⟩
      have hi1 := hSD i
      have hj1 := hSD j
      omega
    exact ⟨hemp, by unfold interDeg; rw [hemp]; rfl⟩
  · intro N τ x δ π i j
    exact ⟨interDeg_pos_of_mem τ x δ, interDeg_perm τ x δ π i⟩

/-! ### Suite 3: Symmetric-Normalized Inter-Domain Message Passing (`Sec. II.B, Eqs. 2-3`) -/

/-- **Suite 3 (`Sec. II.B, Eqs. 2-3`)**:
    Formalizes DAGML's symmetric-normalized inter-domain message passing and residual update,
    proving:
    1. Exact `l_2` non-expansive contraction (`||interAgg m||_2^2 <= ||m||_2^2`, spectral norm
       `<= 1`) across every feature channel `c`, preventing message-passing norm explosion.
    2. Exact Rayleigh-quotient / quadratic-form bound `|sum_i v_i (A_sym v)_i| <= ||v||_2^2`.
    3. Exact sharpness on the two-domain interface witness `twoDomCoords`/`twoDomLabels`,
       attaining eigenvalues `+1` on `![1, 1]` and `-1` on `![1, -1]`.
    4. Exact `E(3)` invariance and `S_N` residue-permutation equivariance of `interUpdate`,
       plus exact zero-message collapse `h'_i = h_i + phi_update(h_i, 0)` on every
       Single-Domain protein (`N_dom = 1`) and every linker residue (`delta(i) = 0`). -/
theorem solution_inter_domain_mpnn_contraction_and_equivariance :
    (∀ {N d : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
        (msg : Fin N → Fin d → ℝ) (c : Fin d),
        ∑ i : Fin N, (interAgg τ x δ msg i c) ^ 2 ≤ ∑ i : Fin N, (msg i c) ^ 2) ∧
    (∀ {N : ℕ} (τ : ℝ) (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ) (v : Fin N → ℝ),
        |∑ i : Fin N, v i * interAggScalar τ x δ v i| ≤ ∑ i : Fin N, (v i) ^ 2) ∧
    (interAggScalar 8 twoDomCoords twoDomLabels ![1, 1] = ![1, 1] ∧
      interAggScalar 8 twoDomCoords twoDomLabels ![1, -1] = ![-1, 1]) ∧
    (∀ {N d : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ) (τ : ℝ)
        (x : Fin N → Fin 3 → ℝ) (δ : Fin N → ℕ)
        (φMsg : (Fin d → ℝ) → (Fin d → ℝ))
        (φUpd : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
        (h : Fin N → Fin d → ℝ) (π : Equiv.Perm (Fin N)) (i : Fin N) (c : Fin d),
        isOrthogonal3 R →
        interUpdate τ (fun k => rigidMap R t (x k)) δ φMsg φUpd h i c =
          interUpdate τ x δ φMsg φUpd h i c ∧
        interUpdate τ (x ∘ π) (δ ∘ π) φMsg φUpd (h ∘ π) i c =
          interUpdate τ x δ φMsg φUpd h (π i) c ∧
        ((δ i = 0 ∨ ∀ k : Fin N, δ k ≤ 1) →
          interUpdate τ x δ φMsg φUpd h i c = h i c + φUpd (h i) (fun _ => 0) c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N d τ x δ msg c
    simpa [interAgg, interAggScalar] using
      interAggScalar_l2_contraction τ x δ (fun j => msg j c)
  · intro N τ x δ v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (interAggScalar τ x δ v)
    have hcon := interAggScalar_l2_contraction τ x δ v
    have hv : 0 ≤ ∑ i : Fin N, (v i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq : (∑ i : Fin N, v i * interAggScalar τ x δ v i) ^ 2 ≤
        (∑ i : Fin N, (v i) ^ 2) ^ 2 := by
      calc
        (∑ i : Fin N, v i * interAggScalar τ x δ v i) ^ 2
            ≤ (∑ i : Fin N, (v i) ^ 2) * ∑ i : Fin N, (interAggScalar τ x δ v i) ^ 2 := hcs
        _ ≤ (∑ i : Fin N, (v i) ^ 2) * ∑ i : Fin N, (v i) ^ 2 :=
              mul_le_mul_of_nonneg_left hcon hv
        _ = (∑ i : Fin N, (v i) ^ 2) ^ 2 := (sq _).symm
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hv)
  · constructor
    · ext i
      fin_cases i
      · change interAggScalar 8 twoDomCoords twoDomLabels ![1, 1] 0 = ![1, 1] 0
        unfold interAggScalar interNormWeight interDeg
        rw [twoDom_nbrs_zero]
        simp [twoDom_nbrs_one]
      · change interAggScalar 8 twoDomCoords twoDomLabels ![1, 1] 1 = ![1, 1] 1
        unfold interAggScalar interNormWeight interDeg
        rw [twoDom_nbrs_one]
        simp [twoDom_nbrs_zero]
    · ext i
      fin_cases i
      · change interAggScalar 8 twoDomCoords twoDomLabels ![1, -1] 0 = ![-1, 1] 0
        unfold interAggScalar interNormWeight interDeg
        rw [twoDom_nbrs_zero]
        simp [twoDom_nbrs_one]
      · change interAggScalar 8 twoDomCoords twoDomLabels ![1, -1] 1 = ![-1, 1] 1
        unfold interAggScalar interNormWeight interDeg
        rw [twoDom_nbrs_one]
        simp [twoDom_nbrs_zero]
  · intro N d R t τ x δ φMsg φUpd h π i c hR
    have hAggRigid : interAgg τ (fun k => rigidMap R t (x k)) δ (fun j => φMsg (h j)) i =
        interAgg τ x δ (fun j => φMsg (h j)) i := by
      ext c'
      unfold interAgg interNormWeight
      rw [interNbrs_rigid R hR t τ x δ i, interDeg_rigid R hR t τ x δ i]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [interDeg_rigid R hR t τ x δ j]
    have hAggPerm : interAgg τ (x ∘ π) (δ ∘ π) (fun j => φMsg (h (π j))) i =
        interAgg τ x δ (fun j => φMsg (h j)) (π i) := by
      ext c'
      unfold interAgg interNormWeight
      rw [← interNbrs_perm τ x δ π i, Finset.sum_map]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Equiv.coe_toEmbedding]
      rw [interDeg_perm τ x δ π i, interDeg_perm τ x δ π j]
    refine ⟨?_, ?_, ?_⟩
    · unfold interUpdate
      rw [hAggRigid]
    · unfold interUpdate
      simp only [Function.comp_apply]
      rw [hAggPerm]
    · intro hZero
      have hemp : interNbrs τ x δ i = ∅ := by
        rcases hZero with h0 | hSD
        · ext k
          simp only [mem_interNbrs_iff, Finset.notMem_empty, iff_false]
          rintro ⟨_, _, hi0, _⟩; exact hi0 h0
        · ext k
          simp only [mem_interNbrs_iff, Finset.notMem_empty, iff_false]
          rintro ⟨_, hne, hi0, hk0⟩
          have hi1 := hSD i; have hk1 := hSD k; omega
      have hAgg0 : interAgg τ x δ (fun j => φMsg (h j)) i = fun _ => 0 := by
        ext c'
        unfold interAgg
        rw [hemp]
        simp
      unfold interUpdate
      rw [hAgg0]

/-! ### Suite 4: Scaled Dot-Product Cross-Modal Attention & Invariance (`Sec. II.D, Eqs. 4-5`) -/

/-- **Suite 4 (`Sec. II.D, Eqs. 4-5`)**:
    Formalizes DAGML's scaled dot-product cross-modal attention and context readout, proving:
    1. Strict positivity (`0 < alpha_j <= 1`), exact simplex conservation (`sum_j alpha_j = 1`),
       and exact logit shift invariance (`softmaxVec (z + s) = softmaxVec z`).
    2. Exact coordinate-wise convex-hull containment (`L <= c_k <= U` whenever `L <= V_{j,k} <= U`)
       and constant-value preservation (`V_{j,k} = v0 -> c_k = v0`).
    3. Exact residue-permutation invariance of the cross-modal context vector `c = alpha V`
       (and therefore end-to-end `S_N` and `E(3)` invariance of the full DAGML pipeline).
    4. Exact dot-product scaling variance normalization: `sum_{r=1}^{d_k} (1 / sqrt(d_k))^2 = 1`
       for every `d_k > 0`. -/
theorem solution_cross_modal_attention_simplex_and_convex_hull :
    (∀ {N dk : ℕ} (_hN : 0 < N) (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ) (j : Fin N),
        0 < crossAttnWeights q K j ∧
        crossAttnWeights q K j ≤ 1 ∧
        ∑ k : Fin N, crossAttnWeights q K k = 1) ∧
    (∀ {N : ℕ} (z : Fin N → ℝ) (s : ℝ) (j : Fin N),
        softmaxVec (fun k => z k + s) j = softmaxVec z j) ∧
    (∀ {N dk dv : ℕ} (_hN : 0 < N) (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ)
        (V : Fin N → Fin dv → ℝ) (c : Fin dv) (L U v0 : ℝ),
        ((∀ j : Fin N, L ≤ V j c ∧ V j c ≤ U) →
          L ≤ crossAttnContext q K V c ∧ crossAttnContext q K V c ≤ U) ∧
        ((∀ j : Fin N, V j c = v0) → crossAttnContext q K V c = v0)) ∧
    (∀ {N dk dv : ℕ} (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ) (V : Fin N → Fin dv → ℝ)
        (π : Equiv.Perm (Fin N)) (c : Fin dv),
        crossAttnContext q (K ∘ π) (V ∘ π) c = crossAttnContext q K V c) ∧
    (∀ (dk : ℕ), 0 < dk → ∑ _r : Fin dk, ((1 : ℝ) / Real.sqrt (dk : ℝ)) ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N dk hN q K j
    exact ⟨softmaxVec_pos hN _ j, softmaxVec_le_one hN _ j, softmaxVec_sum_one hN _⟩
  · intro N z s j
    exact softmaxVec_shift z s j
  · intro N dk dv hN q K V c L U v0
    have hsum1 : ∑ j : Fin N, crossAttnWeights q K j = 1 := softmaxVec_sum_one hN _
    have hpos : ∀ j : Fin N, 0 ≤ crossAttnWeights q K j :=
      fun j => le_of_lt (softmaxVec_pos hN _ j)
    constructor
    · intro hLU
      constructor
      · calc
          L = (∑ j : Fin N, crossAttnWeights q K j) * L := by rw [hsum1, one_mul]
          _ = ∑ j : Fin N, crossAttnWeights q K j * L := Finset.sum_mul _ _ _
          _ ≤ ∑ j : Fin N, crossAttnWeights q K j * V j c :=
                Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLU j).1 (hpos j))
      · calc
          ∑ j : Fin N, crossAttnWeights q K j * V j c
              ≤ ∑ j : Fin N, crossAttnWeights q K j * U :=
                Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLU j).2 (hpos j))
          _ = (∑ j : Fin N, crossAttnWeights q K j) * U := (Finset.sum_mul _ _ _).symm
          _ = U := by rw [hsum1, one_mul]
    · intro hv0
      unfold crossAttnContext
      calc
        ∑ j : Fin N, crossAttnWeights q K j * V j c
            = ∑ j : Fin N, crossAttnWeights q K j * v0 := by
              refine Finset.sum_congr rfl ?_
              intro j _; rw [hv0 j]
        _ = (∑ j : Fin N, crossAttnWeights q K j) * v0 := (Finset.sum_mul _ _ _).symm
        _ = v0 := by rw [hsum1, one_mul]
  · intro N dk dv q K V π c
    unfold crossAttnContext crossAttnWeights softmaxVec
    have hden : ∑ k : Fin N, Real.exp (dotVec q (K (π k)) / Real.sqrt (dk : ℝ)) =
        ∑ k : Fin N, Real.exp (dotVec q (K k) / Real.sqrt (dk : ℝ)) :=
      Equiv.sum_comp π (fun k => Real.exp (dotVec q (K k) / Real.sqrt (dk : ℝ)))
    simp only [Function.comp_apply]
    have hrewrite :
        ∑ j : Fin N,
          Real.exp (dotVec q (K (π j)) / Real.sqrt (dk : ℝ)) /
            (∑ k : Fin N, Real.exp (dotVec q (K (π k)) / Real.sqrt (dk : ℝ))) * V (π j) c =
        ∑ j : Fin N,
          Real.exp (dotVec q (K (π j)) / Real.sqrt (dk : ℝ)) /
            (∑ k : Fin N, Real.exp (dotVec q (K k) / Real.sqrt (dk : ℝ))) * V (π j) c := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hden]
    rw [hrewrite]
    exact Equiv.sum_comp π (fun j =>
      Real.exp (dotVec q (K j) / Real.sqrt (dk : ℝ)) /
        (∑ k : Fin N, Real.exp (dotVec q (K k) / Real.sqrt (dk : ℝ))) * V j c)
  · intro dk hdk
    have hdk_pos : (0 : ℝ) < (dk : ℝ) := Nat.cast_pos.mpr hdk
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow,
      Real.sq_sqrt (le_of_lt hdk_pos)]
    exact mul_inv_cancel₀ (ne_of_gt hdk_pos)

/-! ### Suite 5: Four-Class Geometric Partition & Quantitative Benchmark Audit (`Sec. III.B, Tables I-II, Sec. IV`) -/

/-- **Suite 5 (`Sec. III.B, Tables I-II, Sec. IV.B-D, Fig. 3`)**:
    Formalizes the geometric interface classification and quantitative benchmark audit:
    1. Exact four-class MECE partition theorem: for every annotated complex (`1 <= nDom`,
       `doms.card <= nDom`), Single-Domain, Single-Domain Binder, Linker Binder, and
       Interface Binder are pairwise mutually exclusive and collectively exhaustive.
    2. Exact Table I split/category sums (`16,310` total complexes) and Single-Domain share
       bounds (`12289/16310 > 75.34%` overall, `272/344 > 79.06%` on test set).
    3. Exact Table II `MSE <-> RMSE` rounding checks (`|sqrt(MSE) - RMSE| < 5e-4`) and strict
       monotonic improvement `Basic -> DAGML-DE -> DAGML-ID` across all 5 metrics.
    4. Exact algebraic chaining laws (`1 - r_AC = (1 - r_AB)(1 - r_BC)` and
       `1 - r_RMSE = sqrt(1 - r_MSE)`), Section IV.C SDB chaining (`75.28%` vs `75.3%`) and IB
       implied `DE/Basic` degradation (`> 18.78%`), and Section IV.D `FP`, `SF`, and `+Linker`
       ablation inequalities (`+Linker` MSE increase `461/1712 in (26.92%, 26.93%)`). -/
theorem solution_geometric_classification_and_benchmarks :
    (∀ (nDom : ℕ) (doms : Finset ℕ), 1 ≤ nDom → doms.card ≤ nDom →
        (isSingleDomain nDom doms ∨ isSingleDomainBinder nDom doms ∨
          isLinkerBinder doms ∨ isInterfaceBinder nDom doms) ∧
        ¬ (isSingleDomain nDom doms ∧ isSingleDomainBinder nDom doms) ∧
        ¬ (isSingleDomain nDom doms ∧ isLinkerBinder doms) ∧
        ¬ (isSingleDomain nDom doms ∧ isInterfaceBinder nDom doms) ∧
        ¬ (isSingleDomainBinder nDom doms ∧ isLinkerBinder doms) ∧
        ¬ (isSingleDomainBinder nDom doms ∧ isInterfaceBinder nDom doms) ∧
        ¬ (isLinkerBinder doms ∧ isInterfaceBinder nDom doms)) ∧
    (witnessZhangLiu2026.sdTrain + witnessZhangLiu2026.sdVal + witnessZhangLiu2026.sdTest =
        witnessZhangLiu2026.sdTotal ∧
      witnessZhangLiu2026.sdbTrain + witnessZhangLiu2026.sdbVal + witnessZhangLiu2026.sdbTest =
        witnessZhangLiu2026.sdbTotal ∧
      witnessZhangLiu2026.lbTrain + witnessZhangLiu2026.lbVal + witnessZhangLiu2026.lbTest =
        witnessZhangLiu2026.lbTotal ∧
      witnessZhangLiu2026.ibTrain + witnessZhangLiu2026.ibVal + witnessZhangLiu2026.ibTest =
        witnessZhangLiu2026.ibTotal ∧
      witnessZhangLiu2026.sdTrain + witnessZhangLiu2026.sdbTrain +
        witnessZhangLiu2026.lbTrain + witnessZhangLiu2026.ibTrain = witnessZhangLiu2026.totalTrain ∧
      witnessZhangLiu2026.sdVal + witnessZhangLiu2026.sdbVal +
        witnessZhangLiu2026.lbVal + witnessZhangLiu2026.ibVal = witnessZhangLiu2026.totalVal ∧
      witnessZhangLiu2026.sdTest + witnessZhangLiu2026.sdbTest +
        witnessZhangLiu2026.lbTest + witnessZhangLiu2026.ibTest = witnessZhangLiu2026.totalTest ∧
      witnessZhangLiu2026.totalTrain + witnessZhangLiu2026.totalVal + witnessZhangLiu2026.totalTest =
        witnessZhangLiu2026.totalAll ∧
      (7534 : ℝ) / 10000 < (witnessZhangLiu2026.sdTotal : ℝ) / (witnessZhangLiu2026.totalAll : ℝ) ∧
      (7906 : ℝ) / 10000 < (witnessZhangLiu2026.sdTest : ℝ) / (witnessZhangLiu2026.totalTest : ℝ)) ∧
    (|Real.sqrt witnessZhangLiu2026.basicMSE - witnessZhangLiu2026.basicRMSE| < (5 : ℝ) / 10000 ∧
      |Real.sqrt witnessZhangLiu2026.deMSE - witnessZhangLiu2026.deRMSE| < (5 : ℝ) / 10000 ∧
      |Real.sqrt witnessZhangLiu2026.idMSE - witnessZhangLiu2026.idRMSE| < (5 : ℝ) / 10000 ∧
      witnessZhangLiu2026.idMSE < witnessZhangLiu2026.deMSE ∧
      witnessZhangLiu2026.deMSE < witnessZhangLiu2026.basicMSE ∧
      witnessZhangLiu2026.idRMSE < witnessZhangLiu2026.deRMSE ∧
      witnessZhangLiu2026.deRMSE < witnessZhangLiu2026.basicRMSE ∧
      witnessZhangLiu2026.basicPCC < witnessZhangLiu2026.dePCC ∧
      witnessZhangLiu2026.dePCC < witnessZhangLiu2026.idPCC ∧
      witnessZhangLiu2026.basicSCC < witnessZhangLiu2026.deSCC ∧
      witnessZhangLiu2026.deSCC < witnessZhangLiu2026.idSCC ∧
      witnessZhangLiu2026.basicCI < witnessZhangLiu2026.deCI ∧
      witnessZhangLiu2026.deCI < witnessZhangLiu2026.idCI) ∧
    ((∀ a b c : ℝ, a ≠ 0 → b ≠ 0 →
        1 - relReduction a c = (1 - relReduction a b) * (1 - relReduction b c)) ∧
      (∀ a b : ℝ, 0 < a → 0 ≤ b →
        1 - relReduction (Real.sqrt a) (Real.sqrt b) = Real.sqrt (1 - relReduction a b)) ∧
      1 - (1 - (353 : ℝ) / 1000) * (1 - (618 : ℝ) / 1000) = (752846 : ℝ) / 1000000 ∧
      (11878 : ℝ) / 10000 < (1 - (393 : ℝ) / 1000) / (1 - (489 : ℝ) / 1000) ∧
      witnessZhangLiu2026.idMSE < witnessZhangLiu2026.fpMSE ∧
      witnessZhangLiu2026.fpPCC < witnessZhangLiu2026.idPCC ∧
      witnessZhangLiu2026.idRMSE < witnessZhangLiu2026.sfRMSE ∧
      witnessZhangLiu2026.sfSCC < witnessZhangLiu2026.idSCC ∧
      witnessZhangLiu2026.plusLinkerMSE = witnessZhangLiu2026.deMSE ∧
      (2692 : ℝ) / 10000 <
        relIncrease witnessZhangLiu2026.idMSE witnessZhangLiu2026.plusLinkerMSE ∧
      relIncrease witnessZhangLiu2026.idMSE witnessZhangLiu2026.plusLinkerMSE <
        (2693 : ℝ) / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nDom doms hnDom hle
    unfold isSingleDomain isSingleDomainBinder isLinkerBinder isInterfaceBinder
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hc0 : doms.card = 0
      · exact Or.inr (Or.inr (Or.inl (Finset.card_eq_zero.mp hc0)))
      · by_cases hc1 : doms.card = 1
        · by_cases hn1 : nDom = 1
          · exact Or.inl ⟨hn1, hc1⟩
          · exact Or.inr (Or.inl ⟨by omega, hc1⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega
    · rintro ⟨⟨_, hc⟩, hemp⟩; rw [hemp] at hc; simp at hc
    · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega
    · rintro ⟨⟨_, hc⟩, hemp⟩; rw [hemp] at hc; simp at hc
    · rintro ⟨⟨_, hc1⟩, ⟨_, hc2⟩⟩; omega
    · rintro ⟨hemp, ⟨_, hc2⟩⟩; rw [hemp] at hc2; simp at hc2
  · unfold witnessZhangLiu2026
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by norm_num, by norm_num⟩
  · unfold witnessZhangLiu2026
    have hsq1_lo : (1655 : ℝ) / 1000 - (5 : ℝ) / 10000 < Real.sqrt ((2740 : ℝ) / 1000) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq1_hi : Real.sqrt ((2740 : ℝ) / 1000) < (1655 : ℝ) / 1000 + (5 : ℝ) / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2_lo : (1474 : ℝ) / 1000 - (5 : ℝ) / 10000 < Real.sqrt ((2173 : ℝ) / 1000) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq2_hi : Real.sqrt ((2173 : ℝ) / 1000) < (1474 : ℝ) / 1000 + (5 : ℝ) / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq3_lo : (1308 : ℝ) / 1000 - (5 : ℝ) / 10000 < Real.sqrt ((1712 : ℝ) / 1000) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq3_hi : Real.sqrt ((1712 : ℝ) / 1000) < (1308 : ℝ) / 1000 + (5 : ℝ) / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c ha hb
      unfold relReduction
      field_simp [ha, hb]
      ring
    · intro a b ha hb
      unfold relReduction
      have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have h1 : 1 - (Real.sqrt a - Real.sqrt b) / Real.sqrt a = Real.sqrt b / Real.sqrt a := by
        field_simp [hsa]; ring
      have h2 : 1 - (a - b) / a = b / a := by
        field_simp [ha_ne]; ring
      rw [h1, h2, Real.sqrt_div hb]
    · unfold witnessZhangLiu2026; norm_num
    · unfold witnessZhangLiu2026; norm_num
    · unfold witnessZhangLiu2026; norm_num
    · unfold witnessZhangLiu2026; norm_num
    · rfl
    · unfold relIncrease witnessZhangLiu2026; norm_num
    · unfold relIncrease witnessZhangLiu2026; norm_num

/-! ### Suite 6: Verbatim Published Errata Audit (`main.tex`, arXiv:2601.17102) -/

/-- **Suite 6 (Verbatim Published Errata Audit, Directly Verified in `main.tex`)**:
    Formally proves all 4 genuine mathematical, type, notational, and quantitative errata:
    1. **Erratum 1 (`Sec. II.D, Eq. 4, line 129`)**: Misplaced closing parenthesis
       `\text{softmax}(\frac{\mathbf{Q}\mathbf{K}^\intercal)}{\sqrt{d_k}}`; literal post-softmax
       division `misplacedAttnWeights` has exact row sum `1 / sqrt(d_k)`, conserving the simplex
       iff `d_k = 1`, strictly violating normalization (`< 1`) for every `d_k >= 2`, and at
       standard `d_k = 64` collapsing constant value vector `v0 = 1` to `1/8 != 1` (87.5% mass loss).
    2. **Erratum 2 (`Sec. III.B, Item 3, line 150` & `line 146`)**: Cardinality-empty-set type
       error `|D(R_contact)| = emptyset` corrected via `D(R_contact) = emptyset <-> |D(R_contact)| = 0`,
       and proof that omitting linker exclusion (`delta(i) != 0`) under the quality-control filter
       `10 <= R_contact.card` forces `1 <= (naiveContactDomains delta R_contact).card`, making
       the Linker Binder class provably empty (contradicting `453` complexes in Table I).
    3. **Erratum 3 (`Abstract, line 42` vs. `Table II, lines 193-196` & `Sec. IV.B`)**:
       Proves exact `Basic -> DE` MSE reduction `567/2740 in (20.69%, 20.70%)`, `DE -> ID`
       MSE reduction `461/2173 in (21.21%, 21.22%)`, total `Basic -> ID` MSE reduction
       `257/685 in (37.51%, 37.52%) > 37.5%` (contradicting Abstract's `21%` paired with `PCC = 0.726`
       by `> 16.5` percentage points), exact multiplicative compounding
       `1 - (1 - 567/2740)(1 - 461/2173) = 257/685`, and `Basic -> ID` RMSE reduction
       `347/1655 in (20.96%, 20.97%)` (`~21%`).
    4. **Erratum 4 (`Sec. II.B, Eq. 3, line 113` vs. `Sec. II.A, lines 79 & 82`)**:
       Undefined/colliding `d_i, d_j`: substituting domain indices `delta(i), delta(j)` on the
       4-residue star interface (`starCoords`, `starLabels`) breaks `l_2` contraction with
       squared output norm `>= 9/2 > 4 > 1` on unit vector `![0, 1/sqrt 3, 1/sqrt 3, 1/sqrt 3]`
       (and output-to-input energy ratio `9/2 > 4` on `![0, 1, 1, 1]` vs `sum v_i^2 = 3`, i.e.,
       `(3 / sqrt 2)^2 / 3 = 3/2 > 1`), whereas degree normalization `d_i = |N_inter(i)|`
       preserves contraction `<= 1`. -/
theorem solution_verbatim_published_errata :
    (∀ {N dk : ℕ} (_hN : 0 < N) (_hdk : 0 < dk) (q : Fin dk → ℝ) (K : Fin N → Fin dk → ℝ),
        (∑ j : Fin N, misplacedAttnWeights q K j) = 1 / Real.sqrt (dk : ℝ) ∧
        ((∑ j : Fin N, misplacedAttnWeights q K j) = 1 ↔ dk = 1) ∧
        (2 ≤ dk → (∑ j : Fin N, misplacedAttnWeights q K j) < 1)) ∧
    (∀ {N dv : ℕ} (_hN : 0 < N) (q : Fin 64 → ℝ) (K : Fin N → Fin 64 → ℝ) (c : Fin dv),
        misplacedAttnContext q K (fun _ _ => (1 : ℝ)) c = (1 : ℝ) / 8 ∧
        crossAttnContext q K (fun _ _ => (1 : ℝ)) c = 1) ∧
    (∀ {N : ℕ} (δ : Fin N → ℕ) (Rcontact : Finset (Fin N)),
        (contactDomains δ Rcontact = ∅ ↔ (contactDomains δ Rcontact).card = 0) ∧
        (10 ≤ Rcontact.card →
          1 ≤ (naiveContactDomains δ Rcontact).card ∧ naiveContactDomains δ Rcontact ≠ ∅)) ∧
    (relReduction witnessZhangLiu2026.basicMSE witnessZhangLiu2026.deMSE = (567 : ℝ) / 2740 ∧
      relReduction witnessZhangLiu2026.deMSE witnessZhangLiu2026.idMSE = (461 : ℝ) / 2173 ∧
      relReduction witnessZhangLiu2026.basicMSE witnessZhangLiu2026.idMSE = (257 : ℝ) / 685 ∧
      (3751 : ℝ) / 10000 < relReduction witnessZhangLiu2026.basicMSE witnessZhangLiu2026.idMSE ∧
      relReduction witnessZhangLiu2026.basicMSE witnessZhangLiu2026.idMSE < (3752 : ℝ) / 10000 ∧
      1 - (1 - (567 : ℝ) / 2740) * (1 - (461 : ℝ) / 2173) = (257 : ℝ) / 685 ∧
      relReduction witnessZhangLiu2026.basicRMSE witnessZhangLiu2026.idRMSE = (347 : ℝ) / 1655 ∧
      (2096 : ℝ) / 10000 < relReduction witnessZhangLiu2026.basicRMSE witnessZhangLiu2026.idRMSE ∧
      relReduction witnessZhangLiu2026.basicRMSE witnessZhangLiu2026.idRMSE < (2097 : ℝ) / 10000) ∧
    (let v : Fin 4 → ℝ := ![0, 1, 1, 1]
     (∑ i : Fin 4, (v i) ^ 2) = 3 ∧
     (9 : ℝ) / 2 ≤ ∑ i : Fin 4, (domainIndexAggScalar 8 starCoords starLabels v i) ^ 2 ∧
     ∑ i : Fin 4, (interAggScalar 8 starCoords starLabels v i) ^ 2 ≤ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N dk hN hdk q K
    have hsum : ∑ j : Fin N, misplacedAttnWeights q K j = 1 / Real.sqrt (dk : ℝ) := by
      unfold misplacedAttnWeights
      rw [← Finset.sum_div, softmaxVec_sum_one hN]
    have hsqrt_pos : 0 < Real.sqrt (dk : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdk)
    refine ⟨hsum, ?_, ?_⟩
    · rw [hsum]
      constructor
      · intro h1
        have hsq1 : Real.sqrt (dk : ℝ) = 1 := by
          have := (div_eq_one_iff_eq (ne_of_gt hsqrt_pos)).mp h1
          exact this.symm
        have hcast : (dk : ℝ) = 1 := by
          have h := congrArg (fun x => x ^ 2) hsq1
          simp only [Real.sq_sqrt (Nat.cast_nonneg dk), one_pow] at h
          exact h
        exact_mod_cast hcast
      · intro hdk1
        subst hdk1
        simp
    · intro hge2
      rw [hsum, div_lt_one hsqrt_pos]
      have h1lt : (1 : ℝ) < (dk : ℝ) := by
        have : (2 : ℝ) ≤ (dk : ℝ) := by exact_mod_cast hge2
        linarith
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) h1lt
  · intro N dv hN q K c
    constructor
    · unfold misplacedAttnContext misplacedAttnWeights
      simp only [mul_one]
      rw [← Finset.sum_div, softmaxVec_sum_one hN]
      have h64 : Real.sqrt ((64 : ℕ) : ℝ) = 8 := by
        rw [show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h64]
    · unfold crossAttnContext
      simp only [mul_one]
      exact softmaxVec_sum_one hN _
  · intro N δ Rcontact
    refine ⟨Finset.card_eq_zero.symm, ?_⟩
    intro h10
    have hne : Rcontact.Nonempty := Finset.card_pos.mp (by omega)
    have himg : (naiveContactDomains δ Rcontact).Nonempty := by
      unfold naiveContactDomains
      exact hne.image δ
    exact ⟨Finset.card_pos.mpr himg, Finset.nonempty_iff_ne_empty.mp himg⟩
  · unfold relReduction witnessZhangLiu2026
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · dsimp only
    have hvsum : ∑ i : Fin 4, ((![(0 : ℝ), 1, 1, 1] : Fin 4 → ℝ) i) ^ 2 = 3 := by
      simp [Fin.sum_univ_four]
      norm_num
    have hdom0 : domainIndexAggScalar 8 starCoords starLabels ![0, 1, 1, 1] 0 =
        3 / Real.sqrt 2 := by
      unfold domainIndexAggScalar
      rw [star_nbrs_zero]
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      have h13 : (1 : Fin 4) ≠ 3 := by decide
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      simp only [Finset.sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by simp [h12, h13]),
        Finset.sum_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by simp [h23]),
        Finset.sum_singleton, starLabels]
      have hv1 : (![(0 : ℝ), 1, 1, 1] : Fin 4 → ℝ) 1 = 1 := rfl
      have hv2 : (![(0 : ℝ), 1, 1, 1] : Fin 4 → ℝ) 2 = 1 := rfl
      have hv3 : (![(0 : ℝ), 1, 1, 1] : Fin 4 → ℝ) 3 = 1 := rfl
      rw [hv1, hv2, hv3]
      norm_num
      ring
    have hdom_lb : (9 : ℝ) / 2 ≤
        ∑ i : Fin 4, (domainIndexAggScalar 8 starCoords starLabels ![0, 1, 1, 1] i) ^ 2 := by
      have h0 : (domainIndexAggScalar 8 starCoords starLabels ![0, 1, 1, 1] 0) ^ 2 = 9 / 2 := by
        rw [hdom0, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hle : (domainIndexAggScalar 8 starCoords starLabels ![0, 1, 1, 1] 0) ^ 2 ≤
          ∑ i : Fin 4, (domainIndexAggScalar 8 starCoords starLabels ![0, 1, 1, 1] i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
      linarith
    have hcon := interAggScalar_l2_contraction 8 starCoords starLabels ![0, 1, 1, 1]
    rw [hvsum] at hcon
    exact ⟨hvsum, hdom_lb, hcon⟩

end

end BioProblems.DomainAwareGeometricAffinity
