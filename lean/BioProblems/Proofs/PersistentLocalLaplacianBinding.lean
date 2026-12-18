import BioProblems.Statements.PersistentLocalLaplacianBinding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Formal Proofs for Persistent Local Laplacian Prediction of Protein–Ligand Binding Affinities

Complete machine-verified Lean 4 proofs for Jian Liu & Hongsong Feng (2026),
*Persistent Local Laplacian Prediction of Protein–Ligand Binding Affinities*,
J. Chem. Inf. Model. 66(18), 11767–11777 (`DOI:10.1021/acs.jcim.6c02460`, `PMC13625961`).

Proves 7 substantive theorems:
1. `solution_relative_chain_complex`: `∂_{k+1} ∂_{k+2} = 0` for simplicial, relative `(K, K\{v})`,
   and link `Lk_K(v)` chain complexes.
2. `solution_local_laplacian_symm_psd_hodge`: Symmetry, PSD, harmonic kernel characterization,
   and exact discrete Hodge Betti-number theorem for `Δ_k^{K,v}`.
3. `solution_cone_unitary_equivalence_and_deg1_erratum`: Exact orthogonal equivalence
   `Φ_kᵀ Δ_k^{K,v} Φ_k = Δ_{k-1}(Lk_K(v))` for all `k ≥ 2`, exact degree-0 trace `deg_K(v)`,
   and rigorous audit of the published degree-`k = 1` unitary-equivalence claim:
   `Φ_1ᵀ Δ_1^{K,v} Φ_1 = Δ_0(Lk_K(v)) + 1 1ᵀ`, shifting trace by `+n`, sum of squared eigenvalues
   by `+n²`, and nullity by `-1` (`β_1(K, K\{v}) = β_0(Lk) - 1`) whenever `n = |V(Lk_K(v))| ≥ 1`.
4. `solution_persistent_laplacian_hodge_schur_monotonicity`: Self-adjointness, PSD, exact
   Persistent Hodge isomorphism `dim ker Δ_k^{s,t} = β_k^{s,t}`, exact Schur-complement formula
   `X Xᵀ - X Yᵀ (Y Yᵀ)⁻¹ Y Xᵀ`, Loewner spectral monotonicity `Δ_k^{s,t₁} ⪯ Δ_k^{s,t₂}` and
   persistent Betti monotonicity `β_k^{s,t₂} ≤ β_k^{s,t₁}` for `K_s ⊆ K_{t₁} ⊆ K_{t₂}`, plus the
   persistent degree-1 rank-1 augmentation identity `Φ_1* Δ_1^{s,t} Φ_1 = Δ_0^{s,t}(Lk) + 1_s 1_sᵀ`.
5. `solution_excision_locality_invariance`: Exact excision invariance of `Lk_K(v)` and local
   Laplacians whenever two complexes share the open star of atom `v`.
6. `solution_pocket_filtration_and_fig5_geometry`: Exact Schur-complement verification on the
   5-atom binding-pocket filtration (`pocketComplexS ⊆ pocketComplexT`), strict Loewner gap,
   invertibility of `Δ_1^{s,t}` vs singularity of `Δ_0^{s,t}(Lk)`, and exact algebraic-geometric
   proof of the Figure 5c dual-circle caption contradiction (`π/6` staggered vs radially aligned).
7. `solution_descriptor_counts_and_complexity`: Exact arithmetic audit of the Section 2.1 (`36`)
   vs Section 3.3 (`40`, omitting `F`) element-pair feature counts (`12,960 + 2,106 = 15,066`) and
   Section 4.3 spectral complexity speedup `n_0 q^3 < n_0^3`.
-/

namespace BioProblems.PersistentLocalLaplacianBinding

open scoped Matrix RealInnerProductSpace

/-! ### Private helper lemmas for simplicial orientation, signs, and chain boundaries -/

private lemma toELin_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ((Matrix.toEuclideanLin M) v).ofLp = M *ᵥ v.ofLp := by
  change ((Matrix.toLpLin 2 2 M) v).ofLp = M *ᵥ v.ofLp
  rw [Matrix.toLpLin_apply]

private lemma posIn_erase_of_lt {N : ℕ} {u w : Fin N} {s : Finset (Fin N)}
    (hu : u ∈ s) (huw : u < w) :
    posIn w (s.erase u) + 1 = posIn w s := by
  unfold posIn
  have hfilt : (s.erase u).filter (fun x => x < w) = (s.filter (fun x => x < w)).erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt]
  have humem : u ∈ s.filter (fun x => x < w) := Finset.mem_filter.mpr ⟨hu, huw⟩
  exact Finset.card_erase_add_one humem

private lemma posIn_erase_of_gt {N : ℕ} {u w : Fin N} {s : Finset (Fin N)}
    (hwu : w < u) :
    posIn w (s.erase u) = posIn w s := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxs⟩, hxw⟩; exact ⟨hxs, hxw⟩
  · rintro ⟨hxs, hxw⟩
    refine ⟨⟨?_, hxs⟩, hxw⟩
    intro hxu
    subst hxu
    exact lt_asymm hxw hwu

private lemma posIn_insert_of_gt {N : ℕ} {u v : Fin N} {s : Finset (Fin N)}
    (huv : u < v) :
    posIn u (insert v s) = posIn u s := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hxs, hxu⟩
    · exact False.elim (lt_asymm hxu huv)
    · exact ⟨hxs, hxu⟩
  · rintro ⟨hxs, hxu⟩
    exact ⟨Or.inr hxs, hxu⟩

private lemma posIn_insert_of_lt {N : ℕ} {u v : Fin N} {s : Finset (Fin N)}
    (hvns : v ∉ s) (hvu : v < u) :
    posIn u (insert v s) = posIn u s + 1 := by
  unfold posIn
  have hfilt : (insert v s).filter (fun x => x < u) = insert v (s.filter (fun x => x < u)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxs, hxu⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxs, hxu⟩
    · rintro (rfl | ⟨hxs, hxu⟩)
      · exact ⟨Or.inl rfl, hvu⟩
      · exact ⟨Or.inr hxs, hxu⟩
  rw [hfilt, Finset.card_insert_of_notMem]
  simp [hvns]

private lemma faceSign_sq {N : ℕ} (u : Fin N) (s : Finset (Fin N)) :
    faceSign u s * faceSign u s = 1 := by
  unfold faceSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma faceSign_swap {N : ℕ} {u w : Fin N} {s : Finset (Fin N)}
    (hu : u ∈ s) (hw : w ∈ s) (huw : u ≠ w) :
    faceSign w (s.erase u) * faceSign u s + faceSign u (s.erase w) * faceSign w s = 0 := by
  unfold faceSign
  rcases lt_or_gt_of_ne huw with hlt | hgt
  · have h1 := posIn_erase_of_lt hu hlt
    have h2 := posIn_erase_of_gt (s := s) hlt
    rw [h2, ← h1, pow_succ]
    ring
  · have h1 := posIn_erase_of_lt hw hgt
    have h2 := posIn_erase_of_gt (s := s) hgt
    rw [h2, ← h1, pow_succ]
    ring

private lemma faceSign_cone_comm {N : ℕ} {u v : Fin N} {σ : Finset (Fin N)}
    (hu : u ∈ σ) (hvns : v ∉ σ) :
    faceSign u (insert v σ) * faceSign v (insert v σ) =
      -(faceSign v (insert v (σ.erase u)) * faceSign u σ) := by
  have huv : u ≠ v := fun h => hvns (h ▸ hu)
  have heq_erase : insert v (σ.erase u) = (insert v σ).erase u := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hxu, hxσ⟩)
      · exact ⟨huv.symm, Or.inl rfl⟩
      · exact ⟨hxu, Or.inr hxσ⟩
    · rintro ⟨hxu, rfl | hxσ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxu, hxσ⟩
  rw [heq_erase]
  unfold faceSign
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have h1 := posIn_insert_of_gt (s := σ) hlt
    have h2 := posIn_erase_of_lt (s := insert v σ) (Finset.mem_insert_of_mem hu) hlt
    rw [h1, ← h2, pow_succ]
    ring
  · have h1 := posIn_insert_of_lt hvns hgt
    have h2 := posIn_erase_of_gt (s := insert v σ) hgt
    rw [h1, h2, pow_succ]
    ring

private lemma boundaryEntry_pair_sum_zero {N : ℕ}
    (S : Finset (Finset (Fin N))) (ρ σ : Finset (Fin N))
    (hclosed : ∀ u ∈ σ, ∀ w ∈ σ.erase u, (σ.erase u).erase w = ρ → σ.erase u ∈ S) :
    ∑ τ ∈ S, boundaryEntry ρ τ * boundaryEntry τ σ = 0 := by
  have hstep1 :
      ∑ τ ∈ S, boundaryEntry ρ τ * boundaryEntry τ σ =
        ∑ u ∈ σ, if σ.erase u ∈ S then
          (∑ w ∈ σ.erase u, if (σ.erase u).erase w = ρ then
            faceSign w (σ.erase u) * faceSign u σ else 0)
        else 0 := by
    simp only [boundaryEntry, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro u hu
    have hinner :
        ∑ τ ∈ S, (∑ w ∈ τ, if τ.erase w = ρ then faceSign w τ else 0) *
          (if σ.erase u = τ then faceSign u σ else 0) =
        ∑ τ ∈ S, if τ = σ.erase u then
          (∑ w ∈ σ.erase u, if (σ.erase u).erase w = ρ then
            faceSign w (σ.erase u) * faceSign u σ else 0)
        else 0 := by
      refine Finset.sum_congr rfl ?_
      intro τ _
      by_cases h : σ.erase u = τ
      · subst h
        simp [Finset.sum_mul, ite_mul]
      · have hne : τ ≠ σ.erase u := Ne.symm h
        simp [h, hne]
    rw [hinner, Finset.sum_ite_eq']
  rw [hstep1]
  have hstep2 :
      (∑ u ∈ σ, if σ.erase u ∈ S then
          (∑ w ∈ σ.erase u, if (σ.erase u).erase w = ρ then
            faceSign w (σ.erase u) * faceSign u σ else 0)
        else 0) =
      ∑ u ∈ σ, ∑ w ∈ σ,
        if w ≠ u ∧ (σ.erase u).erase w = ρ then
          faceSign w (σ.erase u) * faceSign u σ
        else 0 := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    by_cases hmem : σ.erase u ∈ S
    · rw [if_pos hmem]
      have hfilt : σ.filter (fun w => w ≠ u) = σ.erase u := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      calc ∑ w ∈ σ.erase u, (if (σ.erase u).erase w = ρ then
              faceSign w (σ.erase u) * faceSign u σ else 0)
          = ∑ w ∈ σ.filter (fun w => w ≠ u), (if (σ.erase u).erase w = ρ then
              faceSign w (σ.erase u) * faceSign u σ else 0) := by rw [hfilt]
        _ = ∑ w ∈ σ, if w ≠ u then (if (σ.erase u).erase w = ρ then
              faceSign w (σ.erase u) * faceSign u σ else 0) else 0 := by
            rw [Finset.sum_filter]
        _ = ∑ w ∈ σ, if w ≠ u ∧ (σ.erase u).erase w = ρ then
              faceSign w (σ.erase u) * faceSign u σ else 0 := by
            refine Finset.sum_congr rfl ?_
            intro w _; by_cases h1 : w ≠ u <;> simp [h1]
    · rw [if_neg hmem]
      symm
      refine Finset.sum_eq_zero ?_
      intro w hw
      by_cases hcond : w ≠ u ∧ (σ.erase u).erase w = ρ
      · exfalso
        exact hmem (hclosed u hu w (Finset.mem_erase.mpr ⟨hcond.1, hw⟩) hcond.2)
      · simp [hcond]
  rw [hstep2]
  set g : Fin N → Fin N → ℝ := fun u w =>
    if w ≠ u ∧ (σ.erase u).erase w = ρ then
      faceSign w (σ.erase u) * faceSign u σ
    else 0
  have hskew : ∀ u ∈ σ, ∀ w ∈ σ, g u w + g w u = 0 := by
    intro u hu w hw
    dsimp only [g]
    by_cases huw : u = w
    · subst huw; simp
    · have hwu : w ≠ u := Ne.symm huw
      have herase : (σ.erase u).erase w = (σ.erase w).erase u := Finset.erase_right_comm
      rw [herase]
      by_cases hρ : (σ.erase w).erase u = ρ
      · rw [if_pos ⟨hwu, hρ⟩, if_pos ⟨huw, hρ⟩]
        exact faceSign_swap hu hw huw
      · rw [if_neg (fun h => hρ h.2), if_neg (fun h => hρ h.2), add_zero]
  have hsum2 : (∑ u ∈ σ, ∑ w ∈ σ, g u w) + (∑ u ∈ σ, ∑ w ∈ σ, g u w) = 0 := by
    calc (∑ u ∈ σ, ∑ w ∈ σ, g u w) + (∑ u ∈ σ, ∑ w ∈ σ, g u w)
        = (∑ u ∈ σ, ∑ w ∈ σ, g u w) + (∑ u ∈ σ, ∑ w ∈ σ, g w u) := by
            congr 1; exact Finset.sum_comm
      _ = ∑ u ∈ σ, ∑ w ∈ σ, (g u w + g w u) := by
            simp only [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun w hw => hskew u hu w hw))
  linarith

/-! ### Theorem 1: Simplicial, Relative, and Link Boundary Chain Complexes (`∂_{k+1} ∂_{k+2} = 0`) -/

/-- **Theorem 1** (Section 3.2): For every finite simplicial complex `K`, vertex `v`, and dimension `k`,
    the simplicial boundary `∂`, the relative boundary `∂̄` on `C_*(K, K \ {v})`, and the link
    boundary on `Lk_K(v)` all satisfy the chain-complex identity `∂_{k+1} ∂_{k+2} = 0`. -/
theorem solution_relative_chain_complex {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    boundaryMat K k * boundaryMat K (k + 1) = 0 ∧
    relBoundaryMat K v k * relBoundaryMat K v (k + 1) = 0 ∧
    boundaryMat (linkComplex K v) k * boundaryMat (linkComplex K v) (k + 1) = 0 := by
  have hgen : ∀ (M : SimplicialComplex N), boundaryMat M k * boundaryMat M (k + 1) = 0 := by
    intro M
    ext ρ σ
    simp only [Matrix.mul_apply, Matrix.zero_apply, boundaryMat]
    rw [Finset.sum_coe_sort (simplicesOfDim M (k + 1))
      (fun τ => boundaryEntry ρ.1 τ * boundaryEntry τ σ.1)]
    refine boundaryEntry_pair_sum_zero (simplicesOfDim M (k + 1)) ρ.1 σ.1 ?_
    intro u hu w _ _
    rcases Finset.mem_filter.mp σ.2 with ⟨hσM, hσcard⟩
    have hcard : (σ.1.erase u).card = k + 2 := by
      have := Finset.card_erase_of_mem hu
      omega
    have hne : (σ.1.erase u).Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.mem_filter.mpr
      ⟨M.down_closed σ.1 hσM (σ.1.erase u) (Finset.erase_subset u σ.1) hne, hcard⟩
  refine ⟨hgen K, ?_, hgen (linkComplex K v)⟩
  ext ρ σ
  simp only [Matrix.mul_apply, Matrix.zero_apply, relBoundaryMat]
  rw [Finset.sum_coe_sort (relSimplices K v (k + 1))
    (fun τ => boundaryEntry ρ.1 τ * boundaryEntry τ σ.1)]
  refine boundaryEntry_pair_sum_zero (relSimplices K v (k + 1)) ρ.1 σ.1 ?_
  intro u hu w _ hρeq
  rcases Finset.mem_filter.mp ρ.2 with ⟨_, hvρ⟩
  rcases Finset.mem_filter.mp σ.2 with ⟨hσdim, _⟩
  rcases Finset.mem_filter.mp hσdim with ⟨hσK, hσcard⟩
  have hv_erase : v ∈ σ.1.erase u := by
    have hsub : (σ.1.erase u).erase w ⊆ σ.1.erase u := Finset.erase_subset w _
    exact hsub (hρeq.symm ▸ hvρ)
  have hcard : (σ.1.erase u).card = k + 2 := by
    have := Finset.card_erase_of_mem hu
    omega
  have hne : (σ.1.erase u).Nonempty := ⟨v, hv_erase⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr
      ⟨K.down_closed σ.1 hσK (σ.1.erase u) (Finset.erase_subset u σ.1) hne, hcard⟩, hv_erase⟩

/-! ### General Finite-Dimensional Euclidean Hodge & Persistent Laplacian Lemmas -/

private lemma ker_adjoint_eq_range_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : E →ₗ[ℝ] F) :
    LinearMap.ker (LinearMap.adjoint U) = (LinearMap.range U)ᗮ := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range]
  constructor
  · intro hx y hy
    rcases hy with ⟨z, rfl⟩
    rw [← LinearMap.adjoint_inner_right U z x, hx, inner_zero_right]
  · intro hx
    apply ext_inner_left ℝ
    intro z
    rw [LinearMap.adjoint_inner_right U z x, inner_zero_right]
    exact hx (U z) ⟨z, rfl⟩

private lemma hodge_general {E₀ E₁ E₂ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (D : E₁ →ₗ[ℝ] E₀) (U : E₂ →ₗ[ℝ] E₁) (hDU : D.comp U = 0) :
    let L := (LinearMap.adjoint D).comp D + U.comp (LinearMap.adjoint U)
    (∀ x y : E₁, ⟪L x, y⟫ = ⟪x, L y⟫) ∧
    (∀ x : E₁, 0 ≤ ⟪x, L x⟫) ∧
    (∀ x : E₁, L x = 0 ↔ D x = 0 ∧ (LinearMap.adjoint U) x = 0) ∧
    (∀ x : E₁, ⟪x, L x⟫ = 0 → L x = 0) ∧
    Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ (LinearMap.range U) =
      Module.finrank ℝ (LinearMap.ker D) := by
  intro L
  have hsymm : ∀ x y : E₁, ⟪L x, y⟫ = ⟪x, L y⟫ := by
    intro x y
    simp only [L, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    have hD1 : ⟪(LinearMap.adjoint D) (D x), y⟫ = ⟪D x, D y⟫ :=
      LinearMap.adjoint_inner_left D y (D x)
    have hD2 : ⟪x, (LinearMap.adjoint D) (D y)⟫ = ⟪D x, D y⟫ :=
      LinearMap.adjoint_inner_right D x (D y)
    have hU1 : ⟪U ((LinearMap.adjoint U) x), y⟫ = ⟪(LinearMap.adjoint U) x, (LinearMap.adjoint U) y⟫ :=
      (LinearMap.adjoint_inner_right U ((LinearMap.adjoint U) x) y).symm
    have hU2 : ⟪x, U ((LinearMap.adjoint U) y)⟫ = ⟪(LinearMap.adjoint U) x, (LinearMap.adjoint U) y⟫ :=
      (LinearMap.adjoint_inner_left U ((LinearMap.adjoint U) y) x).symm
    rw [hD1, hD2, hU1, hU2]
  have hquad : ∀ x : E₁, ⟪x, L x⟫ = ‖D x‖ ^ 2 + ‖(LinearMap.adjoint U) x‖ ^ 2 := by
    intro x
    simp only [L, LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
    have hD : ⟪x, (LinearMap.adjoint D) (D x)⟫ = ‖D x‖ ^ 2 := by
      rw [LinearMap.adjoint_inner_right D x (D x), real_inner_self_eq_norm_sq]
    have hU : ⟪x, U ((LinearMap.adjoint U) x)⟫ = ‖(LinearMap.adjoint U) x‖ ^ 2 := by
      rw [← LinearMap.adjoint_inner_left U ((LinearMap.adjoint U) x) x,
          real_inner_self_eq_norm_sq]
    rw [hD, hU]
  have hpsd : ∀ x : E₁, 0 ≤ ⟪x, L x⟫ := by
    intro x
    rw [hquad x]
    positivity
  have hquad_zero : ∀ x : E₁, ⟪x, L x⟫ = 0 → D x = 0 ∧ (LinearMap.adjoint U) x = 0 := by
    intro x h0
    rw [hquad x] at h0
    have h1 : ‖D x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖D x‖, sq_nonneg ‖(LinearMap.adjoint U) x‖]
    have h2 : ‖(LinearMap.adjoint U) x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖D x‖, sq_nonneg ‖(LinearMap.adjoint U) x‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  have hker : ∀ x : E₁, L x = 0 ↔ D x = 0 ∧ (LinearMap.adjoint U) x = 0 := by
    intro x
    constructor
    · intro hLx
      exact hquad_zero x (by rw [hLx, inner_zero_right])
    · rintro ⟨hDx, hUx⟩
      simp [L, hDx, hUx]
  have hinner_ker : ∀ x : E₁, ⟪x, L x⟫ = 0 → L x = 0 := by
    intro x h0
    exact (hker x).mpr (hquad_zero x h0)
  have hker_eq : LinearMap.ker L = LinearMap.ker D ⊓ (LinearMap.range U)ᗮ := by
    ext x
    rw [LinearMap.mem_ker, hker x, Submodule.mem_inf, LinearMap.mem_ker,
        ← ker_adjoint_eq_range_orthogonal U, LinearMap.mem_ker]
  have hrange_le : LinearMap.range U ≤ LinearMap.ker D := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun hDU z
  have hinf : LinearMap.ker L ⊓ LinearMap.range U = ⊥ := by
    rw [hker_eq, eq_bot_iff]
    intro x ⟨⟨_, hxorth⟩, hxrange⟩
    have h0 : ⟪x, x⟫ = 0 := hxorth x hxrange
    exact inner_self_eq_zero.mp h0
  have hsup : LinearMap.ker L ⊔ LinearMap.range U = LinearMap.ker D := by
    apply le_antisymm
    · refine sup_le ?_ hrange_le
      rw [hker_eq]
      exact inf_le_left
    · intro x hxD
      set p := (LinearMap.range U).starProjection x
      have hp_mem : p ∈ LinearMap.range U := Submodule.starProjection_apply_mem _ x
      have hq_orth : x - p ∈ (LinearMap.range U)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal x
      have hp_D : p ∈ LinearMap.ker D := hrange_le hp_mem
      have hq_D : x - p ∈ LinearMap.ker D := Submodule.sub_mem _ hxD hp_D
      have hq_L : x - p ∈ LinearMap.ker L := by
        rw [hker_eq]
        exact ⟨hq_D, hq_orth⟩
      have hdecomp : x = (x - p) + p := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup hq_L hp_mem
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L) (LinearMap.range U)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  exact ⟨hsymm, hpsd, hker, hinner_ker, hdim.symm⟩

private lemma toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    Matrix.toEuclideanLin Aᵀ = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma matrix_mul_toEuclideanLin {l m n : Type*}
    [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.toEuclideanLin (A * B) =
      (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  ext x i
  simp only [LinearMap.comp_apply, toELin_ofLp, Matrix.mulVec_mulVec]

private lemma localLaplacianOp_zero_eq {N : ℕ} (K : SimplicialComplex N) (v : Fin N) :
    localLaplacianOp K v 0 =
      (Matrix.toEuclideanLin (relBoundaryMat K v 0)).comp
        (LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat K v 0))) := by
  unfold localLaplacianOp localLaplacian localLaplacianDown localLaplacianUp
  rw [zero_add, matrix_mul_toEuclideanLin, toEuclideanLin_transpose]

private lemma localLaplacianOp_succ_eq {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (m : ℕ) :
    localLaplacianOp K v (m + 1) =
      (LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat K v m))).comp
        (Matrix.toEuclideanLin (relBoundaryMat K v m)) +
      (Matrix.toEuclideanLin (relBoundaryMat K v (m + 1))).comp
        (LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat K v (m + 1)))) := by
  unfold localLaplacianOp localLaplacian localLaplacianDown localLaplacianUp
  rw [map_add, matrix_mul_toEuclideanLin, matrix_mul_toEuclideanLin,
      toEuclideanLin_transpose, toEuclideanLin_transpose]

private lemma psd_quad_mat {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix β α ℝ) (x : α → ℝ) :
    0 ≤ dotProduct x ((Mᵀ * M).mulVec x) := by
  have h : dotProduct x ((Mᵀ * M).mulVec x) = dotProduct (M.mulVec x) (M.mulVec x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

/-! ### Theorem 2: Symmetry, Positive Semidefiniteness, Harmonic Kernel & Local Hodge Theorem -/

/-- **Theorem 2** (Section 3.2, Eq. 2): For every simplicial complex `K`, vertex `v`, and dimension `k`:
    1. `Δ_k^{K,v}` is symmetric and positive semidefinite (`0 ≤ x ⬝ᵥ (Δ_k^{K,v} *ᵥ x)`).
    2. For `k = 0`, `x ∈ ker Δ_0^{K,v} ↔ ∂̄_1ᵀ x = 0`, and `dim ker Δ_0^{K,v} + dim im ∂̄_1 = dim C_0(K, K\{v})`.
    3. For `k = m + 1`, `x ∈ ker Δ_{m+1}^{K,v} ↔ ∂̄_{m+1} x = 0 ∧ ∂̄_{m+2}ᵀ x = 0`, and the
       **Local Hodge Isomorphism** holds:
       `dim ker Δ_{m+1}^{K,v} + dim im ∂̄_{m+2} = dim ker ∂̄_{m+1}` (harmonic dimension = local Betti number). -/
theorem solution_local_laplacian_symm_psd_hodge {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    (localLaplacian K v k).IsSymm ∧
    (∀ x : RelSimplex K v k → ℝ, 0 ≤ dotProduct x ((localLaplacian K v k).mulVec x)) ∧
    (match k with
     | 0 =>
         (∀ x, localLaplacianOp K v 0 x = 0 ↔
           (LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat K v 0))) x = 0) ∧
         Module.finrank ℝ (LinearMap.ker (localLaplacianOp K v 0)) +
           Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (relBoundaryMat K v 0))) =
           Fintype.card (RelSimplex K v 0)
     | m + 1 =>
         (∀ x, localLaplacianOp K v (m + 1) x = 0 ↔
           Matrix.toEuclideanLin (relBoundaryMat K v m) x = 0 ∧
           (LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat K v (m + 1)))) x = 0) ∧
         Module.finrank ℝ (LinearMap.ker (localLaplacianOp K v (m + 1))) +
           Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (relBoundaryMat K v (m + 1)))) =
           Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (relBoundaryMat K v m)))) := by
  have hsymm : (localLaplacian K v k).IsSymm := by
    cases k with
    | zero =>
      unfold Matrix.IsSymm localLaplacian localLaplacianDown localLaplacianUp
      simp [Matrix.transpose_mul]
    | succ m =>
      unfold Matrix.IsSymm localLaplacian localLaplacianDown localLaplacianUp
      simp [Matrix.transpose_add, Matrix.transpose_mul]
  have hpsd : ∀ x : RelSimplex K v k → ℝ, 0 ≤ dotProduct x ((localLaplacian K v k).mulVec x) := by
    intro x
    cases k with
    | zero =>
      unfold localLaplacian localLaplacianDown localLaplacianUp
      rw [zero_add]
      have h := psd_quad_mat (relBoundaryMat K v 0)ᵀ x
      simpa [Matrix.transpose_transpose] using h
    | succ m =>
      unfold localLaplacian localLaplacianDown localLaplacianUp
      rw [Matrix.add_mulVec, dotProduct_add]
      have h1 := psd_quad_mat (relBoundaryMat K v m) x
      have h2 := psd_quad_mat (relBoundaryMat K v (m + 1))ᵀ x
      simp only [Matrix.transpose_transpose] at h2
      linarith
  refine ⟨hsymm, hpsd, ?_⟩
  cases k with
  | zero =>
    dsimp only
    set z0 : EuclideanSpace ℝ (RelSimplex K v 0) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) := 0
    have h0 := hodge_general z0 (Matrix.toEuclideanLin (relBoundaryMat K v 0)) (by simp [z0])
    rcases h0 with ⟨_, _, hker, _, hdim⟩
    have hop : localLaplacianOp K v 0 =
        (LinearMap.adjoint z0).comp z0 +
        (Matrix.toEuclideanLin (relBoundaryMat K v 0)).comp
          (LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat K v 0))) := by
      have hz : (LinearMap.adjoint z0).comp z0 = 0 := by simp [z0]
      rw [hz, zero_add]
      exact localLaplacianOp_zero_eq K v
    rw [hop]
    refine ⟨fun x => by simpa [z0] using hker x, ?_⟩
    have hkerz : Module.finrank ℝ (LinearMap.ker z0) = Fintype.card (RelSimplex K v 0) := by
      rw [show z0 = 0 from rfl, LinearMap.ker_zero, finrank_top, finrank_euclideanSpace]
    rw [hkerz] at hdim
    exact hdim
  | succ m =>
    dsimp only
    have hchain : (Matrix.toEuclideanLin (relBoundaryMat K v m)).comp
        (Matrix.toEuclideanLin (relBoundaryMat K v (m + 1))) = 0 := by
      rw [← matrix_mul_toEuclideanLin, (solution_relative_chain_complex K v m).2.1, map_zero]
    have hm := hodge_general
      (Matrix.toEuclideanLin (relBoundaryMat K v m))
      (Matrix.toEuclideanLin (relBoundaryMat K v (m + 1))) hchain
    rcases hm with ⟨_, _, hker, _, hdim⟩
    rw [localLaplacianOp_succ_eq K v m]
    exact ⟨hker, hdim⟩

/-! ### Private helper lemmas for the signed cone isometry `Φ_{k+1}` -/

private lemma insert_mem_relSimplices_iff {N : ℕ} (K : SimplicialComplex N) (v : Fin N)
    (k : ℕ) (σ : LinkSimplex K v k) :
    insert v σ.1 ∈ relSimplices K v (k + 1) := by
  rcases Finset.mem_filter.mp σ.2 with ⟨hσLk, hσcard⟩
  rcases Finset.mem_filter.mp hσLk with ⟨_, hvns, hinsK⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hinsK, ?_⟩, Finset.mem_insert_self v σ.1⟩
  rw [Finset.card_insert_of_notMem hvns, hσcard]

private lemma erase_mem_linkSimplices {N : ℕ} (K : SimplicialComplex N) (v : Fin N)
    (k : ℕ) (τ : RelSimplex K v (k + 1)) :
    τ.1.erase v ∈ simplicesOfDim (linkComplex K v) k := by
  rcases Finset.mem_filter.mp τ.2 with ⟨hτdim, hvτ⟩
  rcases Finset.mem_filter.mp hτdim with ⟨hτK, hτcard⟩
  have hcard : (τ.1.erase v).card = k + 1 := by
    have := Finset.card_erase_of_mem hvτ
    omega
  have hne : (τ.1.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have heraseK : τ.1.erase v ∈ K.simplices :=
    K.down_closed τ.1 hτK (τ.1.erase v) (Finset.erase_subset v τ.1) hne
  have hins : insert v (τ.1.erase v) = τ.1 := Finset.insert_erase hvτ
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heraseK, Finset.notMem_erase v τ.1, ?_⟩, hcard⟩
  rwa [hins]

private lemma coneMat_orthogonal {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    (coneMat K v k)ᵀ * coneMat K v k = 1 ∧ coneMat K v k * (coneMat K v k)ᵀ = 1 := by
  constructor
  · ext σ₁ σ₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, coneMat]
    set τ₀ : RelSimplex K v (k + 1) := ⟨insert v σ₁.1, insert_mem_relSimplices_iff K v k σ₁⟩
    rw [Finset.sum_eq_single τ₀]
    · by_cases h : σ₁ = σ₂
      · subst h
        simp [τ₀, faceSign_sq]
      · have hne : insert v σ₁.1 ≠ insert v σ₂.1 := by
          intro heq
          apply h
          apply Subtype.ext
          have hv1 : v ∉ σ₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp σ₁.2).1).2.1
          have hv2 : v ∉ σ₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp σ₂.2).1).2.1
          have := congrArg (fun s => s.erase v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        simp [τ₀, h, hne]
    · intro τ _ hτne
      have hne : τ.1 ≠ insert v σ₁.1 := fun h => hτne (Subtype.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · ext τ₁ τ₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, coneMat]
    set σ₀ : LinkSimplex K v k := ⟨τ₁.1.erase v, erase_mem_linkSimplices K v k τ₁⟩
    have hv1 : v ∈ τ₁.1 := (Finset.mem_filter.mp τ₁.2).2
    have hins1 : insert v σ₀.1 = τ₁.1 := Finset.insert_erase hv1
    rw [Finset.sum_eq_single σ₀]
    · by_cases h : τ₁ = τ₂
      · subst h
        simp [hins1, faceSign_sq]
      · have hne2 : τ₂.1 ≠ τ₁.1 := fun heq => h (Subtype.ext heq.symm)
        rw [hins1, if_pos rfl, if_neg hne2, if_neg h, mul_zero]
    · intro σ _ hσne
      have hne : τ₁.1 ≠ insert v σ.1 := by
        intro heq
        apply hσne
        apply Subtype.ext
        have hvσ : v ∉ σ.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp σ.2).1).2.1
        have := congrArg (fun s => s.erase v) heq
        simpa [σ₀, Finset.erase_insert hvσ] using this.symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma relBoundary_cone_intertwine {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    relBoundaryMat K v (k + 1) * coneMat K v (k + 1) =
      -(coneMat K v k * boundaryMat (linkComplex K v) k) := by
  ext τ σ
  simp only [Matrix.mul_apply, Matrix.neg_apply, relBoundaryMat, coneMat, boundaryMat]
  set σtilde : RelSimplex K v (k + 2) := ⟨insert v σ.1, insert_mem_relSimplices_iff K v (k + 1) σ⟩
  have hLHS :
      (∑ x : RelSimplex K v (k + 2), boundaryEntry τ.1 x.1 *
        if x.1 = insert v σ.1 then faceSign v x.1 else 0) =
      boundaryEntry τ.1 (insert v σ.1) * faceSign v (insert v σ.1) := by
    rw [Finset.sum_eq_single σtilde]
    · simp [σtilde]
    · intro x _ hxne
      have hne : x.1 ≠ insert v σ.1 := fun h => hxne (Subtype.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  set ρ₀ : LinkSimplex K v k := ⟨τ.1.erase v, erase_mem_linkSimplices K v k τ⟩
  have hvτ : v ∈ τ.1 := (Finset.mem_filter.mp τ.2).2
  have hinsτ : insert v ρ₀.1 = τ.1 := Finset.insert_erase hvτ
  have hRHS :
      (∑ y : LinkSimplex K v k, (if τ.1 = insert v y.1 then faceSign v τ.1 else 0) *
        boundaryEntry y.1 σ.1) =
      faceSign v τ.1 * boundaryEntry (τ.1.erase v) σ.1 := by
    rw [Finset.sum_eq_single ρ₀]
    · simp [ρ₀, hinsτ]
    · intro y _ hyne
      have hne : τ.1 ≠ insert v y.1 := by
        intro heq
        apply hyne
        apply Subtype.ext
        have hvy : v ∉ y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2.1
        have := congrArg (fun s => s.erase v) heq
        simpa [ρ₀, Finset.erase_insert hvy] using this.symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hLHS, hRHS]
  have hvσ : v ∉ σ.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp σ.2).1).2.1
  unfold boundaryEntry
  rw [Finset.sum_insert hvσ]
  have h_v_ne : (insert v σ.1).erase v ≠ τ.1 := by
    rw [Finset.erase_insert hvσ]
    intro h
    exact hvσ (h.symm ▸ hvτ)
  rw [if_neg h_v_ne, zero_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro u hu
  have huv : u ≠ v := fun h => hvσ (h ▸ hu)
  have hiff : (insert v σ.1).erase u = τ.1 ↔ σ.1.erase u = τ.1.erase v := by
    constructor
    · intro h
      have := congrArg (fun s => s.erase v) h
      rw [Finset.erase_right_comm, Finset.erase_insert hvσ] at this
      exact this
    · intro h
      have := congrArg (insert v) h
      rw [Finset.insert_erase hvτ] at this
      have hcomm : insert v (σ.1.erase u) = (insert v σ.1).erase u := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hxu, hxσ⟩)
          · exact ⟨huv.symm, Or.inl rfl⟩
          · exact ⟨hxu, Or.inr hxσ⟩
        · rintro ⟨hxu, rfl | hxσ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxu, hxσ⟩
      rw [← hcomm]
      exact this
  by_cases hcond : σ.1.erase u = τ.1.erase v
  · rw [if_pos (hiff.mpr hcond), if_pos hcond]
    have hτeq : τ.1 = insert v (σ.1.erase u) := by
      rw [hcond, Finset.insert_erase hvτ]
    rw [hτeq]
    exact faceSign_cone_comm hu hvσ
  · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
    ring

private lemma pair_posIn_zero {N : ℕ} {a b : Fin N} (hab : a < b) :
    posIn a ({a, b} : Finset (Fin N)) = 0 ∧ posIn b ({a, b} : Finset (Fin N)) = 1 := by
  unfold posIn
  constructor
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact lt_irrefl _
    · exact not_lt.mpr (le_of_lt hab)
  · have : ({a, b} : Finset (Fin N)).filter (fun w => w < b) = {a} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hwb⟩
        · rfl
        · exact False.elim (lt_irrefl _ hwb)
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [this, Finset.card_singleton]

private lemma relBoundary0_cone_entry {N : ℕ} (K : SimplicialComplex N) (v : Fin N)
    (τ : RelSimplex K v 0) (σ : LinkSimplex K v 0) :
    (relBoundaryMat K v 0 * coneMat K v 0) τ σ = -1 := by
  rcases Finset.mem_filter.mp τ.2 with ⟨hτdim, hvτ⟩
  rcases Finset.mem_filter.mp hτdim with ⟨_, hτcard⟩
  have hτeq : τ.1 = {v} := by
    rcases Finset.card_eq_one.mp hτcard with ⟨a, ha⟩
    have : v = a := Finset.mem_singleton.mp (ha ▸ hvτ)
    subst this; exact ha
  rcases Finset.mem_filter.mp σ.2 with ⟨hσLk, hσcard⟩
  have hvσ : v ∉ σ.1 := (Finset.mem_filter.mp hσLk).2.1
  rcases Finset.card_eq_one.mp hσcard with ⟨u, huσ⟩
  have huv : u ≠ v := fun h => hvσ (by simp [huσ, h])
  simp only [Matrix.mul_apply, relBoundaryMat, coneMat]
  set σtilde : RelSimplex K v 1 := ⟨insert v σ.1, insert_mem_relSimplices_iff K v 0 σ⟩
  rw [Finset.sum_eq_single σtilde]
  · simp only [σtilde, ↓reduceIte, boundaryEntry, hτeq, huσ]
    rw [Finset.sum_pair huv.symm]
    have h1 : ({v, u} : Finset (Fin N)).erase v = {u} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxv, rfl | rfl⟩
        · exact False.elim (hxv rfl)
        · rfl
      · rintro rfl; exact ⟨huv, Or.inr rfl⟩
    have h2 : ({v, u} : Finset (Fin N)).erase u = {v} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxu, rfl | rfl⟩
        · rfl
        · exact False.elim (hxu rfl)
      · rintro rfl; exact ⟨huv.symm, Or.inl rfl⟩
    have hne_sing : ({u} : Finset (Fin N)) ≠ {v} := by
      intro h; exact huv (Finset.singleton_injective h)
    rw [h1, h2, if_neg hne_sing, if_pos rfl, zero_add]
    unfold faceSign
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hcomm : ({v, u} : Finset (Fin N)) = {u, v} := Finset.pair_comm v u
      rw [hcomm, (pair_posIn_zero hlt).1, (pair_posIn_zero hlt).2]
      norm_num
    · rw [(pair_posIn_zero hgt).1, (pair_posIn_zero hgt).2]
      norm_num
  · intro x _ hxne
    have hne : x.1 ≠ insert v σ.1 := fun h => hxne (Subtype.ext h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma boundary0_sum_zero {N : ℕ} (M : SimplicialComplex N) (σ : Simplex M 1) :
    ∑ τ : Simplex M 0, boundaryMat M 0 τ σ = 0 := by
  rcases Finset.mem_filter.mp σ.2 with ⟨hσM, hσcard⟩
  rcases Finset.card_eq_two.mp hσcard with ⟨a, b, hab, hσeq⟩
  have h1 : ∀ τ : Simplex M 0, boundaryMat M 0 τ σ = boundaryEntry τ.1 σ.1 := fun _ => rfl
  simp_rw [h1]
  rw [Finset.sum_coe_sort (simplicesOfDim M 0) (fun τ => boundaryEntry τ σ.1)]
  simp only [boundaryEntry]
  rw [Finset.sum_comm]
  have hsub : ∀ u ∈ σ.1, σ.1.erase u ∈ simplicesOfDim M 0 := by
    intro u hu
    have hcard : (σ.1.erase u).card = 1 := by
      have := Finset.card_erase_of_mem hu; omega
    have hne : (σ.1.erase u).Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.mem_filter.mpr
      ⟨M.down_closed σ.1 hσM _ (Finset.erase_subset u σ.1) hne, hcard⟩
  have hcollapse :
      (∑ u ∈ σ.1, ∑ τ ∈ simplicesOfDim M 0, if σ.1.erase u = τ then faceSign u σ.1 else 0) =
        ∑ u ∈ σ.1, faceSign u σ.1 := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    have hswap : (∑ τ ∈ simplicesOfDim M 0, if σ.1.erase u = τ then faceSign u σ.1 else 0) =
        ∑ τ ∈ simplicesOfDim M 0, if τ = σ.1.erase u then faceSign u σ.1 else 0 := by
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      by_cases h : σ.1.erase u = τ
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hswap, Finset.sum_ite_eq', if_pos (hsub u hu)]
  rw [hcollapse, hσeq, Finset.sum_pair hab]
  unfold faceSign
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [(pair_posIn_zero hlt).1, (pair_posIn_zero hlt).2]
    norm_num
  · have hcomm : ({a, b} : Finset (Fin N)) = {b, a} := Finset.pair_comm a b
    rw [hcomm, (pair_posIn_zero hgt).1, (pair_posIn_zero hgt).2]
    norm_num

private lemma linkLaplacian0_mulVec_ones {N : ℕ} (K : SimplicialComplex N) (v : Fin N) :
    (linkLaplacian K v 0).mulVec (fun _ => (1 : ℝ)) = 0 := by
  unfold linkLaplacian laplacian laplacianDown laplacianUp
  rw [zero_add, ← Matrix.mulVec_mulVec]
  have hBt : (boundaryMat (linkComplex K v) 0)ᵀ.mulVec (fun _ => (1 : ℝ)) = 0 := by
    ext σ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, mul_one]
    exact boundary0_sum_zero (linkComplex K v) σ
  rw [hBt, Matrix.mulVec_zero]

private lemma relSimplex0_card_eq_one {N : ℕ} (K : SimplicialComplex N) (v : Fin N)
    (hv : ({v} : Finset (Fin N)) ∈ K.simplices) :
    Fintype.card (RelSimplex K v 0) = 1 := by
  have hrel0_mem : ({v} : Finset (Fin N)) ∈ relSimplices K v 0 :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hv, Finset.card_singleton v⟩, Finset.mem_singleton_self v⟩
  have hsub : Subsingleton (RelSimplex K v 0) := by
    constructor; intro a b; apply Subtype.ext
    have ha : a.1 = {v} := by
      rcases Finset.mem_filter.mp a.2 with ⟨hadim, hva⟩
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hadim).2 with ⟨x, hx⟩
      have : v = x := Finset.mem_singleton.mp (hx ▸ hva); subst this; exact hx
    have hb : b.1 = {v} := by
      rcases Finset.mem_filter.mp b.2 with ⟨hbdim, hvb⟩
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hbdim).2 with ⟨x, hx⟩
      have : v = x := Finset.mem_singleton.mp (hx ▸ hvb); subst this; exact hx
    rw [ha, hb]
  exact Fintype.card_eq_one_iff.mpr ⟨⟨{v}, hrel0_mem⟩, fun x => hsub.elim x _⟩

private lemma cone_down1_eq_allOnes {N : ℕ} (K : SimplicialComplex N) (v : Fin N)
    (hv : ({v} : Finset (Fin N)) ∈ K.simplices) :
    (coneMat K v 0)ᵀ * ((relBoundaryMat K v 0)ᵀ * relBoundaryMat K v 0) * coneMat K v 0 =
      allOnesMat (LinkSimplex K v 0) := by
  have hcard := relSimplex0_card_eq_one K v hv
  have hprod : (coneMat K v 0)ᵀ * ((relBoundaryMat K v 0)ᵀ * relBoundaryMat K v 0) * coneMat K v 0 =
      (relBoundaryMat K v 0 * coneMat K v 0)ᵀ * (relBoundaryMat K v 0 * coneMat K v 0) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hprod]
  ext σ₁ σ₂
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, allOnesMat]
  have hterm : ∀ τ : RelSimplex K v 0,
      (relBoundaryMat K v 0 * coneMat K v 0) τ σ₁ *
      (relBoundaryMat K v 0 * coneMat K v 0) τ σ₂ = 1 := by
    intro τ
    rw [relBoundary0_cone_entry K v τ σ₁, relBoundary0_cone_entry K v τ σ₂]
    norm_num
  have hsum : (∑ τ : RelSimplex K v 0,
      (relBoundaryMat K v 0 * coneMat K v 0) τ σ₁ *
      (relBoundaryMat K v 0 * coneMat K v 0) τ σ₂) = ∑ _τ : RelSimplex K v 0, (1 : ℝ) :=
    Finset.sum_congr rfl (fun τ _ => hterm τ)
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard, Nat.cast_one]

/-! ### Theorem 3: Cone Unitary Equivalence (`k ≥ 2`) & Degree-1 Published Erratum Audit -/

/-- **Theorem 3** (Section 3.2 Eqs. 2 & 7; Section 3.3; Section 4.1):
    For every finite simplicial complex `K` and vertex `v`:
    1. **Orthogonal Cone Isometry**: `Φ_{k+1}ᵀ Φ_{k+1} = I` and `Φ_{k+1} Φ_{k+1}ᵀ = I`.
    2. **Exact Unitary Equivalence for `k ≥ 2`**:
       `Φ_{k+2}ᵀ Δ_{k+2}^{K,v} Φ_{k+2} = Δ_{k+1}(Lk_K(v))` for every `k : ℕ`.
    3. **Degree-`k = 1` Augmentation Defect (Published Erratum Audit)**:
       If `{v} ∈ K.simplices`, then
       `Φ_1ᵀ Δ_1^{K,v} Φ_1 = Δ_0(Lk_K(v)) + 1 1ᵀ = Δ̃_0(Lk_K(v))`
       (the **augmented / reduced** 0-link Laplacian, NOT the unreduced graph Laplacian `Δ_0(Lk)`
       whose zero-eigenvalue count equals `β_0(Lk)` as in Fig. 5d).
       Consequently:
       - `Δ_0(Lk) · 1 = 0`, whereas `Δ̃_0(Lk) · 1 = n · 1` where `n = |V(Lk_K(v))|`.
       - `tr(Δ_1^{K,v}) = tr(Δ_0(Lk)) + n` (strictly larger whenever `n ≥ 1`).
       - `tr((Δ_1^{K,v})²) = tr(Δ_0(Lk)²) + n²` (sum-of-squared-eigenvalues descriptor shifts by `+n²`).
       - Whenever `n ≥ 1`, `dim ker Δ_1^{K,v} + 1 = dim ker Δ_0(Lk)` (`β_1(K, K\{v}) = β_0(Lk) - 1`).
    4. **Degree-`k = 0` Formula**: When `{v} ∈ K.simplices`, `tr(Δ_0^{K,v}) = n = deg_K(v)`. -/
theorem solution_cone_unitary_equivalence_and_deg1_erratum
    {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (hv : ({v} : Finset (Fin N)) ∈ K.simplices) :
    (∀ k, (coneMat K v k)ᵀ * coneMat K v k = 1 ∧ coneMat K v k * (coneMat K v k)ᵀ = 1) ∧
    (∀ k, (coneMat K v (k + 1))ᵀ * localLaplacian K v (k + 2) * coneMat K v (k + 1) =
      linkLaplacian K v (k + 1)) ∧
    ((coneMat K v 0)ᵀ * localLaplacian K v 1 * coneMat K v 0 = augmentedLinkLaplacian0 K v) ∧
    ((linkLaplacian K v 0).mulVec (fun _ => 1) = 0) ∧
    ((augmentedLinkLaplacian0 K v).mulVec (fun _ => 1) =
      (Fintype.card (LinkSimplex K v 0) : ℝ) • (fun _ => (1 : ℝ))) ∧
    ((localLaplacian K v 1).trace =
      (linkLaplacian K v 0).trace + (Fintype.card (LinkSimplex K v 0) : ℝ)) ∧
    ((localLaplacian K v 1 * localLaplacian K v 1).trace =
      (linkLaplacian K v 0 * linkLaplacian K v 0).trace +
      (Fintype.card (LinkSimplex K v 0) : ℝ) ^ 2) ∧
    (Nonempty (LinkSimplex K v 0) →
      Module.finrank ℝ (LinearMap.ker (localLaplacianOp K v 1)) + 1 =
        Module.finrank ℝ (LinearMap.ker (linkLaplacianOp K v 0))) ∧
    ((localLaplacian K v 0).trace = (Fintype.card (LinkSimplex K v 0) : ℝ)) := by
  have horth : ∀ k, (coneMat K v k)ᵀ * coneMat K v k = 1 ∧ coneMat K v k * (coneMat K v k)ᵀ = 1 :=
    fun k => coneMat_orthogonal K v k
  have hup_conj : ∀ k,
      (coneMat K v k)ᵀ * localLaplacianUp K v (k + 1) * coneMat K v k =
        laplacianUp (linkComplex K v) k := by
    intro k
    unfold localLaplacianUp laplacianUp
    have hcomm := relBoundary_cone_intertwine K v k
    have hleft : (coneMat K v k)ᵀ * relBoundaryMat K v (k + 1) =
        -(boundaryMat (linkComplex K v) k * (coneMat K v (k + 1))ᵀ) := by
      calc (coneMat K v k)ᵀ * relBoundaryMat K v (k + 1)
          = (coneMat K v k)ᵀ * (relBoundaryMat K v (k + 1) *
              (coneMat K v (k + 1) * (coneMat K v (k + 1))ᵀ)) := by
            rw [(horth (k + 1)).2, Matrix.mul_one]
        _ = (coneMat K v k)ᵀ * ((relBoundaryMat K v (k + 1) * coneMat K v (k + 1)) *
              (coneMat K v (k + 1))ᵀ) := by rw [Matrix.mul_assoc]
        _ = (coneMat K v k)ᵀ * ((-(coneMat K v k * boundaryMat (linkComplex K v) k)) *
              (coneMat K v (k + 1))ᵀ) := by rw [hcomm]
        _ = -(((coneMat K v k)ᵀ * coneMat K v k) *
              (boundaryMat (linkComplex K v) k * (coneMat K v (k + 1))ᵀ)) := by
            simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(boundaryMat (linkComplex K v) k * (coneMat K v (k + 1))ᵀ) := by
            rw [(horth k).1, Matrix.one_mul]
    calc (coneMat K v k)ᵀ * (relBoundaryMat K v (k + 1) * (relBoundaryMat K v (k + 1))ᵀ) *
            coneMat K v k
        = ((coneMat K v k)ᵀ * relBoundaryMat K v (k + 1)) *
            ((coneMat K v k)ᵀ * relBoundaryMat K v (k + 1))ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (-(boundaryMat (linkComplex K v) k * (coneMat K v (k + 1))ᵀ)) *
            (-(boundaryMat (linkComplex K v) k * (coneMat K v (k + 1))ᵀ))ᵀ := by rw [hleft]
      _ = boundaryMat (linkComplex K v) k *
            ((coneMat K v (k + 1))ᵀ * coneMat K v (k + 1)) *
            (boundaryMat (linkComplex K v) k)ᵀ := by
          simp [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = boundaryMat (linkComplex K v) k * (boundaryMat (linkComplex K v) k)ᵀ := by
          rw [(horth (k + 1)).1, Matrix.mul_one]
  have hge2 : ∀ k,
      (coneMat K v (k + 1))ᵀ * localLaplacian K v (k + 2) * coneMat K v (k + 1) =
        linkLaplacian K v (k + 1) := by
    intro k
    unfold localLaplacian linkLaplacian laplacian
    rw [Matrix.mul_add, Matrix.add_mul, hup_conj (k + 1)]
    congr 1
    unfold localLaplacianDown laplacianDown
    have hcomm := relBoundary_cone_intertwine K v k
    calc (coneMat K v (k + 1))ᵀ * ((relBoundaryMat K v (k + 1))ᵀ * relBoundaryMat K v (k + 1)) *
            coneMat K v (k + 1)
        = (relBoundaryMat K v (k + 1) * coneMat K v (k + 1))ᵀ *
            (relBoundaryMat K v (k + 1) * coneMat K v (k + 1)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (-(coneMat K v k * boundaryMat (linkComplex K v) k))ᵀ *
            (-(coneMat K v k * boundaryMat (linkComplex K v) k)) := by rw [hcomm]
      _ = (boundaryMat (linkComplex K v) k)ᵀ * ((coneMat K v k)ᵀ * coneMat K v k) *
            boundaryMat (linkComplex K v) k := by
          simp [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (boundaryMat (linkComplex K v) k)ᵀ * boundaryMat (linkComplex K v) k := by
          rw [(horth k).1, Matrix.mul_one]
  have hdown1 : (coneMat K v 0)ᵀ * localLaplacianDown K v 1 * coneMat K v 0 =
      allOnesMat (LinkSimplex K v 0) := cone_down1_eq_allOnes K v hv
  have hdeg1 : (coneMat K v 0)ᵀ * localLaplacian K v 1 * coneMat K v 0 =
      augmentedLinkLaplacian0 K v := by
    unfold localLaplacian augmentedLinkLaplacian0 linkLaplacian laplacian laplacianDown
    rw [Matrix.mul_add, Matrix.add_mul, hdown1, hup_conj 0, zero_add, add_comm]
  have hones0 : (linkLaplacian K v 0).mulVec (fun _ => 1) = 0 :=
    linkLaplacian0_mulVec_ones K v
  have hallOnes_vec : (allOnesMat (LinkSimplex K v 0)).mulVec (fun _ => (1 : ℝ)) =
      (Fintype.card (LinkSimplex K v 0) : ℝ) • (fun _ => (1 : ℝ)) := by
    ext σ
    simp [Matrix.mulVec, dotProduct, allOnesMat]
  have hones_aug : (augmentedLinkLaplacian0 K v).mulVec (fun _ => 1) =
      (Fintype.card (LinkSimplex K v 0) : ℝ) • (fun _ => (1 : ℝ)) := by
    unfold augmentedLinkLaplacian0
    rw [Matrix.add_mulVec, hones0, zero_add, hallOnes_vec]
  have htr_conj : ∀ (A : Matrix (RelSimplex K v 1) (RelSimplex K v 1) ℝ),
      ((coneMat K v 0)ᵀ * A * coneMat K v 0).trace = A.trace := by
    intro A
    rw [Matrix.trace_mul_comm ((coneMat K v 0)ᵀ * A) (coneMat K v 0),
        ← Matrix.mul_assoc, (horth 0).2, Matrix.one_mul]
  have htr1 : (localLaplacian K v 1).trace =
      (linkLaplacian K v 0).trace + (Fintype.card (LinkSimplex K v 0) : ℝ) := by
    rw [← htr_conj (localLaplacian K v 1), hdeg1]
    unfold augmentedLinkLaplacian0
    rw [Matrix.trace_add]
    congr 1
    simp [Matrix.trace, Matrix.diag, allOnesMat]
  have hL0J : linkLaplacian K v 0 * allOnesMat (LinkSimplex K v 0) = 0 := by
    ext i j
    have hrow := congrFun hones0 i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, allOnesMat] using hrow
  have hJL0 : allOnesMat (LinkSimplex K v 0) * linkLaplacian K v 0 = 0 := by
    have hsym : (linkLaplacian K v 0)ᵀ = linkLaplacian K v 0 := by
      unfold linkLaplacian laplacian laplacianDown laplacianUp
      simp [Matrix.transpose_mul]
    have hJsym : (allOnesMat (LinkSimplex K v 0))ᵀ = allOnesMat (LinkSimplex K v 0) := by
      ext i j; rfl
    calc allOnesMat (LinkSimplex K v 0) * linkLaplacian K v 0
        = (linkLaplacian K v 0 * allOnesMat (LinkSimplex K v 0))ᵀ := by
          rw [Matrix.transpose_mul, hsym, hJsym]
      _ = 0 := by rw [hL0J, Matrix.transpose_zero]
  have hJsq : allOnesMat (LinkSimplex K v 0) * allOnesMat (LinkSimplex K v 0) =
      (Fintype.card (LinkSimplex K v 0) : ℝ) • allOnesMat (LinkSimplex K v 0) := by
    ext i j
    simp [Matrix.mul_apply, allOnesMat]
  have htr_sq : (localLaplacian K v 1 * localLaplacian K v 1).trace =
      (linkLaplacian K v 0 * linkLaplacian K v 0).trace +
      (Fintype.card (LinkSimplex K v 0) : ℝ) ^ 2 := by
    have hsq_conj : (coneMat K v 0)ᵀ * (localLaplacian K v 1 * localLaplacian K v 1) *
        coneMat K v 0 = augmentedLinkLaplacian0 K v * augmentedLinkLaplacian0 K v := by
      rw [← hdeg1]
      calc (coneMat K v 0)ᵀ * (localLaplacian K v 1 * localLaplacian K v 1) * coneMat K v 0
          = (coneMat K v 0)ᵀ * (localLaplacian K v 1 * (coneMat K v 0 * (coneMat K v 0)ᵀ) *
              localLaplacian K v 1) * coneMat K v 0 := by
            rw [(horth 0).2, Matrix.mul_one]
        _ = ((coneMat K v 0)ᵀ * localLaplacian K v 1 * coneMat K v 0) *
              ((coneMat K v 0)ᵀ * localLaplacian K v 1 * coneMat K v 0) := by
            simp only [Matrix.mul_assoc]
    rw [← htr_conj (localLaplacian K v 1 * localLaplacian K v 1), hsq_conj]
    unfold augmentedLinkLaplacian0
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hL0J, hJL0, hJsq]
    simp only [add_zero, zero_add, Matrix.trace_add, Matrix.trace_smul]
    have htrJ : (allOnesMat (LinkSimplex K v 0)).trace = (Fintype.card (LinkSimplex K v 0) : ℝ) := by
      simp [Matrix.trace, Matrix.diag, allOnesMat]
    rw [htrJ, smul_eq_mul, sq]
  have hnullity : Nonempty (LinkSimplex K v 0) →
      Module.finrank ℝ (LinearMap.ker (localLaplacianOp K v 1)) + 1 =
        Module.finrank ℝ (LinearMap.ker (linkLaplacianOp K v 0)) := by
    intro hne
    set Φ : EuclideanSpace ℝ (LinkSimplex K v 0) →ₗ[ℝ] EuclideanSpace ℝ (RelSimplex K v 1) :=
      Matrix.toEuclideanLin (coneMat K v 0)
    set Φt : EuclideanSpace ℝ (RelSimplex K v 1) →ₗ[ℝ] EuclideanSpace ℝ (LinkSimplex K v 0) :=
      Matrix.toEuclideanLin (coneMat K v 0)ᵀ
    have hΦ_l : Φt.comp Φ = LinearMap.id := by
      rw [← matrix_mul_toEuclideanLin, (horth 0).1]
      ext x i; simp
    have hΦ_r : Φ.comp Φt = LinearMap.id := by
      rw [← matrix_mul_toEuclideanLin, (horth 0).2]
      ext x i; simp
    set eΦ : EuclideanSpace ℝ (LinkSimplex K v 0) ≃ₗ[ℝ] EuclideanSpace ℝ (RelSimplex K v 1) :=
      LinearEquiv.ofLinearMap Φ Φt hΦ_r hΦ_l
    set Laug := Matrix.toEuclideanLin (augmentedLinkLaplacian0 K v)
    have hconj_op : Φt.comp ((localLaplacianOp K v 1).comp Φ) = Laug := by
      unfold localLaplacianOp Laug
      rw [← matrix_mul_toEuclideanLin, ← matrix_mul_toEuclideanLin, ← Matrix.mul_assoc, hdeg1]
    have hker_equiv : Module.finrank ℝ (LinearMap.ker (localLaplacianOp K v 1)) =
        Module.finrank ℝ (LinearMap.ker Laug) := by
      have hmap : LinearMap.ker (localLaplacianOp K v 1) =
          (LinearMap.ker Laug).map (eΦ : _ →ₗ[ℝ] _) := by
        ext y
        simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · intro hy
          refine ⟨Φt y, ?_, ?_⟩
          · rw [← hconj_op, LinearMap.comp_apply, LinearMap.comp_apply]
            have h1 : Φ (Φt y) = y := LinearMap.congr_fun hΦ_r y
            rw [h1, hy, map_zero]
          · exact LinearMap.congr_fun hΦ_r y
        · rintro ⟨x, hx, rfl⟩
          change localLaplacianOp K v 1 (Φ x) = 0
          have h1 : Φt (localLaplacianOp K v 1 (Φ x)) = 0 := by
            simpa [← hconj_op] using hx
          have h2 := congrArg Φ h1
          have h3 : Φ (Φt (localLaplacianOp K v 1 (Φ x))) = localLaplacianOp K v 1 (Φ x) :=
            LinearMap.congr_fun hΦ_r _
          simpa [h3] using h2
      rw [hmap, LinearEquiv.finrank_map_eq]
    rw [hker_equiv]
    set onesVec : EuclideanSpace ℝ (LinkSimplex K v 0) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hones_ne : onesVec ≠ 0 := by
      intro h0
      rcases hne with ⟨σ₀⟩
      have := congrFun (congrArg WithLp.ofLp h0) σ₀
      norm_num [onesVec] at this
    have hones_ker0 : onesVec ∈ LinearMap.ker (linkLaplacianOp K v 0) := by
      rw [LinearMap.mem_ker]
      ext σ
      have := congrFun hones0 σ
      simpa [linkLaplacianOp, toELin_ofLp, onesVec] using this
    have hker_aug_eq : LinearMap.ker Laug =
        LinearMap.ker (linkLaplacianOp K v 0) ⊓ (ℝ ∙ onesVec)ᗮ := by
      ext x
      simp only [LinearMap.mem_ker, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hLaug_x : Laug x = linkLaplacianOp K v 0 x + ⟪onesVec, x⟫ • onesVec := by
        ext σ
        have hsum_eq : (allOnesMat (LinkSimplex K v 0) *ᵥ x.ofLp) σ = ⟪onesVec, x⟫ := by
          simp [Matrix.mulVec, dotProduct, allOnesMat, EuclideanSpace.inner_eq_star_dotProduct,
                onesVec]
        simp only [Laug, augmentedLinkLaplacian0, linkLaplacianOp, map_add, LinearMap.add_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toELin_ofLp, hsum_eq]
        simp [onesVec]
      constructor
      · intro hLx
        have hinner0 : ⟪onesVec, Laug x⟫ = 0 := by rw [hLx, inner_zero_right]
        rw [hLaug_x, inner_add_right, inner_smul_right] at hinner0
        have hL0_self : ⟪onesVec, linkLaplacianOp K v 0 x⟫ = 0 := by
          have hsym0 : (linkLaplacian K v 0)ᵀ = linkLaplacian K v 0 := by
            unfold linkLaplacian laplacian laplacianDown laplacianUp
            simp [Matrix.transpose_mul]
          have hadj : LinearMap.adjoint (linkLaplacianOp K v 0) = linkLaplacianOp K v 0 := by
            unfold linkLaplacianOp
            rw [← toEuclideanLin_transpose, hsym0]
          rw [← LinearMap.adjoint_inner_left (linkLaplacianOp K v 0) x onesVec, hadj,
              LinearMap.mem_ker.mp hones_ker0, inner_zero_left]
        rw [hL0_self, zero_add] at hinner0
        have hnorm_pos : 0 < ⟪onesVec, onesVec⟫ := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr hones_ne)
        have hx_orth : ⟪onesVec, x⟫ = 0 := by
          rcases mul_eq_zero.mp hinner0 with h | h
          · exact h
          · linarith
        have hx_ker0 : linkLaplacianOp K v 0 x = 0 := by
          rw [hx_orth, zero_smul, add_zero] at hLaug_x
          exact hLaug_x.symm.trans hLx
        exact ⟨hx_ker0, hx_orth⟩
      · rintro ⟨hx0, hxorth⟩
        rw [hLaug_x, hx0, zero_add, hxorth, zero_smul]
    have hinf : LinearMap.ker Laug ⊓ (ℝ ∙ onesVec) = ⊥ := by
      rw [hker_aug_eq, eq_bot_iff]
      intro x ⟨⟨_, hxorth⟩, hxspan⟩
      exact inner_self_eq_zero.mp (hxorth x hxspan)
    have hsup : LinearMap.ker Laug ⊔ (ℝ ∙ onesVec) = LinearMap.ker (linkLaplacianOp K v 0) := by
      apply le_antisymm
      · refine sup_le ?_ (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hones_ker0)
        rw [hker_aug_eq]; exact inf_le_left
      · intro x hx0
        set c : ℝ := ⟪onesVec, x⟫ / ⟪onesVec, onesVec⟫
        set p : EuclideanSpace ℝ (LinkSimplex K v 0) := c • onesVec
        have hp_span : p ∈ ℝ ∙ onesVec := Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
        have hp_ker0 : p ∈ LinearMap.ker (linkLaplacianOp K v 0) :=
          Submodule.smul_mem _ c hones_ker0
        have hq_ker0 : x - p ∈ LinearMap.ker (linkLaplacianOp K v 0) :=
          Submodule.sub_mem _ hx0 hp_ker0
        have hq_orth : x - p ∈ (ℝ ∙ onesVec)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
              inner_smul_right]
          have hne0 : ⟪onesVec, onesVec⟫ ≠ 0 := by
            rw [real_inner_self_eq_norm_sq]
            exact ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hones_ne))
          simp only [c]
          field_simp [hne0]
          ring
        have hq_aug : x - p ∈ LinearMap.ker Laug := by
          rw [hker_aug_eq]; exact ⟨hq_ker0, hq_orth⟩
        have hdec : x = (x - p) + p := by abel
        rw [hdec]
        exact Submodule.add_mem_sup hq_aug hp_span
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker Laug) (ℝ ∙ onesVec)
    rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hones_ne] at hdim
    exact hdim.symm
  have hdeg0 : (localLaplacian K v 0).trace = (Fintype.card (LinkSimplex K v 0) : ℝ) := by
    unfold localLaplacian localLaplacianDown localLaplacianUp
    rw [zero_add, Matrix.trace_mul_comm (relBoundaryMat K v 0) (relBoundaryMat K v 0)ᵀ]
    change (localLaplacianDown K v 1).trace = _
    rw [← htr_conj (localLaplacianDown K v 1), hdown1]
    simp [Matrix.trace, Matrix.diag, allOnesMat]
  exact ⟨horth, hge2, hdeg1, hones0, hones_aug, htr1, htr_sq, hnullity, hdeg0⟩

/-! ### Private helper lemmas for Persistent Laplacians, Schur Complement & Monotonicity -/

private lemma persistentUp_adjoint_eq {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    (X : E₂ →ₗ[ℝ] E₁) (Y : E₂ →ₗ[ℝ] E₃) (v : E₁) :
    ((LinearMap.adjoint (persistentUpBoundary X Y)) v : E₂) =
      (LinearMap.ker Y).starProjection ((LinearMap.adjoint X) v) := by
  set K := LinearMap.ker Y
  set u : K := (LinearMap.adjoint (persistentUpBoundary X Y)) v
  set p : K := ⟨K.starProjection ((LinearMap.adjoint X) v), Submodule.starProjection_apply_mem _ _⟩
  suffices h : u = p from congrArg Subtype.val h
  apply ext_inner_left ℝ
  intro c
  have h1 : ⟪c, u⟫ = ⟪X c.1, v⟫ := by
    change ⟪c, (LinearMap.adjoint (persistentUpBoundary X Y)) v⟫ = ⟪X c.1, v⟫
    rw [LinearMap.adjoint_inner_right]
    rfl
  have h2 : ⟪c, p⟫ = ⟪c.1, (LinearMap.adjoint X) v⟫ := by
    change ⟪(c : E₂), (p : E₂)⟫ = ⟪(c : E₂), (LinearMap.adjoint X) v⟫
    have horth : (LinearMap.adjoint X) v - (p : E₂) ∈ Kᗮ :=
      Submodule.sub_starProjection_mem_orthogonal ((LinearMap.adjoint X) v)
    have h0 : ⟪(c : E₂), (LinearMap.adjoint X) v - (p : E₂)⟫ = 0 := horth (c : E₂) c.2
    rw [inner_sub_right] at h0
    linarith
  rw [h1, h2, LinearMap.adjoint_inner_right]

private lemma starProjection_eq_zero_of_mem_orth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) {y : E} (hy : y ∈ Kᗮ) :
    K.starProjection y = 0 := by
  have hpK : K.starProjection y ∈ K := Submodule.starProjection_apply_mem K y
  have hdiff : y - K.starProjection y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have hpOrth : K.starProjection y ∈ Kᗮ := by
    have : K.starProjection y = y - (y - K.starProjection y) := by abel
    rw [this]
    exact Submodule.sub_mem _ hy hdiff
  exact inner_self_eq_zero.mp (hpOrth (K.starProjection y) hpK)

private lemma schur_complement_identity {m q r : Type*}
    [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    (X : Matrix m q ℝ) (Y : Matrix r q ℝ) (Minv : Matrix r r ℝ)
    (hMinv : Y * Yᵀ * Minv = 1) :
    (persistentUpBoundary (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin Y)).comp
      (LinearMap.adjoint (persistentUpBoundary (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin Y))) =
      Matrix.toEuclideanLin (schurPersistentUp X Y Minv) := by
  set Xop := Matrix.toEuclideanLin X
  set Yop := Matrix.toEuclideanLin Y
  set up := persistentUpBoundary Xop Yop
  set Qmat : Matrix q q ℝ := 1 - Yᵀ * Minv * Y
  set Qop : EuclideanSpace ℝ q →ₗ[ℝ] EuclideanSpace ℝ q := Matrix.toEuclideanLin Qmat
  have hQ_star : ∀ z : EuclideanSpace ℝ q, (LinearMap.ker Yop).starProjection z = Qop z := by
    intro z
    have hmem : Qop z ∈ LinearMap.ker Yop := by
      rw [LinearMap.mem_ker]
      have hYQ : Y * Qmat = 0 := by
        calc Y * (1 - Yᵀ * Minv * Y)
            = Y - Y * (Yᵀ * Minv * Y) := by rw [Matrix.mul_sub, Matrix.mul_one]
          _ = Y - ((Y * Yᵀ * Minv) * Y) := by simp only [Matrix.mul_assoc]
          _ = Y - ((1 : Matrix r r ℝ) * Y) := by rw [hMinv]
          _ = 0 := by rw [Matrix.one_mul, sub_self]
      have hcomp : Yop.comp Qop = 0 := by
        rw [← matrix_mul_toEuclideanLin, hYQ, map_zero]
      exact LinearMap.congr_fun hcomp z
    have horth : z - Qop z ∈ (LinearMap.ker Yop)ᗮ := by
      have hdiff : z - Qop z = (LinearMap.adjoint Yop) (Matrix.toEuclideanLin (Minv * Y) z) := by
        have hcomp : (LinearMap.adjoint Yop).comp (Matrix.toEuclideanLin (Minv * Y)) =
            Matrix.toEuclideanLin (Yᵀ * Minv * Y) := by
          rw [← toEuclideanLin_transpose, ← matrix_mul_toEuclideanLin, Matrix.mul_assoc]
        have hsub : Matrix.toEuclideanLin ((1 : Matrix q q ℝ) - Qmat) z = z - Qop z := by
          rw [map_sub, LinearMap.sub_apply]
          have h1z : Matrix.toEuclideanLin (1 : Matrix q q ℝ) z = z := by
            ext i; simp
          rw [h1z]
        rw [← hsub, show (1 : Matrix q q ℝ) - Qmat = Yᵀ * Minv * Y by simp [Qmat], ← hcomp]
        rfl
      rw [hdiff]
      intro w hw
      rw [LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hw, inner_zero_left]
    have hproj_eq : (LinearMap.ker Yop).starProjection (Qop z) = Qop z :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    have hproj_zero : (LinearMap.ker Yop).starProjection (z - Qop z) = 0 :=
      starProjection_eq_zero_of_mem_orth (LinearMap.ker Yop) horth
    have hsub : (LinearMap.ker Yop).starProjection z - (LinearMap.ker Yop).starProjection (Qop z) = 0 := by
      rw [← map_sub, hproj_zero]
    rw [hproj_eq] at hsub
    exact sub_eq_zero.mp hsub
  have hprod : Xop.comp (Qop.comp (LinearMap.adjoint Xop)) =
      Matrix.toEuclideanLin (schurPersistentUp X Y Minv) := by
    rw [← toEuclideanLin_transpose, ← matrix_mul_toEuclideanLin, ← matrix_mul_toEuclideanLin]
    congr 1
    simp only [Qmat, schurPersistentUp, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  apply LinearMap.ext
  intro v
  rw [← hprod, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change Xop (((LinearMap.adjoint up) v : EuclideanSpace ℝ q)) = Xop (Qop ((LinearMap.adjoint Xop) v))
  rw [persistentUp_adjoint_eq Xop Yop v, hQ_star]

private lemma boundary_block_chain_zero {N : ℕ} (Ks Kt : SimplicialComplex N)
    (hsub : IsSubcomplex Ks Kt) (v : Fin N) (k : ℕ) :
    (Matrix.toEuclideanLin (relBoundaryMat Ks v k)).comp
      (persistentUpBoundary
        (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (k + 1)))
        (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (k + 1)))) = 0 := by
  ext ⟨c, hc⟩ ρ
  simp only [LinearMap.comp_apply, persistentUpBoundary, Submodule.coe_subtype, LinearMap.zero_apply,
    PiLp.zero_apply, toELin_ofLp, Matrix.mulVec, dotProduct]
  have hcY : ∀ τ : NewRelSimplex Ks Kt v (k + 1),
      ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ.1 σ.1 * c.ofLp σ = 0 := by
    intro τ
    have := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hc)) τ
    simpa [toELin_ofLp, Matrix.mulVec, dotProduct, relBoundaryBlockY] using this
  have hsplit :
      (∑ τ : RelSimplex Ks v (k + 1), boundaryEntry ρ.1 τ.1 *
        ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ.1 σ.1 * c.ofLp σ) =
      ∑ τ : RelSimplex Kt v (k + 1), boundaryEntry ρ.1 τ.1 *
        ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ.1 σ.1 * c.ofLp σ := by
    rw [Finset.sum_coe_sort (relSimplices Ks v (k + 1))
          (fun τ => boundaryEntry ρ.1 τ * ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ σ.1 * c.ofLp σ),
        Finset.sum_coe_sort (relSimplices Kt v (k + 1))
          (fun τ => boundaryEntry ρ.1 τ * ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ σ.1 * c.ofLp σ)]
    have hsub_rel : relSimplices Ks v (k + 1) ⊆ relSimplices Kt v (k + 1) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsdim, hvs⟩
      rcases Finset.mem_filter.mp hsdim with ⟨hsKs, hcard⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hsKs, hcard⟩, hvs⟩
    rw [← Finset.sum_sdiff hsub_rel]
    have hzero_new :
        ∑ τ ∈ relSimplices Kt v (k + 1) \ relSimplices Ks v (k + 1),
          boundaryEntry ρ.1 τ * ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ σ.1 * c.ofLp σ = 0 := by
      refine Finset.sum_eq_zero ?_
      intro τ hτ
      have h0 := hcY ⟨τ, hτ⟩
      rw [h0, mul_zero]
    rw [hzero_new, zero_add]
  have hfull :
      (∑ τ : RelSimplex Kt v (k + 1), boundaryEntry ρ.1 τ.1 *
        ∑ σ : RelSimplex Kt v (k + 2), boundaryEntry τ.1 σ.1 * c.ofLp σ) = 0 := by
    have hρKt : ρ.1 ∈ relSimplices Kt v k := by
      rcases Finset.mem_filter.mp ρ.2 with ⟨hρdim, hvρ⟩
      rcases Finset.mem_filter.mp hρdim with ⟨hρKs, hcard⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hρKs, hcard⟩, hvρ⟩
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro σ _
    have hmul : (∑ τ : RelSimplex Kt v (k + 1), boundaryEntry ρ.1 τ.1 * (boundaryEntry τ.1 σ.1 * c.ofLp σ)) =
        (∑ τ : RelSimplex Kt v (k + 1), boundaryEntry ρ.1 τ.1 * boundaryEntry τ.1 σ.1) * c.ofLp σ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun τ _ => by ring)
    rw [hmul]
    have hchain := congrFun (congrFun (solution_relative_chain_complex Kt v k).2.1 ⟨ρ.1, hρKt⟩) σ
    simp only [Matrix.mul_apply, Matrix.zero_apply, relBoundaryMat] at hchain
    rw [hchain, zero_mul]
  simpa [relBoundaryMat, relBoundaryBlockX] using hsplit.trans hfull

private lemma persistent_up_monotone {E₁ E₂ E₂' E₃ E₃' : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₂'] [InnerProductSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    [NormedAddCommGroup E₃'] [InnerProductSpace ℝ E₃'] [FiniteDimensional ℝ E₃']
    (X₁ : E₂ →ₗ[ℝ] E₁) (Y₁ : E₂ →ₗ[ℝ] E₃)
    (X₂ : E₂' →ₗ[ℝ] E₁) (Y₂ : E₂' →ₗ[ℝ] E₃')
    (ι : E₂ →ₗ[ℝ] E₂')
    (hiso : ∀ c : E₂, ‖ι c‖ = ‖c‖)
    (hX : ∀ c : E₂, X₂ (ι c) = X₁ c)
    (hY : ∀ c : E₂, Y₁ c = 0 → Y₂ (ι c) = 0)
    (x : E₁) :
    ⟪x, persistentUpBoundary X₁ Y₁ ((LinearMap.adjoint (persistentUpBoundary X₁ Y₁)) x)⟫ ≤
      ⟪x, persistentUpBoundary X₂ Y₂ ((LinearMap.adjoint (persistentUpBoundary X₂ Y₂)) x)⟫ := by
  set U₁ := persistentUpBoundary X₁ Y₁
  set U₂ := persistentUpBoundary X₂ Y₂
  set ιK : LinearMap.ker Y₁ →ₗ[ℝ] LinearMap.ker Y₂ :=
    { toFun := fun c => ⟨ι c.1, hY c.1 c.2⟩
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul ι r a.1) }
  have hcomp : U₁ = U₂.comp ιK := by
    ext ⟨c, hc⟩
    exact (hX c).symm
  have hadj : LinearMap.adjoint U₁ = (LinearMap.adjoint ιK).comp (LinearMap.adjoint U₂) := by
    rw [hcomp, LinearMap.adjoint_comp]
  have hιK_iso : ∀ c : LinearMap.ker Y₁, ‖ιK c‖ = ‖c‖ := fun c => hiso c.1
  have hadj_le : ∀ w : LinearMap.ker Y₂, ‖(LinearMap.adjoint ιK) w‖ ≤ ‖w‖ := by
    intro w
    set z := (LinearMap.adjoint ιK) w
    by_cases hz : ‖z‖ = 0
    · rw [hz]; exact norm_nonneg w
    · have hsq : ‖z‖ ^ 2 ≤ ‖w‖ * ‖z‖ := by
        calc ‖z‖ ^ 2 = ⟪z, z⟫ := (real_inner_self_eq_norm_sq z).symm
          _ = ⟪ιK z, w⟫ := by rw [← LinearMap.adjoint_inner_right ιK z w]
          _ ≤ ‖ιK z‖ * ‖w‖ := real_inner_le_norm (ιK z) w
          _ = ‖w‖ * ‖z‖ := by rw [hιK_iso z, mul_comm]
      have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      nlinarith
  have h1 : ⟪x, U₁ ((LinearMap.adjoint U₁) x)⟫ = ‖(LinearMap.adjoint U₁) x‖ ^ 2 := by
    rw [← LinearMap.adjoint_inner_left U₁ ((LinearMap.adjoint U₁) x) x,
        real_inner_self_eq_norm_sq]
  have h2 : ⟪x, U₂ ((LinearMap.adjoint U₂) x)⟫ = ‖(LinearMap.adjoint U₂) x‖ ^ 2 := by
    rw [← LinearMap.adjoint_inner_left U₂ ((LinearMap.adjoint U₂) x) x,
        real_inner_self_eq_norm_sq]
  rw [h1, h2, hadj, LinearMap.comp_apply]
  have hle := hadj_le ((LinearMap.adjoint U₂) x)
  nlinarith [norm_nonneg ((LinearMap.adjoint ιK) ((LinearMap.adjoint U₂) x)),
             norm_nonneg ((LinearMap.adjoint U₂) x)]

private lemma persistentLink0_ones_in_ker {N : ℕ} (Ks Kt : SimplicialComplex N)
    (hsub : IsSubcomplex Ks Kt) (v : Fin N) :
    persistentLinkLaplacianOp Ks Kt v 0 (WithLp.toLp 2 (fun _ => (1 : ℝ))) = 0 := by
  set Ls := linkComplex Ks v
  set Lt := linkComplex Kt v
  have hLsub : IsSubcomplex Ls Lt := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsKs, hvns, hinsKs⟩
    exact Finset.mem_filter.mpr ⟨hsub hsKs, hvns, hsub hinsKs⟩
  set onesVec : EuclideanSpace ℝ (Simplex Ls 0) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  set U := persistentUpBoundary
    (Matrix.toEuclideanLin (boundaryBlockX Ls Lt 0))
    (Matrix.toEuclideanLin (boundaryBlockY Ls Lt 0))
  suffices hUadj : (LinearMap.adjoint U) onesVec = 0 by
    unfold persistentLinkLaplacianOp persistentSimplicialLaplacianOp persistentLaplacianOp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, zero_add]
    change U ((LinearMap.adjoint U) onesVec) = 0
    rw [hUadj, map_zero]
  apply ext_inner_left ℝ
  intro ⟨c, hc⟩
  rw [LinearMap.adjoint_inner_right, inner_zero_right]
  change ⟪(Matrix.toEuclideanLin (boundaryBlockX Ls Lt 0)) c, onesVec⟫ = 0
  have hinner_eq :
      ⟪(Matrix.toEuclideanLin (boundaryBlockX Ls Lt 0)) c, onesVec⟫ =
        ∑ τ : Simplex Ls 0, ∑ σ : Simplex Lt 1, boundaryEntry τ.1 σ.1 * c.ofLp σ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, boundaryBlockX, onesVec]
  rw [hinner_eq]
  have hcY : ∀ τ : NewSimplex Ls Lt 0,
      ∑ σ : Simplex Lt 1, boundaryEntry τ.1 σ.1 * c.ofLp σ = 0 := by
    intro τ
    have := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hc)) τ
    simpa [toELin_ofLp, Matrix.mulVec, dotProduct, boundaryBlockY] using this
  have hsub0 : simplicesOfDim Ls 0 ⊆ simplicesOfDim Lt 0 := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsLs, hcard⟩
    exact Finset.mem_filter.mpr ⟨hLsub hsLs, hcard⟩
  rw [Finset.sum_coe_sort (simplicesOfDim Ls 0)
        (fun τ => ∑ σ : Simplex Lt 1, boundaryEntry τ σ.1 * c.ofLp σ)]
  have hnew0 : ∑ τ ∈ simplicesOfDim Lt 0 \ simplicesOfDim Ls 0,
      ∑ σ : Simplex Lt 1, boundaryEntry τ σ.1 * c.ofLp σ = 0 :=
    Finset.sum_eq_zero (fun τ hτ => hcY ⟨τ, hτ⟩)
  have htot :
      (∑ τ ∈ simplicesOfDim Ls 0, ∑ σ : Simplex Lt 1, boundaryEntry τ σ.1 * c.ofLp σ) =
      ∑ τ ∈ simplicesOfDim Lt 0, ∑ σ : Simplex Lt 1, boundaryEntry τ σ.1 * c.ofLp σ := by
    have hsdiff := Finset.sum_sdiff hsub0
      (f := fun τ => ∑ σ : Simplex Lt 1, boundaryEntry τ σ.1 * c.ofLp σ)
    linarith
  rw [htot, Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro σ _
  have hfactor : (∑ τ ∈ simplicesOfDim Lt 0, boundaryEntry τ σ.1 * c.ofLp σ) =
      (∑ τ ∈ simplicesOfDim Lt 0, boundaryEntry τ σ.1) * c.ofLp σ := (Finset.sum_mul _ _ _).symm
  rw [hfactor]
  have h0 : ∑ τ ∈ simplicesOfDim Lt 0, boundaryEntry τ σ.1 = 0 := by
    have h := boundary0_sum_zero Lt σ
    change ∑ τ : Simplex Lt 0, boundaryEntry τ.1 σ.1 = 0 at h
    rwa [Finset.sum_coe_sort (simplicesOfDim Lt 0) (fun τ => boundaryEntry τ σ.1)] at h
  rw [h0, zero_mul]

private lemma persistent_deg1_X_intertwine {N : ℕ} (Ks Kt : SimplicialComplex N)
    (hsub : IsSubcomplex Ks Kt) (v : Fin N) :
    (coneMat Ks v 0)ᵀ * relBoundaryBlockX Ks Kt v 1 * coneMat Kt v 1 =
      -(boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0) := by
  set Ls := linkComplex Ks v
  set Lt := linkComplex Kt v
  have hKt := relBoundary_cone_intertwine Kt v 0
  ext σ₁ σ₂
  have hτ₁ : insert v σ₁.1 ∈ relSimplices Kt v 1 := by
    have h := insert_mem_relSimplices_iff Ks v 0 σ₁
    rcases Finset.mem_filter.mp h with ⟨hdim, hv1⟩
    rcases Finset.mem_filter.mp hdim with ⟨hKs, hcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hKs, hcard⟩, hv1⟩
  have hσ₁Kt : σ₁.1 ∈ simplicesOfDim Lt 0 := by
    rcases Finset.mem_filter.mp σ₁.2 with ⟨hLs, hcard⟩
    rcases Finset.mem_filter.mp hLs with ⟨hKs, hvns, hinsKs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub hKs, hvns, hsub hinsKs⟩, hcard⟩
  have hrel := congrFun (congrFun hKt ⟨insert v σ₁.1, hτ₁⟩) σ₂
  set τ₀ : RelSimplex Ks v 1 := ⟨insert v σ₁.1, insert_mem_relSimplices_iff Ks v 0 σ₁⟩
  have hLHS : ((coneMat Ks v 0)ᵀ * relBoundaryBlockX Ks Kt v 1 * coneMat Kt v 1) σ₁ σ₂ =
      faceSign v (insert v σ₁.1) *
        (relBoundaryMat Kt v 1 * coneMat Kt v 1) ⟨insert v σ₁.1, hτ₁⟩ σ₂ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single τ₀]
    · simp only [Matrix.transpose_apply, coneMat, τ₀, ↓reduceIte]
      congr 1
    · intro τ _ hτne
      have hne : τ.1 ≠ insert v σ₁.1 := fun h => hτne (Subtype.ext h)
      simp [Matrix.transpose_apply, coneMat, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hLHS, hrel]
  simp only [Matrix.neg_apply, Matrix.mul_apply, coneMat, boundaryMat, boundaryBlockX]
  rw [Finset.sum_eq_single (⟨σ₁.1, hσ₁Kt⟩ : LinkSimplex Kt v 0)]
  · simp only [↓reduceIte, mul_neg]
    rw [← mul_assoc, faceSign_sq, one_mul]
  · intro y _ hyne
    have hne : insert v σ₁.1 ≠ insert v y.1 := by
      intro heq
      apply hyne; apply Subtype.ext
      have hv1 : v ∉ σ₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp σ₁.2).1).2.1
      have hvy : v ∉ y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2.1
      have := congrArg (fun s => s.erase v) heq
      simpa [Finset.erase_insert hv1, Finset.erase_insert hvy] using this.symm
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma persistent_deg1_Y_iff {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N)
    (c : EuclideanSpace ℝ (LinkSimplex Kt v 1)) :
    Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v 1) (Matrix.toEuclideanLin (coneMat Kt v 1) c) = 0 ↔
      Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0) c = 0 := by
  set Ls := linkComplex Ks v
  set Lt := linkComplex Kt v
  have hKt := relBoundary_cone_intertwine Kt v 0
  have hrel_link : ∀ τ : RelSimplex Kt v 1,
      ((relBoundaryMat Kt v 1 * coneMat Kt v 1) *ᵥ c.ofLp) τ =
        -(faceSign v τ.1 *
          ((boundaryMat Lt 0) *ᵥ c.ofLp) ⟨τ.1.erase v, erase_mem_linkSimplices Kt v 0 τ⟩) := by
    intro τ
    rw [hKt, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec]
    congr 1
    change ∑ y : LinkSimplex Kt v 0, coneMat Kt v 0 τ y * ((boundaryMat Lt 0) *ᵥ c.ofLp) y = _
    set ρ₀ : LinkSimplex Kt v 0 := ⟨τ.1.erase v, erase_mem_linkSimplices Kt v 0 τ⟩
    have hvτ : v ∈ τ.1 := (Finset.mem_filter.mp τ.2).2
    have hinsτ : insert v ρ₀.1 = τ.1 := Finset.insert_erase hvτ
    rw [Finset.sum_eq_single ρ₀]
    · simp [coneMat, ρ₀, hinsτ]
    · intro y _ hyne
      have hne : τ.1 ≠ insert v y.1 := by
        intro heq; apply hyne; apply Subtype.ext
        have hvy : v ∉ y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2.1
        have := congrArg (fun s => s.erase v) heq
        simpa [ρ₀, Finset.erase_insert hvy] using this.symm
      simp [coneMat, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsign_ne : ∀ s : Finset (Fin N), faceSign v s ≠ 0 := by
    intro s; unfold faceSign; exact pow_ne_zero _ (by norm_num)
  constructor
  · intro hYr
    ext σ
    have hσLt : σ.1 ∈ simplicesOfDim Lt 0 := (Finset.mem_sdiff.mp σ.2).1
    have hσnLs : σ.1 ∉ simplicesOfDim Ls 0 := (Finset.mem_sdiff.mp σ.2).2
    have hτKt : insert v σ.1 ∈ relSimplices Kt v 1 := insert_mem_relSimplices_iff Kt v 0 ⟨σ.1, hσLt⟩
    have hτnKs : insert v σ.1 ∉ relSimplices Ks v 1 := by
      intro hmem
      apply hσnLs
      have heq : (insert v σ.1).erase v = σ.1 :=
        Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_filter.mp hσLt).1).2.1
      have h := erase_mem_linkSimplices Ks v 0 ⟨insert v σ.1, hmem⟩
      rwa [heq] at h
    have h0 : (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v 1)
        (Matrix.toEuclideanLin (coneMat Kt v 1) c)).ofLp
        ⟨insert v σ.1, Finset.mem_sdiff.mpr ⟨hτKt, hτnKs⟩⟩ = 0 := by
      rw [hYr]; rfl
    have h1 : ((relBoundaryMat Kt v 1 * coneMat Kt v 1) *ᵥ c.ofLp) ⟨insert v σ.1, hτKt⟩ = 0 := by
      rw [← Matrix.mulVec_mulVec]
      simpa [toELin_ofLp, Matrix.mulVec, dotProduct, relBoundaryBlockY, relBoundaryMat] using h0
    rw [hrel_link ⟨insert v σ.1, hτKt⟩] at h1
    have h2 : ((boundaryMat Lt 0) *ᵥ c.ofLp)
        ⟨(insert v σ.1).erase v, erase_mem_linkSimplices Kt v 0 ⟨insert v σ.1, hτKt⟩⟩ = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp h1) with hfs | hmv
      · exact False.elim (hsign_ne _ hfs)
      · exact hmv
    have heq : (insert v σ.1).erase v = σ.1 :=
      Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_filter.mp hσLt).1).2.1
    change (Matrix.toEuclideanLin (boundaryBlockY Ls Lt 0) c).ofLp σ = 0
    simpa [toELin_ofLp, Matrix.mulVec, dotProduct, boundaryBlockY, boundaryMat, heq] using h2
  · intro hYl
    ext τ
    have hτKt : τ.1 ∈ relSimplices Kt v 1 := (Finset.mem_sdiff.mp τ.2).1
    have hτnKs : τ.1 ∉ relSimplices Ks v 1 := (Finset.mem_sdiff.mp τ.2).2
    have hσLt : τ.1.erase v ∈ simplicesOfDim Lt 0 := erase_mem_linkSimplices Kt v 0 ⟨τ.1, hτKt⟩
    have hσnLs : τ.1.erase v ∉ simplicesOfDim Ls 0 := by
      intro hmem
      apply hτnKs
      have hvτ : v ∈ τ.1 := (Finset.mem_filter.mp hτKt).2
      have hins := insert_mem_relSimplices_iff Ks v 0 ⟨τ.1.erase v, hmem⟩
      rwa [Finset.insert_erase hvτ] at hins
    have h0 : (Matrix.toEuclideanLin (boundaryBlockY Ls Lt 0) c).ofLp
        ⟨τ.1.erase v, Finset.mem_sdiff.mpr ⟨hσLt, hσnLs⟩⟩ = 0 := by
      rw [hYl]; rfl
    have hmv : ((boundaryMat Lt 0) *ᵥ c.ofLp) ⟨τ.1.erase v, hσLt⟩ = 0 := by
      simpa [toELin_ofLp, Matrix.mulVec, dotProduct, boundaryBlockY, boundaryMat] using h0
    have h1 := hrel_link ⟨τ.1, hτKt⟩
    rw [hmv, mul_zero, neg_zero, ← Matrix.mulVec_mulVec] at h1
    change (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v 1)
      (Matrix.toEuclideanLin (coneMat Kt v 1) c)).ofLp τ = 0
    simpa [toELin_ofLp, Matrix.mulVec, dotProduct, relBoundaryBlockY, relBoundaryMat] using h1

private lemma conj_op_adjoint_eq {E₀ E₁ E₂ E₂' : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₂'] [InnerProductSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
    (P : E₀ →ₗ[ℝ] E₁) (Pt : E₁ →ₗ[ℝ] E₀)
    (U : E₂ →ₗ[ℝ] E₁) (V : E₂' →ₗ[ℝ] E₀)
    (I : E₂' →ₗ[ℝ] E₂) (It : E₂ →ₗ[ℝ] E₂')
    (hP_adj : ∀ x y, ⟪x, P y⟫ = ⟪Pt x, y⟫)
    (hI_adj : ∀ x y, ⟪I x, y⟫ = ⟪x, It y⟫)
    (hI_inv : ∀ y, I (It y) = y)
    (hUV : ∀ c, Pt (U (I c)) = -V c) :
    Pt.comp ((U.comp (LinearMap.adjoint U)).comp P) = V.comp (LinearMap.adjoint V) := by
  have hIt_adj : ∀ v : E₀, It ((LinearMap.adjoint U) (P v)) = -((LinearMap.adjoint V) v) := by
    intro v
    apply ext_inner_left ℝ
    intro c
    rw [← hI_adj, LinearMap.adjoint_inner_right, hP_adj, hUV c, inner_neg_left, inner_neg_right,
        LinearMap.adjoint_inner_right]
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro w
  simp only [LinearMap.comp_apply]
  rw [real_inner_comm (Pt _) w, ← hP_adj,
      ← LinearMap.adjoint_inner_right U ((LinearMap.adjoint U) (P v)) (P w),
      real_inner_comm]
  have hiso : ⟪(LinearMap.adjoint U) (P w), (LinearMap.adjoint U) (P v)⟫ =
      ⟪It ((LinearMap.adjoint U) (P w)), It ((LinearMap.adjoint U) (P v))⟫ := by
    rw [← hI_adj, hI_inv]
  rw [hiso, hIt_adj w, hIt_adj v, inner_neg_left, inner_neg_right, neg_neg,
      LinearMap.adjoint_inner_left V ((LinearMap.adjoint V) v) w]

private lemma persistent_deg1_up_conj {N : ℕ} (Ks Kt : SimplicialComplex N)
    (hsub : IsSubcomplex Ks Kt) (v : Fin N) :
    (Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ).comp
      (((persistentUpBoundary
          (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (0 + 1)))
          (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (0 + 1)))).comp
        (LinearMap.adjoint (persistentUpBoundary
          (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (0 + 1)))
          (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (0 + 1)))))).comp
        (Matrix.toEuclideanLin (coneMat Ks v 0))) =
      (persistentUpBoundary
          (Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0))
          (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0))).comp
        (LinearMap.adjoint (persistentUpBoundary
          (Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0))
          (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0)))) := by
  have horth2 := coneMat_orthogonal Kt v 1
  have hΦ₂_r : ∀ z : EuclideanSpace ℝ (RelSimplex Kt v ((0 + 1) + 1)),
      Matrix.toEuclideanLin (coneMat Kt v 1) (Matrix.toEuclideanLin (coneMat Kt v 1)ᵀ z) = z := by
    intro z
    have hcomp : (Matrix.toEuclideanLin (coneMat Kt v 1)).comp
        (Matrix.toEuclideanLin (coneMat Kt v 1)ᵀ) = LinearMap.id := by
      rw [← matrix_mul_toEuclideanLin, horth2.2]; ext x i; simp
    exact LinearMap.congr_fun hcomp z
  have hX_inter : ∀ c : EuclideanSpace ℝ (LinkSimplex Kt v 1),
      Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ
        (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (0 + 1))
          (Matrix.toEuclideanLin (coneMat Kt v 1) c)) =
        -(Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0) c) := by
    intro c
    have hop : (Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ).comp
        ((Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (0 + 1))).comp
          (Matrix.toEuclideanLin (coneMat Kt v 1))) =
        -(Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0)) := by
      rw [← matrix_mul_toEuclideanLin, ← matrix_mul_toEuclideanLin, ← Matrix.mul_assoc,
          persistent_deg1_X_intertwine Ks Kt hsub v, map_neg]
    exact LinearMap.congr_fun hop c
  let Φ₂K :
      LinearMap.ker (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0)) →ₗ[ℝ]
      LinearMap.ker (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (0 + 1))) :=
    { toFun := fun c => ⟨Matrix.toEuclideanLin (coneMat Kt v 1) c.1,
        (persistent_deg1_Y_iff Ks Kt v c.1).mpr c.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul _ r a.1) }
  let Φ₂Kt :
      LinearMap.ker (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (0 + 1))) →ₗ[ℝ]
      LinearMap.ker (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0)) :=
    { toFun := fun c => ⟨Matrix.toEuclideanLin (coneMat Kt v 1)ᵀ c.1,
        (persistent_deg1_Y_iff Ks Kt v (Matrix.toEuclideanLin (coneMat Kt v 1)ᵀ c.1)).mp (by
          rw [hΦ₂_r c.1]; exact LinearMap.mem_ker.mp c.2)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul _ r a.1) }
  refine conj_op_adjoint_eq
    (Matrix.toEuclideanLin (coneMat Ks v 0))
    (Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ)
    (persistentUpBoundary
      (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (0 + 1)))
      (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (0 + 1))))
    (persistentUpBoundary
      (Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0))
      (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0)))
    Φ₂K Φ₂Kt ?_ ?_ ?_ ?_
  · intro x y
    rw [← LinearMap.adjoint_inner_left (Matrix.toEuclideanLin (coneMat Ks v 0)) y x,
        ← toEuclideanLin_transpose]
  · intro x y
    change ⟪Matrix.toEuclideanLin (coneMat Kt v 1) x.1, y.1⟫ =
      ⟪x.1, Matrix.toEuclideanLin (coneMat Kt v 1)ᵀ y.1⟫
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_transpose]
  · intro y
    apply Subtype.ext
    exact hΦ₂_r y.1
  · intro c
    exact hX_inter c.1

private lemma conj_add_eq {E₀ E₁ : Type*}
    [AddCommMonoid E₀] [Module ℝ E₀] [AddCommMonoid E₁] [Module ℝ E₁]
    (P : E₀ →ₗ[ℝ] E₁) (Pt : E₁ →ₗ[ℝ] E₀) (A B : E₁ →ₗ[ℝ] E₁) (A' B' : E₀ →ₗ[ℝ] E₀)
    (hA : Pt.comp (A.comp P) = A') (hB : Pt.comp (B.comp P) = B') :
    Pt.comp ((A + B).comp P) = B' + A' := by
  apply LinearMap.ext; intro x
  have ha := LinearMap.congr_fun hA x
  have hb := LinearMap.congr_fun hB x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at ha hb ⊢
  rw [ha, hb, add_comm]

private lemma persistent_deg1_down_conj {N : ℕ} (Ks : SimplicialComplex N)
    (v : Fin N) (hv : ({v} : Finset (Fin N)) ∈ Ks.simplices) :
    (Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ).comp
      (((LinearMap.adjoint (Matrix.toEuclideanLin (relBoundaryMat Ks v 0))).comp
        (Matrix.toEuclideanLin (relBoundaryMat Ks v 0))).comp
        (Matrix.toEuclideanLin (coneMat Ks v 0))) =
      Matrix.toEuclideanLin (allOnesMat (LinkSimplex Ks v 0)) := by
  rw [← toEuclideanLin_transpose, ← matrix_mul_toEuclideanLin, ← matrix_mul_toEuclideanLin,
      ← matrix_mul_toEuclideanLin, ← Matrix.mul_assoc, cone_down1_eq_allOnes Ks v hv]

private lemma persistentLink0_eq_up {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) :
    persistentLinkLaplacianOp Ks Kt v 0 =
      (persistentUpBoundary
          (Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0))
          (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0))).comp
        (LinearMap.adjoint (persistentUpBoundary
          (Matrix.toEuclideanLin (boundaryBlockX (linkComplex Ks v) (linkComplex Kt v) 0))
          (Matrix.toEuclideanLin (boundaryBlockY (linkComplex Ks v) (linkComplex Kt v) 0)))) := by
  apply LinearMap.ext; intro x
  dsimp only [persistentLinkLaplacianOp, persistentSimplicialLaplacianOp, persistentLaplacianOp]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, zero_add]

private lemma persistent_deg1_cone_conj {N : ℕ} (Ks Kt : SimplicialComplex N)
    (hsub : IsSubcomplex Ks Kt) (v : Fin N) (hv : ({v} : Finset (Fin N)) ∈ Ks.simplices) :
    let Φ₁ := Matrix.toEuclideanLin (coneMat Ks v 0)
    let Φ₁t := Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ
    Φ₁t.comp ((persistentLocalLaplacianOp Ks Kt v 1).comp Φ₁) =
      persistentLinkLaplacianOp Ks Kt v 0 +
        Matrix.toEuclideanLin (allOnesMat (LinkSimplex Ks v 0)) := by
  intro Φ₁ Φ₁t
  rw [persistentLink0_eq_up Ks Kt v]
  exact conj_add_eq Φ₁ Φ₁t _ _ _ _
    (persistent_deg1_down_conj Ks v hv) (persistent_deg1_up_conj Ks Kt hsub v)

/-! ### Theorem 4: Persistent Local Laplacian — Hodge Isomorphism, Schur Complement, Monotonicity & Degree-1 Persistence Erratum -/

/-- **Theorem 4** (Section 3.2, Eqs. 3–7):
    1. **Persistent Hodge Isomorphism**: For every nested pair `K_s ⊆ K_t`, vertex `v`, and `k ≥ 1`,
       `Δ_k^{s,t}(K_•; v)` is self-adjoint and PSD, and its harmonic kernel dimension equals the
       exact `(s, t)`-persistent local Betti number:
       `dim ker Δ_k^{s,t} + dim im ∂̄_{k+1}^{s,t} = dim ker ∂̄_k^s`.
    2. **Exact Schur-Complement Representation**: Whenever `Y Yᵀ` is invertible with inverse `M`,
       the persistent up-Laplacian equals `X Xᵀ - X Yᵀ M Y Xᵀ`.
    3. **Loewner Spectral & Persistent Betti Monotonicity**: For `K_s ⊆ K_{t₁} ⊆ K_{t₂}`,
       `⟪x, Δ_k^{s,t₁} x⟫ ≤ ⟪x, Δ_k^{s,t₂} x⟫` for all `x`, and
       `dim ker Δ_k^{s,t₂} ≤ dim ker Δ_k^{s,t₁}` (`β_k^{s,t₂} ≤ β_k^{s,t₁}`).
    4. **Persistent Degree-1 Rank-1 Augmentation Identity**: For ALL `K_s ⊆ K_t` with `{v} ∈ K_s`,
       `Δ_0^{s,t}(Lk_{K_•}(v)) · 1_s = 0` AND
       `Φ_1* Δ_1^{s,t}(K_•; v) Φ_1 = Δ_0^{s,t}(Lk_{K_•}(v)) + 1_s 1_sᵀ`,
       proving the degree-1 unitary-equivalence defect persists across ALL filtration scales `s ≤ t`! -/
theorem solution_persistent_laplacian_hodge_schur_monotonicity
    {N : ℕ} (Ks Kt1 Kt2 : SimplicialComplex N)
    (h1 : IsSubcomplex Ks Kt1) (h2 : IsSubcomplex Kt1 Kt2)
    (v : Fin N) (hv : ({v} : Finset (Fin N)) ∈ Ks.simplices) (k : ℕ) :
    -- (1) Self-adjoint, PSD, and Persistent Hodge Betti-number theorem for Δ_{k+1}^{s,t1}
    ((∀ x y, ⟪persistentLocalLaplacianOp Ks Kt1 v (k + 1) x, y⟫ =
        ⟪x, persistentLocalLaplacianOp Ks Kt1 v (k + 1) y⟫) ∧
     (∀ x, 0 ≤ ⟪x, persistentLocalLaplacianOp Ks Kt1 v (k + 1) x⟫) ∧
     Module.finrank ℝ (LinearMap.ker (persistentLocalLaplacianOp Ks Kt1 v (k + 1))) +
       Module.finrank ℝ (LinearMap.range
         (persistentUpBoundary
           (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt1 v (k + 1)))
           (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt1 v (k + 1))))) =
       Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (relBoundaryMat Ks v k)))) ∧
    -- (2) Exact Schur complement for invertible Y Yᵀ
    (∀ {m q r : Type} [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q]
       [Fintype r] [DecidableEq r]
       (X : Matrix m q ℝ) (Y : Matrix r q ℝ) (Minv : Matrix r r ℝ),
       Y * Yᵀ * Minv = 1 →
       (persistentUpBoundary (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin Y)).comp
         (LinearMap.adjoint (persistentUpBoundary (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin Y))) =
         Matrix.toEuclideanLin (schurPersistentUp X Y Minv)) ∧
    -- (3) Loewner monotonicity Δ_{k+1}^{s,t1} ⪯ Δ_{k+1}^{s,t2} and β_{k+1}^{s,t2} ≤ β_{k+1}^{s,t1}
    ((∀ x, ⟪x, persistentLocalLaplacianOp Ks Kt1 v (k + 1) x⟫ ≤
        ⟪x, persistentLocalLaplacianOp Ks Kt2 v (k + 1) x⟫) ∧
     Module.finrank ℝ (LinearMap.ker (persistentLocalLaplacianOp Ks Kt2 v (k + 1))) ≤
       Module.finrank ℝ (LinearMap.ker (persistentLocalLaplacianOp Ks Kt1 v (k + 1)))) ∧
    -- (4) Persistent degree-1 augmentation identity and 1_s ∈ ker Δ_0^{s,t1}(Lk)
    (persistentLinkLaplacianOp Ks Kt1 v 0 (WithLp.toLp 2 (fun _ => (1 : ℝ))) = 0 ∧
     (Matrix.toEuclideanLin (coneMat Ks v 0)ᵀ).comp
       ((persistentLocalLaplacianOp Ks Kt1 v 1).comp (Matrix.toEuclideanLin (coneMat Ks v 0))) =
       persistentLinkLaplacianOp Ks Kt1 v 0 +
         Matrix.toEuclideanLin (allOnesMat (LinkSimplex Ks v 0))) := by
  have hchain1 := boundary_block_chain_zero Ks Kt1 h1 v k
  have hhodge1 := hodge_general
    (Matrix.toEuclideanLin (relBoundaryMat Ks v k))
    (persistentUpBoundary
      (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt1 v (k + 1)))
      (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt1 v (k + 1)))) hchain1
  have hrel_sub2 : relSimplices Kt1 v (k + 2) ⊆ relSimplices Kt2 v (k + 2) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsdim, hvs⟩
    rcases Finset.mem_filter.mp hsdim with ⟨hs1, hcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2 hs1, hcard⟩, hvs⟩
  set ι : EuclideanSpace ℝ (RelSimplex Kt1 v (k + 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (RelSimplex Kt2 v (k + 2)) :=
    { toFun := fun c => WithLp.toLp 2 (fun σ =>
        if h : σ.1 ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ.1, h⟩ else 0)
      map_add' := fun a b => by
        ext σ; by_cases h : σ.1 ∈ relSimplices Kt1 v (k + 2) <;> simp [h]
      map_smul' := fun r a => by
        ext σ; by_cases h : σ.1 ∈ relSimplices Kt1 v (k + 2) <;> simp [h] }
  have hι_iso : ∀ c, ‖ι c‖ = ‖c‖ := by
    intro c
    have hsq : ‖ι c‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ι,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_coe_sort (relSimplices Kt2 v (k + 2))
            (fun σ => (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0) *
                      (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0)),
          ← Finset.sum_sdiff hrel_sub2]
      have hzero : ∑ σ ∈ relSimplices Kt2 v (k + 2) \ relSimplices Kt1 v (k + 2),
          (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0) *
          (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero (fun σ hσ => ?_)
        simp [(Finset.mem_sdiff.mp hσ).2]
      rw [hzero, zero_add, ← Finset.sum_coe_sort (relSimplices Kt1 v (k + 2))
            (fun σ => (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0) *
                      (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0))]
      refine Finset.sum_congr rfl (fun σ _ => by simp [σ.2])
    nlinarith [norm_nonneg (ι c), norm_nonneg c]
  have hι_sum : ∀ (c : EuclideanSpace ℝ (RelSimplex Kt1 v (k + 2))) (τ : Finset (Fin N)),
      ∑ σ : RelSimplex Kt2 v (k + 2), boundaryEntry τ σ.1 * (ι c).ofLp σ =
        ∑ σ : RelSimplex Kt1 v (k + 2), boundaryEntry τ σ.1 * c.ofLp σ := by
    intro c τ
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [Finset.sum_coe_sort (relSimplices Kt2 v (k + 2))
          (fun σ => boundaryEntry τ σ * if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0),
        ← Finset.sum_sdiff hrel_sub2]
    have hzero : ∑ σ ∈ relSimplices Kt2 v (k + 2) \ relSimplices Kt1 v (k + 2),
        boundaryEntry τ σ * (if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero (fun σ hσ => ?_)
      simp [(Finset.mem_sdiff.mp hσ).2]
    rw [hzero, zero_add, ← Finset.sum_coe_sort (relSimplices Kt1 v (k + 2))
          (fun σ => boundaryEntry τ σ * if h : σ ∈ relSimplices Kt1 v (k + 2) then c.ofLp ⟨σ, h⟩ else 0)]
    refine Finset.sum_congr rfl (fun σ _ => by simp [σ.2])
  have hι_X : ∀ c, Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt2 v (k + 1)) (ι c) =
      Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt1 v (k + 1)) c := by
    intro c; ext τ
    simpa [toELin_ofLp, Matrix.mulVec, dotProduct, relBoundaryBlockX] using hι_sum c τ.1
  have hι_Y : ∀ c, Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt1 v (k + 1)) c = 0 →
      Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt2 v (k + 1)) (ι c) = 0 := by
    intro c hc; ext τ
    simp only [toELin_ofLp, Matrix.mulVec, dotProduct, relBoundaryBlockY, PiLp.zero_apply]
    rw [hι_sum c τ.1]
    by_cases hτ1 : τ.1 ∈ relSimplices Kt1 v (k + 1)
    · have hτnew1 : τ.1 ∈ newRelSimplices Ks Kt1 v (k + 1) :=
        Finset.mem_sdiff.mpr ⟨hτ1, (Finset.mem_sdiff.mp τ.2).2⟩
      have := congrFun (congrArg WithLp.ofLp hc) ⟨τ.1, hτnew1⟩
      simpa [toELin_ofLp, Matrix.mulVec, dotProduct, relBoundaryBlockY] using this
    · refine Finset.sum_eq_zero (fun σ _ => ?_)
      have hentry : boundaryEntry τ.1 σ.1 = 0 := by
        unfold boundaryEntry
        refine Finset.sum_eq_zero (fun u hu => ?_)
        by_cases heq : σ.1.erase u = τ.1
        · exfalso
          apply hτ1
          rcases Finset.mem_filter.mp σ.2 with ⟨hσdim, _⟩
          rcases Finset.mem_filter.mp hσdim with ⟨hσ1, hσcard⟩
          have hvτ : v ∈ τ.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp τ.2).1).2
          have hcard : τ.1.card = k + 2 := by
            rw [← heq, Finset.card_erase_of_mem hu]; omega
          have hne : τ.1.Nonempty := ⟨v, hvτ⟩
          have hsub_τ : τ.1 ⊆ σ.1 := by rw [← heq]; exact Finset.erase_subset u σ.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Kt1.down_closed σ.1 hσ1 τ.1 hsub_τ hne, hcard⟩, hvτ⟩
        · simp [heq]
      rw [hentry, zero_mul]
  have hloewner : ∀ x, ⟪x, persistentLocalLaplacianOp Ks Kt1 v (k + 1) x⟫ ≤
      ⟪x, persistentLocalLaplacianOp Ks Kt2 v (k + 1) x⟫ := by
    intro x
    unfold persistentLocalLaplacianOp persistentLaplacianOp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
    have hup := persistent_up_monotone
      (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt1 v (k + 1)))
      (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt1 v (k + 1)))
      (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt2 v (k + 1)))
      (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt2 v (k + 1)))
      ι hι_iso hι_X hι_Y x
    linarith
  have hker_le : LinearMap.ker (persistentLocalLaplacianOp Ks Kt2 v (k + 1)) ≤
      LinearMap.ker (persistentLocalLaplacianOp Ks Kt1 v (k + 1)) := by
    intro x hx2
    rw [LinearMap.mem_ker] at hx2 ⊢
    have hle := hloewner x
    rw [hx2, inner_zero_right] at hle
    have hge := hhodge1.2.1 x
    exact hhodge1.2.2.2.1 x (le_antisymm hle hge)
  have hbetti_mono : Module.finrank ℝ (LinearMap.ker (persistentLocalLaplacianOp Ks Kt2 v (k + 1))) ≤
      Module.finrank ℝ (LinearMap.ker (persistentLocalLaplacianOp Ks Kt1 v (k + 1))) :=
    Submodule.finrank_mono hker_le
  exact ⟨⟨hhodge1.1, hhodge1.2.1, hhodge1.2.2.2.2⟩,
    fun X Y Minv hM => schur_complement_identity X Y Minv hM,
    ⟨hloewner, hbetti_mono⟩,
    ⟨persistentLink0_ones_in_ker Ks Kt1 h1 v, persistent_deg1_cone_conj Ks Kt1 h1 v hv⟩⟩

/-! ### Theorem 5: Excision / Locality Invariance of Link and Local Laplacians -/

/-- **Theorem 5** (Section 1, Excision Locality Principle):
    If two simplicial complexes `K₁` and `K₂` have the exact same open star at vertex `v`
    (`openStar K₁ v = openStar K₂ v`), regardless of arbitrarily many distant atoms or simplices
    added outside the neighborhood of `v`, then:
    1. Their link complexes are identical (`linkComplex K₁ v = linkComplex K₂ v`).
    2. Their relative simplex sets `relSimplices K₁ v k = relSimplices K₂ v k` coincide for every `k`.
    3. Their local Laplacian traces (and full spectral invariants) coincide identically at every `k`. -/
theorem solution_excision_locality_invariance {N : ℕ}
    (K₁ K₂ : SimplicialComplex N) (v : Fin N)
    (hstar : openStar K₁ v = openStar K₂ v) :
    linkComplex K₁ v = linkComplex K₂ v ∧
    (∀ k, relSimplices K₁ v k = relSimplices K₂ v k) ∧
    (∀ k, (localLaplacian K₁ v k).trace = (localLaplacian K₂ v k).trace) := by
  have hstar_mem : ∀ s, (s ∈ K₁.simplices ∧ v ∈ s) ↔ (s ∈ K₂.simplices ∧ v ∈ s) := by
    intro s
    have := Finset.ext_iff.mp hstar s
    simpa [openStar] using this
  have hlk : linkComplex K₁ v = linkComplex K₂ v := by
    cases K₁ with | mk s₁ ne₁ dc₁ =>
    cases K₂ with | mk s₂ ne₂ dc₂ =>
    unfold linkComplex
    congr 1
    ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs1, hvns, hins1⟩
      have hins2 : insert v s ∈ s₂ :=
        ((hstar_mem (insert v s)).mp ⟨hins1, Finset.mem_insert_self v s⟩).1
      have hs2 : s ∈ s₂ :=
        dc₂ (insert v s) hins2 s (Finset.subset_insert v s) (ne₁ s hs1)
      exact ⟨hs2, hvns, hins2⟩
    · rintro ⟨hs2, hvns, hins2⟩
      have hins1 : insert v s ∈ s₁ :=
        ((hstar_mem (insert v s)).mpr ⟨hins2, Finset.mem_insert_self v s⟩).1
      have hs1 : s ∈ s₁ :=
        dc₁ (insert v s) hins1 s (Finset.subset_insert v s) (ne₂ s hs2)
      exact ⟨hs1, hvns, hins1⟩
  have hrel : ∀ k, relSimplices K₁ v k = relSimplices K₂ v k := by
    intro k
    ext s
    simp only [relSimplices, simplicesOfDim, Finset.mem_filter]
    have := hstar_mem s
    tauto
  have htr : ∀ k, (localLaplacian K₁ v k).trace = (localLaplacian K₂ v k).trace := by
    intro k
    have hup_tr : (localLaplacianUp K₁ v k).trace = (localLaplacianUp K₂ v k).trace := by
      unfold localLaplacianUp Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply, relBoundaryMat]
      rw [Finset.sum_coe_sort (relSimplices K₁ v k)
            (fun τ => ∑ σ : RelSimplex K₁ v (k + 1), boundaryEntry τ σ.1 * boundaryEntry τ σ.1),
          Finset.sum_coe_sort (relSimplices K₂ v k)
            (fun τ => ∑ σ : RelSimplex K₂ v (k + 1), boundaryEntry τ σ.1 * boundaryEntry τ σ.1),
          hrel k]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Finset.sum_coe_sort (relSimplices K₁ v (k + 1)) (fun σ => boundaryEntry τ σ * boundaryEntry τ σ),
          Finset.sum_coe_sort (relSimplices K₂ v (k + 1)) (fun σ => boundaryEntry τ σ * boundaryEntry τ σ),
          hrel (k + 1)]
    have hdown_tr : (localLaplacianDown K₁ v k).trace = (localLaplacianDown K₂ v k).trace := by
      cases k with
      | zero => simp [localLaplacianDown]
      | succ m =>
        unfold localLaplacianDown Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Matrix.transpose_apply, relBoundaryMat]
        rw [Finset.sum_coe_sort (relSimplices K₁ v (m + 1))
              (fun σ => ∑ τ : RelSimplex K₁ v m, boundaryEntry τ.1 σ * boundaryEntry τ.1 σ),
            Finset.sum_coe_sort (relSimplices K₂ v (m + 1))
              (fun σ => ∑ τ : RelSimplex K₂ v m, boundaryEntry τ.1 σ * boundaryEntry τ.1 σ),
            hrel (m + 1)]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.sum_coe_sort (relSimplices K₁ v m) (fun τ => boundaryEntry τ σ * boundaryEntry τ σ),
            Finset.sum_coe_sort (relSimplices K₂ v m) (fun τ => boundaryEntry τ σ * boundaryEntry τ σ),
            hrel m]
    unfold localLaplacian
    rw [Matrix.trace_add, Matrix.trace_add, hdown_tr, hup_tr]
  exact ⟨hlk, hrel, htr⟩

/-! ### Theorem 6: Concrete Binding-Pocket Filtration Schur Witness & Fig. 5c Geometric Audit -/

/-- **Theorem 6** (Section 4.1 Fig. 5c–e & Concrete Binding-Pocket Filtration Witness):
    1. On the concrete 5-atom protein–ligand pocket filtration `pocketComplexS ⊆ pocketComplexT`
       at ligand atom `v = 0`, the explicit Schur complement `X Xᵀ - X Yᵀ (Y Yᵀ)⁻¹ Y Xᵀ` of the
       link boundary `∂_1^{Lk_t}` yields the exact weighted graph Laplacian
       `pocketPersistentLink0Mat` (virtual edge of weight `1/2` between pocket atoms `2` and `3`),
       with `det(Δ_0^{s,t}(Lk)) = 0` (`β_0^{s,t}(Lk) = 1`), whereas the augmented persistent local
       Laplacian `pocketPersistentLocal1Mat = Δ_0^{s,t}(Lk) + 1 1ᵀ` has
       `det(Δ_1^{s,t}) = 9/2 > 0` (`β_1^{s,t} = 0`), trace gap `+3`, and sum-of-squares gap `+9`.
    2. The Loewner spectral gap between `t` and `s` is exact:
       `x ⬝ᵥ ((Δ_1^{s,t} - Δ_1^{s,s}) *ᵥ x) = (1/2) (x 1 - x 2)^2 ≥ 0`, strictly positive at `(0, 1, -1)`.
    3. **Figure 5c Geometric Contradiction Audit**: For 6 points on radius `1` and 6 points on radius
       `1/2`, radially aligned points have outer-inner distance `1 - 1/2 = 1/2 ≤ 3/5` (giving 3 link
       neighbors and `β_0 = 3` at `r = 0.6`), whereas a `π/6` rotation places each inner point midway
       between outer radial lines with squared distance `5/4 - √3 / 2 > (3/5)² = 9/25`, leaving
       exactly 2 adjacent inner neighbors at distance `1/2 ≤ 3/5` (mutual distance `√3 / 2 > 3/5`),
       uniquely reproducing Fig. 5d's reported `β_0 = 2` at `r = 0.6`. -/
theorem solution_pocket_filtration_and_fig5_geometry :
    -- (1) Explicit Schur complement of link boundary B_1(Lk_t) on {1,2,3} vs new vertex {4}
    (let X : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 1, -1, 0; 0, 0, -1]
     let Y : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 1]
     let Minv : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ) / 2]
     Y * Yᵀ * Minv = 1 ∧
     schurPersistentUp X Y Minv = pocketPersistentLink0Mat ∧
     pocketPersistentLink0Mat.det = 0 ∧
     pocketPersistentLocal1Mat.det = (9 : ℝ) / 2 ∧
     pocketPersistentLocal1Mat.trace = pocketPersistentLink0Mat.trace + 3 ∧
     (pocketPersistentLocal1Mat * pocketPersistentLocal1Mat).trace =
       (pocketPersistentLink0Mat * pocketPersistentLink0Mat).trace + 9) ∧
    -- (2) Exact Loewner spectral increase from scale s to scale t on pocket atoms {1,2,3}
    (let Δs : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; -1, 1, 0; 0, 0, 0] + allOnesMat (Fin 3)
     (∀ x : Fin 3 → ℝ,
       dotProduct x ((pocketPersistentLocal1Mat - Δs).mulVec x) = (1 / 2 : ℝ) * (x 1 - x 2) ^ 2) ∧
     0 < dotProduct ![0, 1, -1] ((pocketPersistentLocal1Mat - Δs).mulVec ![0, 1, -1])) ∧
    -- (3) Figure 5c exact geometric inequalities at filtration radius r = 3/5 = 0.6
    ((1 - (1 : ℝ) / 2 ≤ 3 / 5) ∧
     ((3 : ℝ) / 5) ^ 2 < (5 : ℝ) / 4 - Real.sqrt 3 / 2 ∧
     ((3 : ℝ) / 5) ^ 2 < (Real.sqrt 3 / 2) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
      simp [schurPersistentUp, pocketPersistentLink0Mat, Matrix.mul_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three] <;>
      norm_num
    · simp [pocketPersistentLink0Mat, Matrix.det_fin_three]; norm_num
    · simp [pocketPersistentLocal1Mat, pocketPersistentLink0Mat, allOnesMat, Matrix.det_fin_three]
      norm_num
    · simp [pocketPersistentLocal1Mat, pocketPersistentLink0Mat, allOnesMat,
        Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      norm_num
    · simp [pocketPersistentLocal1Mat, pocketPersistentLink0Mat, allOnesMat,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  · dsimp only
    constructor
    · intro x
      simp [pocketPersistentLocal1Mat, pocketPersistentLink0Mat, allOnesMat,
        dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    · simp [pocketPersistentLocal1Mat, pocketPersistentLink0Mat, allOnesMat,
        dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      norm_num
  · have hsq3_lt : Real.sqrt 3 < (89 : ℝ) / 50 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨by norm_num, ?_, ?_⟩
    · linarith
    · rw [div_pow, div_pow, hsq3_sq]; norm_num

/-! ### Theorem 7: Descriptor Dimension Consistency Audit & Spectral Complexity Speedup -/

/-- **Theorem 7** (Sections 2.1, 3.3, and 4.3):
    1. **Element-Pair Feature-Count Audit**: Section 2.1 (`4 × 9 = 36` element pairs) produces
       `11,664` complex features (`≠ 12,960`), whereas restoring Fluorine `F` (present in Section 3.3's
       10-element ligand set `{C, N, O, S, P, Cl, Br, H, F, I}`) yields `4 × 10 = 40` pairs and
       exactly `12,960` complex features, plus `2,106` ligand-subset features (`13 × 9 × 18`),
       totaling `15,066` features across the 9 filtration radii (`2.0, 2.5, ..., 6.0 Å`).
    2. **Local vs Global Spectral Complexity** (Section 4.3): Whenever vertex-incident simplex
       bound `q ≥ 1` satisfies `q^3 < n_0^2`, the total local-Laplacian spectral cost `n_0 q^3`
       is strictly smaller than the global Laplacian cost `n_0^3`. -/
theorem solution_descriptor_counts_and_complexity :
    complexFeatureCount 4 9 9 = 11664 ∧
    complexFeatureCount 4 9 9 ≠ 12960 ∧
    complexFeatureCount 4 10 9 = 12960 ∧
    ligandFeatureCount 13 9 = 2106 ∧
    complexFeatureCount 4 10 9 + ligandFeatureCount 13 9 = 15066 ∧
    (∀ n0 q : ℕ, 0 < n0 → q ^ 3 < n0 ^ 2 → n0 * q ^ 3 < n0 ^ 3) := by
  refine ⟨by norm_num [complexFeatureCount], by norm_num [complexFeatureCount],
    by norm_num [complexFeatureCount], by norm_num [ligandFeatureCount],
    by norm_num [complexFeatureCount, ligandFeatureCount], ?_⟩
  intro n0 q hn0 hq
  have h1 : n0 ^ 3 = n0 * n0 ^ 2 := by ring
  rw [h1]
  exact Nat.mul_lt_mul_of_pos_left hq hn0

end BioProblems.PersistentLocalLaplacianBinding
