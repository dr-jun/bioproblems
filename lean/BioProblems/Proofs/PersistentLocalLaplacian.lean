import BioProblems.Statements.PersistentLocalLaplacian

/-!
# Verified Proofs for Persistent Local Laplacian Spectral Theory (AI Drug Discovery)

Machine-checked Lean 4 + Mathlib functional-analytic proofs of:
1. Self-adjointness, Rayleigh positive semi-definiteness, eigenvalue nonnegativity, and exact
   Hodge harmonic kernel characterization (`solution_local_laplacian_spectral_properties`).
2. Local–link unitary equivalence `Δ_k^{K,v} ≅ Δ_{k-1}^{Lk_K(v)}` (Theorem 3.3 of Liu & Feng 2026)
   preserving operator action, eigenvalues, and harmonic kernel (`solution_local_link_unitary_equivalence`).
-/

namespace BioProblems.Proofs.PersistentLocalLaplacian

open BioProblems.Statements.PersistentLocalLaplacian
open scoped RealInnerProductSpace

private lemma adjoint_intertwine
    {E F E' F' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    (f : E →ₗ[ℝ] F) (g : E' →ₗ[ℝ] F')
    (UE : E ≃ₗᵢ[ℝ] E') (UF : F ≃ₗᵢ[ℝ] F')
    (hcomm : ∀ z : E, UF (f z) = g (UE z)) (x : F) :
    UE (LinearMap.adjoint f x) = LinearMap.adjoint g (UF x) := by
  apply ext_inner_left ℝ
  intro z'
  calc ⟪z', UE (LinearMap.adjoint f x)⟫
      = ⟪UE (UE.symm z'), UE (LinearMap.adjoint f x)⟫ := by rw [UE.apply_symm_apply]
    _ = ⟪UE.symm z', LinearMap.adjoint f x⟫ := UE.inner_map_map _ _
    _ = ⟪f (UE.symm z'), x⟫ := LinearMap.adjoint_inner_right f (UE.symm z') x
    _ = ⟪UF (f (UE.symm z')), UF x⟫ := (UF.inner_map_map _ _).symm
    _ = ⟪g (UE (UE.symm z')), UF x⟫ := by rw [hcomm]
    _ = ⟪g z', UF x⟫ := by rw [UE.apply_symm_apply]
    _ = ⟪z', LinearMap.adjoint g (UF x)⟫ := (LinearMap.adjoint_inner_right g z' (UF x)).symm

theorem solution_local_laplacian_spectral_properties : TargetLocalLaplacianSpectralProperties := by
  intro C_up C_k C_dn _ _ _ _ _ _ _ _ _ d_up d_dn
  have hray : ∀ x : C_k,
      ⟪localLaplacian d_up d_dn x, x⟫ = ‖LinearMap.adjoint d_up x‖ ^ 2 + ‖d_dn x‖ ^ 2 := by
    intro x
    unfold localLaplacian
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
    rw [← LinearMap.adjoint_inner_right d_up (LinearMap.adjoint d_up x) x,
      LinearMap.adjoint_inner_left d_dn x (d_dn x),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold localLaplacian
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    rw [← LinearMap.adjoint_inner_right d_up (LinearMap.adjoint d_up x) y,
      LinearMap.adjoint_inner_left d_up (LinearMap.adjoint d_up y) x,
      LinearMap.adjoint_inner_left d_dn y (d_dn x),
      ← LinearMap.adjoint_inner_right d_dn x (d_dn y)]
  · intro x
    refine ⟨hray x, ?_⟩
    rw [hray x]
    positivity
  · intro x lam hx heig
    have hnonneg : 0 ≤ ⟪localLaplacian d_up d_dn x, x⟫ := by
      rw [hray x]
      positivity
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonneg
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith
  · intro x
    constructor
    · intro h0
      have hsum : ‖LinearMap.adjoint d_up x‖ ^ 2 + ‖d_dn x‖ ^ 2 = 0 := by
        rw [← hray x, h0, inner_zero_left]
      have h1 : ‖LinearMap.adjoint d_up x‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖LinearMap.adjoint d_up x‖, sq_nonneg ‖d_dn x‖]
      have h2 : ‖d_dn x‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖LinearMap.adjoint d_up x‖, sq_nonneg ‖d_dn x‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
    · rintro ⟨h1, h2⟩
      unfold localLaplacian
      simp [h1, h2]

theorem solution_local_link_unitary_equivalence : TargetLocalLinkUnitaryEquivalence := by
  intro C_up C_k C_dn L_up L_k L_dn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d_up d_dn l_up l_dn
    U_up U_k U_dn h_up h_dn
  have hconj : ∀ x : C_k,
      U_k (localLaplacian d_up d_dn x) = localLaplacian l_up l_dn (U_k x) := by
    intro x
    unfold localLaplacian
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    rw [h_up, adjoint_intertwine d_up l_up U_up U_k h_up x,
      adjoint_intertwine d_dn l_dn U_k U_dn h_dn (d_dn x), h_dn]
  refine ⟨hconj, ?_, ?_⟩
  · intro x lam
    constructor
    · intro h
      rw [← hconj x, h, map_smul]
    · intro h
      apply U_k.injective
      rw [hconj x, h, map_smul]
  · intro x
    constructor
    · intro h
      rw [← hconj x, h, map_zero]
    · intro h
      apply U_k.injective
      rw [hconj x, h, map_zero]

end BioProblems.Proofs.PersistentLocalLaplacian
