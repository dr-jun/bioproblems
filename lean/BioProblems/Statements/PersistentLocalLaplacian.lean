import Mathlib

/-!
# Spectral Self-Adjointness, Hodge Harmonic Kernel, and Local–Link Unitary Equivalence of Persistent Local Laplacians

Source: Jian Liu & Hongsong Feng (2026), *Persistent local Laplacian prediction of protein-ligand
binding affinities*, `arXiv:2603.21503` (`q-bio.BM`, Section 3.2, Definition 3.2 & Theorem 3.3).

In structure-based AI drug discovery, Persistent Local Laplacians (PLL) encode multiscale local
topological and geometric descriptors of protein–ligand binding pockets via the harmonic and
non-harmonic spectra of the combinatorial local Laplacian
`Δ_k^{K,v} = ∂̄_{k+1} ∂̄_{k+1}^* + ∂̄_k^* ∂̄_k` on relative chain spaces `C_k(K, K\{v}; ℝ)`.

We formalize the operator-theoretic backbone of Section 3.2 over arbitrary finite-dimensional real
inner-product chain complexes `(C_{k+1}, C_k, C_{k-1})`:
1. **Self-Adjointness**: `⟪Δ_k x, y⟫ = ⟪x, Δ_k y⟫`.
2. **Rayleigh Energy Decomposition & Positive Semi-Definiteness**:
   `⟪Δ_k x, x⟫ = ‖∂̄_{k+1}^* x‖² + ‖∂̄_k x‖² ≥ 0`, guaranteeing nonnegative real eigenvalues
   (`λ ≥ 0`) for every spectral binding-affinity descriptor.
3. **Exact Hodge Harmonic Kernel Decomposition**: `Δ_k x = 0 ↔ ∂̄_{k+1}^* x = 0 ∧ ∂̄_k x = 0`.
4. **Local–Link Unitary Spectral Equivalence (Theorem 3.3 of Liu & Feng 2026)**: Any isometric
   chain isomorphism `(U_{k+1}, U_k, U_{k-1})` intertwining the relative boundary operators of
   `C_*(K, K\{v})` with the link boundary operators of `C_{*-1}(Lk_K(v))` induces unitary
   conjugacy `U_k ∘ Δ_k^{K,v} = Δ_{k-1}^{Lk_K(v)} ∘ U_k`, exact spectrum equality, and exact
   harmonic-space isomorphism `ker Δ_k^{K,v} ≅ ker Δ_{k-1}^{Lk_K(v)}`.
-/

namespace BioProblems.Statements.PersistentLocalLaplacian

open scoped RealInnerProductSpace

/-- Combinatorial local Laplacian `Δ = d_up ∘ d_up† + d_dn† ∘ d_dn` on a finite-dimensional real
inner-product chain complex `C_up →[d_up] C_k →[d_dn] C_dn` (Definition 3.2, Liu & Feng 2026). -/
noncomputable def localLaplacian
    {C_up C_k C_dn : Type*}
    [NormedAddCommGroup C_up] [InnerProductSpace ℝ C_up] [FiniteDimensional ℝ C_up]
    [NormedAddCommGroup C_k] [InnerProductSpace ℝ C_k] [FiniteDimensional ℝ C_k]
    [NormedAddCommGroup C_dn] [InnerProductSpace ℝ C_dn] [FiniteDimensional ℝ C_dn]
    (d_up : C_up →ₗ[ℝ] C_k) (d_dn : C_k →ₗ[ℝ] C_dn) : C_k →ₗ[ℝ] C_k :=
  d_up.comp (LinearMap.adjoint d_up) + (LinearMap.adjoint d_dn).comp d_dn

/-- Target 1: Self-adjointness, Rayleigh energy decomposition, nonnegativity of real eigenvalues,
and exact Hodge harmonic kernel characterization of the local Laplacian. -/
def TargetLocalLaplacianSpectralProperties : Prop :=
  ∀ {C_up C_k C_dn : Type}
    [NormedAddCommGroup C_up] [InnerProductSpace ℝ C_up] [FiniteDimensional ℝ C_up]
    [NormedAddCommGroup C_k] [InnerProductSpace ℝ C_k] [FiniteDimensional ℝ C_k]
    [NormedAddCommGroup C_dn] [InnerProductSpace ℝ C_dn] [FiniteDimensional ℝ C_dn]
    (d_up : C_up →ₗ[ℝ] C_k) (d_dn : C_k →ₗ[ℝ] C_dn),
    (∀ x y : C_k, ⟪localLaplacian d_up d_dn x, y⟫ = ⟪x, localLaplacian d_up d_dn y⟫) ∧
    (∀ x : C_k,
      ⟪localLaplacian d_up d_dn x, x⟫ = ‖LinearMap.adjoint d_up x‖ ^ 2 + ‖d_dn x‖ ^ 2 ∧
      0 ≤ ⟪localLaplacian d_up d_dn x, x⟫) ∧
    (∀ (x : C_k) (lam : ℝ), x ≠ 0 → localLaplacian d_up d_dn x = lam • x → 0 ≤ lam) ∧
    (∀ x : C_k, localLaplacian d_up d_dn x = 0 ↔ LinearMap.adjoint d_up x = 0 ∧ d_dn x = 0)

/-- Target 2: Unitary equivalence between the local Laplacian `Δ_k^{K,v}` and link Laplacian
`Δ_{k-1}^{Lk_K(v)}` (Theorem 3.3, Liu & Feng 2026), preserving operator action, spectrum, and
harmonic kernel. -/
def TargetLocalLinkUnitaryEquivalence : Prop :=
  ∀ {C_up C_k C_dn L_up L_k L_dn : Type}
    [NormedAddCommGroup C_up] [InnerProductSpace ℝ C_up] [FiniteDimensional ℝ C_up]
    [NormedAddCommGroup C_k] [InnerProductSpace ℝ C_k] [FiniteDimensional ℝ C_k]
    [NormedAddCommGroup C_dn] [InnerProductSpace ℝ C_dn] [FiniteDimensional ℝ C_dn]
    [NormedAddCommGroup L_up] [InnerProductSpace ℝ L_up] [FiniteDimensional ℝ L_up]
    [NormedAddCommGroup L_k] [InnerProductSpace ℝ L_k] [FiniteDimensional ℝ L_k]
    [NormedAddCommGroup L_dn] [InnerProductSpace ℝ L_dn] [FiniteDimensional ℝ L_dn]
    (d_up : C_up →ₗ[ℝ] C_k) (d_dn : C_k →ₗ[ℝ] C_dn)
    (l_up : L_up →ₗ[ℝ] L_k) (l_dn : L_k →ₗ[ℝ] L_dn)
    (U_up : C_up ≃ₗᵢ[ℝ] L_up) (U_k : C_k ≃ₗᵢ[ℝ] L_k) (U_dn : C_dn ≃ₗᵢ[ℝ] L_dn),
    (∀ z : C_up, U_k (d_up z) = l_up (U_up z)) →
    (∀ x : C_k, U_dn (d_dn x) = l_dn (U_k x)) →
    (∀ x : C_k, U_k (localLaplacian d_up d_dn x) = localLaplacian l_up l_dn (U_k x)) ∧
    (∀ (x : C_k) (lam : ℝ),
      localLaplacian d_up d_dn x = lam • x ↔
        localLaplacian l_up l_dn (U_k x) = lam • U_k x) ∧
    (∀ x : C_k, localLaplacian d_up d_dn x = 0 ↔ localLaplacian l_up l_dn (U_k x) = 0)

/-- Non-vacuity witness: a concrete 1-edge protein–ligand contact chain complex
`ℝ →[id] ℝ →[0] ℝ` (representing a single contact edge incident to vertex `v`, where
`Δ₀ = ∂₁ ∂₁* = 1 • id`, matching `deg v = 1` in Theorem 3.3). -/
theorem nonvacuous :
    ∃ (d_up : ℝ →ₗ[ℝ] ℝ) (d_dn : ℝ →ₗ[ℝ] ℝ), localLaplacian d_up d_dn 1 = 1 := by
  refine ⟨LinearMap.id, 0, ?_⟩
  unfold localLaplacian
  simp

end BioProblems.Statements.PersistentLocalLaplacian
