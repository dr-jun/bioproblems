import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Persistent Local Laplacian Prediction of Protein–Ligand Binding Affinities

Formalizes the mathematical framework of Jian Liu & Hongsong Feng (2026),
*Persistent Local Laplacian Prediction of Protein–Ligand Binding Affinities*,
Journal of Chemical Information and Modeling 66(18), 11767–11777
(`DOI:10.1021/acs.jcim.6c02460`, `PMID:42906032`, `PMC13625961`), Section 3.2
(unnumbered Eqs. 1–7), Section 3.3, Section 4.1 (Fig. 5c–e), and Section 4.3:

1. **Simplicial, Relative, and Link Chain Complexes**:
   Defines finite abstract simplicial complexes `K` on vertex set `Fin N`, the vertex-deleted
   subcomplex `K \ {v}`, the link complex `Lk_K(v)`, the relative simplex spaces
   `C_k(K, K \ {v})`, and oriented boundary operators `∂_k` and `∂̄_k`.
2. **Combinatorial, Local, and Link Laplacians** (Section 3.2, Eqs. 1–2):
   Defines `Δ_k = ∂_k* ∂_k + ∂_{k+1} ∂_{k+1}*` and the local Laplacian
   `Δ_k^{K,v} = ∂̄_k* ∂̄_k + ∂̄_{k+1} ∂̄_{k+1}*` on `C_k(K, K \ {v})`.
3. **Signed Cone Isometry and Degree-1 Augmentation Defect**:
   Defines the signed cone map `Φ_{k+1} : C_k(Lk_K(v)) → C_{k+1}(K, K \ {v})` and the
   augmented 0-dimensional link Laplacian `Δ̃_0(Lk_K(v)) = Δ_0(Lk_K(v)) + 1 1ᵀ`.
   (In `Proofs`, we prove exact unitary equivalence for `k ≥ 2`, while auditing the published
   degree-`k = 1` claim: `Δ_1^{K,v}` is unitarily equivalent to the augmented link Laplacian
   `Δ̃_0(Lk_K(v))`, NOT the unreduced graph Laplacian `Δ_0(Lk_K(v))`, shifting trace by `+n`,
   sum of squared eigenvalues by `+n²`, and nullity by `-1` whenever `n = |V(Lk_K(v))| ≥ 1`.)
4. **Persistent Local and Persistent Link Laplacians** (Section 3.2, Eqs. 3–7):
   Defines the persistent chain subspace `C_{k+1}^{s,t} = ker Y` and persistent Laplacian
   operators `Δ_k^{s,t}(K_•; v)` and `Δ_k^{s,t}(Lk_{K_•}(v))` for nested complexes `K_s ⊆ K_t`,
   together with the exact Schur-complement matrix formula `X Xᵀ - X Yᵀ (Y Yᵀ)⁻¹ Y Xᵀ`.
5. **Concrete Protein–Ligand Binding-Pocket Filtration & Feature-Dimension Formulas**:
   Provides an explicit 5-atom pocket filtration `pocketComplexS ⊆ pocketComplexT` around a
   ligand atom `v = 0` (demonstrating a Schur-complement virtual edge of weight `1/2`, strict
   persistent Betti drop, and the degree-1 rank-1 augmentation gap), plus exact descriptor
   dimension formulas auditing Section 2.1 (`36` pairs) vs Section 3.3 (`40` pairs, `12,960 + 2,106 = 15,066`).
-/

namespace BioProblems.PersistentLocalLaplacianBinding

open scoped Matrix

noncomputable section

/-- A finite abstract simplicial complex on vertex set `Fin N`: a finite collection of
    nonempty vertex subsets closed under taking nonempty faces. -/
structure SimplicialComplex (N : ℕ) where
  simplices : Finset (Finset (Fin N))
  nonempty_of_mem : ∀ s ∈ simplices, s.Nonempty
  down_closed : ∀ s ∈ simplices, ∀ t ⊆ s, t.Nonempty → t ∈ simplices

/-- Inclusion of simplicial complexes `Ks ⊆ Kt` (filtration step `K_s ⊆ K_t`, Section 3.2 Eq. 3). -/
def IsSubcomplex {N : ℕ} (Ks Kt : SimplicialComplex N) : Prop :=
  Ks.simplices ⊆ Kt.simplices

/-- Maximal subcomplex `L = K \ {v}` not containing vertex `v` (Section 3.2). -/
def subcomplexWithout {N : ℕ} (K : SimplicialComplex N) (v : Fin N) : SimplicialComplex N where
  simplices := K.simplices.filter (fun s => v ∉ s)
  nonempty_of_mem := by
    intro s hs
    exact K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
  down_closed := by
    intro s hs t hts htne
    rcases Finset.mem_filter.mp hs with ⟨hsK, hvns⟩
    refine Finset.mem_filter.mpr ⟨K.down_closed s hsK t hts htne, ?_⟩
    intro hvt
    exact hvns (hts hvt)

/-- Link subcomplex `Lk_K(v) = { σ ∈ K | v ∉ σ ∧ σ ∪ {v} ∈ K }` (Section 3.2). -/
def linkComplex {N : ℕ} (K : SimplicialComplex N) (v : Fin N) : SimplicialComplex N where
  simplices := K.simplices.filter (fun s => v ∉ s ∧ insert v s ∈ K.simplices)
  nonempty_of_mem := by
    intro s hs
    exact K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
  down_closed := by
    intro s hs t hts htne
    rcases Finset.mem_filter.mp hs with ⟨hsK, hvns, hinsK⟩
    have hvnt : v ∉ t := fun h => hvns (hts h)
    have hsub : insert v t ⊆ insert v s := Finset.insert_subset_insert v hts
    have hins_ne : (insert v t).Nonempty := ⟨v, Finset.mem_insert_self v t⟩
    exact Finset.mem_filter.mpr
      ⟨K.down_closed s hsK t hts htne, hvnt, K.down_closed _ hinsK _ hsub hins_ne⟩

/-- The set of all simplices of `K` containing vertex `v` (open star of `v`). -/
def openStar {N : ℕ} (K : SimplicialComplex N) (v : Fin N) : Finset (Finset (Fin N)) :=
  K.simplices.filter (fun s => v ∈ s)

/-- `k`-simplices of `K` (vertex subsets of cardinality `k + 1`). -/
def simplicesOfDim {N : ℕ} (K : SimplicialComplex N) (k : ℕ) : Finset (Finset (Fin N)) :=
  K.simplices.filter (fun s => s.card = k + 1)

/-- Type of `k`-simplices of `K`, indexing the standard orthonormal basis of `C_k(K)`. -/
abbrev Simplex {N : ℕ} (K : SimplicialComplex N) (k : ℕ) :=
  { s : Finset (Fin N) // s ∈ simplicesOfDim K k }

/-- Relative `k`-simplices of `(K, K \ {v})`: `k`-simplices of `K` containing `v`. -/
def relSimplices {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Finset (Finset (Fin N)) :=
  (simplicesOfDim K k).filter (fun s => v ∈ s)

/-- Type of relative `k`-simplices indexing the standard orthonormal basis of `C_k(K, K \ {v})`. -/
abbrev RelSimplex {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :=
  { s : Finset (Fin N) // s ∈ relSimplices K v k }

/-- Type of `k`-simplices of the link complex `Lk_K(v)`. -/
abbrev LinkSimplex {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :=
  Simplex (linkComplex K v) k

/-- Position index of vertex `u` in sorted simplex `s`: number of elements of `s` strictly `< u`. -/
def posIn {N : ℕ} (u : Fin N) (s : Finset (Fin N)) : ℕ :=
  (s.filter (fun w => w < u)).card

/-- Oriented face incidence sign `(-1)^(posIn u s)` for deleting vertex `u` from simplex `s`. -/
def faceSign {N : ℕ} (u : Fin N) (s : Finset (Fin N)) : ℝ :=
  (-1 : ℝ) ^ posIn u s

/-- Oriented simplicial boundary matrix entry `⟨τ, ∂ σ⟩` between a `k`-simplex `τ` and a
    `(k + 1)`-simplex `σ`. Equals `faceSign u σ` when `τ = σ.erase u` for `u ∈ σ`, else `0`. -/
def boundaryEntry {N : ℕ} (τ σ : Finset (Fin N)) : ℝ :=
  ∑ u ∈ σ, if σ.erase u = τ then faceSign u σ else 0

/-- Simplicial boundary matrix `∂_{k+1} : C_{k+1}(K) → C_k(K)`. -/
def boundaryMat {N : ℕ} (K : SimplicialComplex N) (k : ℕ) :
    Matrix (Simplex K k) (Simplex K (k + 1)) ℝ :=
  fun τ σ => boundaryEntry τ.1 σ.1

/-- Relative boundary matrix `∂̄_{k+1} : C_{k+1}(K, K \ {v}) → C_k(K, K \ {v})`. -/
def relBoundaryMat {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (RelSimplex K v k) (RelSimplex K v (k + 1)) ℝ :=
  fun τ σ => boundaryEntry τ.1 σ.1

/-- Down-Laplacian component `∂_kᵀ ∂_k` of `K` (zero at `k = 0`). -/
def laplacianDown {N : ℕ} (K : SimplicialComplex N) : (k : ℕ) → Matrix (Simplex K k) (Simplex K k) ℝ
  | 0 => 0
  | k + 1 => (boundaryMat K k)ᵀ * boundaryMat K k

/-- Up-Laplacian component `∂_{k+1} ∂_{k+1}ᵀ` of `K`. -/
def laplacianUp {N : ℕ} (K : SimplicialComplex N) (k : ℕ) :
    Matrix (Simplex K k) (Simplex K k) ℝ :=
  boundaryMat K k * (boundaryMat K k)ᵀ

/-- Combinatorial `k`-Laplacian `Δ_k = ∂_k* ∂_k + ∂_{k+1} ∂_{k+1}*` (Section 3.2, Eq. 1). -/
def laplacian {N : ℕ} (K : SimplicialComplex N) (k : ℕ) :
    Matrix (Simplex K k) (Simplex K k) ℝ :=
  laplacianDown K k + laplacianUp K k

/-- Down-Laplacian component `∂̄_kᵀ ∂̄_k` of the local Laplacian at `v` (zero at `k = 0`). -/
def localLaplacianDown {N : ℕ} (K : SimplicialComplex N) (v : Fin N) :
    (k : ℕ) → Matrix (RelSimplex K v k) (RelSimplex K v k) ℝ
  | 0 => 0
  | k + 1 => (relBoundaryMat K v k)ᵀ * relBoundaryMat K v k

/-- Up-Laplacian component `∂̄_{k+1} ∂̄_{k+1}ᵀ` of the local Laplacian at `v`. -/
def localLaplacianUp {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (RelSimplex K v k) (RelSimplex K v k) ℝ :=
  relBoundaryMat K v k * (relBoundaryMat K v k)ᵀ

/-- Local `k`-Laplacian at vertex `v`: `Δ_k^{K,v} = ∂̄_k* ∂̄_k + ∂̄_{k+1} ∂̄_{k+1}*`
    (Section 3.2, Eq. 2). -/
def localLaplacian {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (RelSimplex K v k) (RelSimplex K v k) ℝ :=
  localLaplacianDown K v k + localLaplacianUp K v k

/-- Unreduced `k`-dimensional link Laplacian `Δ_k(Lk_K(v))` (Section 3.2, Eq. 7 at `s = t`). -/
def linkLaplacian {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (LinkSimplex K v k) (LinkSimplex K v k) ℝ :=
  laplacian (linkComplex K v) k

/-- All-ones rank-1 matrix `1 1ᵀ` on finite index type `ι`. -/
def allOnesMat (ι : Type*) : Matrix ι ι ℝ :=
  fun _ _ => 1

/-- Augmented (reduced) 0-dimensional link Laplacian `Δ̃_0(Lk_K(v)) = Δ_0(Lk_K(v)) + 1 1ᵀ`. -/
def augmentedLinkLaplacian0 {N : ℕ} (K : SimplicialComplex N) (v : Fin N) :
    Matrix (LinkSimplex K v 0) (LinkSimplex K v 0) ℝ :=
  linkLaplacian K v 0 + allOnesMat (LinkSimplex K v 0)

/-- Signed cone matrix `Φ_{k+1} : C_k(Lk_K(v)) → C_{k+1}(K, K \ {v})`, mapping each link
    `k`-simplex `σ` to `faceSign v (insert v σ) • (insert v σ)`. -/
def coneMat {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (RelSimplex K v (k + 1)) (LinkSimplex K v k) ℝ :=
  fun τ σ => if τ.1 = insert v σ.1 then faceSign v τ.1 else 0

/-- Euclidean linear operator associated with `localLaplacian K v k`. -/
def localLaplacianOp {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    EuclideanSpace ℝ (RelSimplex K v k) →ₗ[ℝ] EuclideanSpace ℝ (RelSimplex K v k) :=
  Matrix.toEuclideanLin (localLaplacian K v k)

/-- Euclidean linear operator associated with `linkLaplacian K v k`. -/
def linkLaplacianOp {N : ℕ} (K : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    EuclideanSpace ℝ (LinkSimplex K v k) →ₗ[ℝ] EuclideanSpace ℝ (LinkSimplex K v k) :=
  Matrix.toEuclideanLin (linkLaplacian K v k)

/-! ### Persistent Combinatorial / Local / Link Laplacians (Section 3.2, Eqs. 3–7) -/

/-- General persistent up-boundary operator `∂_{k+1}^{s,t}` obtained by restricting `X`
    (the `C_k^s`-block of `∂_{k+1}^t`) to the persistent chain subspace `C_{k+1}^{s,t} = ker Y`. -/
def persistentUpBoundary {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (X : E₂ →ₗ[ℝ] E₁) (Y : E₂ →ₗ[ℝ] E₃) :
    (LinearMap.ker Y) →ₗ[ℝ] E₁ :=
  X.comp (LinearMap.ker Y).subtype

/-- General persistent combinatorial Laplacian operator
    `Δ^{s,t} = D^* D + (∂^{s,t}) (∂^{s,t})^*` on finite-dimensional Euclidean chain space `E₁`. -/
def persistentLaplacianOp {E₀ E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    (D : E₁ →ₗ[ℝ] E₀) (X : E₂ →ₗ[ℝ] E₁) (Y : E₂ →ₗ[ℝ] E₃) :
    E₁ →ₗ[ℝ] E₁ :=
  let up := persistentUpBoundary X Y
  (LinearMap.adjoint D).comp D + up.comp (LinearMap.adjoint up)

/-- Explicit Schur-complement matrix formula `X Xᵀ - X Yᵀ M Y Xᵀ` for the persistent
    up-Laplacian when `Y Yᵀ` is invertible with inverse `M`. -/
def schurPersistentUp {m q r : Type*} [Fintype q] [Fintype r]
    (X : Matrix m q ℝ) (Y : Matrix r q ℝ) (Minv : Matrix r r ℝ) :
    Matrix m m ℝ :=
  X * Xᵀ - X * Yᵀ * Minv * Y * Xᵀ

/-- Complement relative `k`-simplices newly born in `Kt` relative to `Ks`:
    `relSimplices Kt v k \ relSimplices Ks v k`. -/
def newRelSimplices {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Finset (Finset (Fin N)) :=
  (relSimplices Kt v k) \ (relSimplices Ks v k)

/-- Type of newly born relative `k`-simplices in `Kt` outside `Ks`. -/
abbrev NewRelSimplex {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) (k : ℕ) :=
  { s : Finset (Fin N) // s ∈ newRelSimplices Ks Kt v k }

/-- `C_k^s`-row block `X` of the relative boundary `∂̄_{k+1}^t : C_{k+1}(K_t, K_t\{v}) → C_k(K_s, K_s\{v})`. -/
def relBoundaryBlockX {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (RelSimplex Ks v k) (RelSimplex Kt v (k + 1)) ℝ :=
  fun τ σ => boundaryEntry τ.1 σ.1

/-- `(C_k^t \ C_k^s)`-row block `Y` of the relative boundary `∂̄_{k+1}^t`. -/
def relBoundaryBlockY {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    Matrix (NewRelSimplex Ks Kt v k) (RelSimplex Kt v (k + 1)) ℝ :=
  fun τ σ => boundaryEntry τ.1 σ.1

/-- Complement `k`-simplices newly born in `Kt` relative to `Ks`. -/
def newSimplices {N : ℕ} (Ks Kt : SimplicialComplex N) (k : ℕ) : Finset (Finset (Fin N)) :=
  (simplicesOfDim Kt k) \ (simplicesOfDim Ks k)

/-- Type of newly born `k`-simplices in `Kt` outside `Ks`. -/
abbrev NewSimplex {N : ℕ} (Ks Kt : SimplicialComplex N) (k : ℕ) :=
  { s : Finset (Fin N) // s ∈ newSimplices Ks Kt k }

/-- `C_k^s`-row block `X` of the simplicial boundary `∂_{k+1}^t : C_{k+1}(K_t) → C_k(K_s)`. -/
def boundaryBlockX {N : ℕ} (Ks Kt : SimplicialComplex N) (k : ℕ) :
    Matrix (Simplex Ks k) (Simplex Kt (k + 1)) ℝ :=
  fun τ σ => boundaryEntry τ.1 σ.1

/-- `(C_k^t \ C_k^s)`-row block `Y` of the simplicial boundary `∂_{k+1}^t`. -/
def boundaryBlockY {N : ℕ} (Ks Kt : SimplicialComplex N) (k : ℕ) :
    Matrix (NewSimplex Ks Kt k) (Simplex Kt (k + 1)) ℝ :=
  fun τ σ => boundaryEntry τ.1 σ.1

/-- `(s, t)`-persistent local Laplacian operator `Δ_k^{s,t}(K_•; v)` on `C_k(K_s, K_s \ {v})`
    (Section 3.2, Eq. 5). -/
def persistentLocalLaplacianOp {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) :
    (k : ℕ) → EuclideanSpace ℝ (RelSimplex Ks v k) →ₗ[ℝ] EuclideanSpace ℝ (RelSimplex Ks v k)
  | 0 =>
      persistentLaplacianOp
        (0 : EuclideanSpace ℝ (RelSimplex Ks v 0) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0))
        (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v 0))
        (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v 0))
  | k + 1 =>
      persistentLaplacianOp
        (Matrix.toEuclideanLin (relBoundaryMat Ks v k))
        (Matrix.toEuclideanLin (relBoundaryBlockX Ks Kt v (k + 1)))
        (Matrix.toEuclideanLin (relBoundaryBlockY Ks Kt v (k + 1)))

/-- `(s, t)`-persistent simplicial Laplacian operator `Δ_k^{s,t}(K_•)` on `C_k(K_s)`. -/
def persistentSimplicialLaplacianOp {N : ℕ} (Ks Kt : SimplicialComplex N) :
    (k : ℕ) → EuclideanSpace ℝ (Simplex Ks k) →ₗ[ℝ] EuclideanSpace ℝ (Simplex Ks k)
  | 0 =>
      persistentLaplacianOp
        (0 : EuclideanSpace ℝ (Simplex Ks 0) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0))
        (Matrix.toEuclideanLin (boundaryBlockX Ks Kt 0))
        (Matrix.toEuclideanLin (boundaryBlockY Ks Kt 0))
  | k + 1 =>
      persistentLaplacianOp
        (Matrix.toEuclideanLin (boundaryMat Ks k))
        (Matrix.toEuclideanLin (boundaryBlockX Ks Kt (k + 1)))
        (Matrix.toEuclideanLin (boundaryBlockY Ks Kt (k + 1)))

/-- `(s, t)`-persistent link Laplacian operator `Δ_k^{s,t}(Lk_{K_•}(v))` (Section 3.2, Eq. 7). -/
def persistentLinkLaplacianOp {N : ℕ} (Ks Kt : SimplicialComplex N) (v : Fin N) (k : ℕ) :
    EuclideanSpace ℝ (LinkSimplex Ks v k) →ₗ[ℝ] EuclideanSpace ℝ (LinkSimplex Ks v k) :=
  persistentSimplicialLaplacianOp (linkComplex Ks v) (linkComplex Kt v) k

/-! ### Descriptor Feature Counts (Sections 2.1 & 3.3) -/

/-- Number of protein–ligand complex PLL features: `nProt * nLig` element pairs times
    `nRadii` filtration radii times `36` (`9` per-atom eigenvalue stats × `2` group aggregates × `2` groups). -/
def complexFeatureCount (nProt nLig nRadii : ℕ) : ℕ :=
  nProt * nLig * nRadii * 36

/-- Number of ligand-specific PLL features: `nSubsets` element subsets times `nRadii` radii
    times `18` (`9` per-atom eigenvalue stats × `2` aggregates). -/
def ligandFeatureCount (nSubsets nRadii : ℕ) : ℕ :=
  nSubsets * nRadii * 18

/-! ### Concrete 5-Atom Protein–Ligand Binding-Pocket Filtration Witness -/

/-- Helper to construct a downward-closed simplicial complex from a finite list of maximal faces. -/
def complexOfMaximal {N : ℕ} (facets : Finset (Finset (Fin N))) : SimplicialComplex N where
  simplices := facets.biUnion (fun f => f.powerset.filter Finset.Nonempty)
  nonempty_of_mem := by
    intro s hs
    rcases Finset.mem_biUnion.mp hs with ⟨f, _, hsf⟩
    exact (Finset.mem_filter.mp hsf).2
  down_closed := by
    intro s hs t hts htne
    rcases Finset.mem_biUnion.mp hs with ⟨f, hf, hsf⟩
    have hsf' : s ⊆ f := Finset.mem_powerset.mp (Finset.mem_filter.mp hsf).1
    exact Finset.mem_biUnion.mpr
      ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans hsf'), htne⟩⟩

/-- Concrete protein–ligand binding-pocket complex `K_s` at filtration scale `s`:
    ligand pharmacophore atom `v = 0` bound to protein pocket atoms `1, 2, 3` with
    triangle `{0, 1, 2}` and edge `{0, 3}`. Its link `Lk_{K_s}(0)` has 3 vertices `{1, 2, 3}`
    and 1 edge `{1, 2}` (`β_0(Lk_s) = 2`, `β̃_0(Lk_s) = 1`). -/
def pocketComplexS : SimplicialComplex 5 :=
  complexOfMaximal ({({0, 1, 2} : Finset (Fin 5)), ({0, 3} : Finset (Fin 5))} : Finset (Finset (Fin 5)))

/-- Concrete protein–ligand binding-pocket complex `K_t` at larger filtration scale `t > s`:
    adds bridging pocket atom `4` via triangles `{0, 2, 4}` and `{0, 3, 4}`, connecting
    components `{1, 2}` and `{3}` in `Lk_{K_t}(0)` through vertex `4`. -/
def pocketComplexT : SimplicialComplex 5 :=
  complexOfMaximal
    ({({0, 1, 2} : Finset (Fin 5)), ({0, 2, 4} : Finset (Fin 5)),
      ({0, 3, 4} : Finset (Fin 5))} : Finset (Finset (Fin 5)))

/-- Explicit `3 × 3` Schur-complement persistent 0-link Laplacian `Δ_0^{s,t}(Lk)` on `{1, 2, 3}`
    for `pocketComplexS ⊆ pocketComplexT` at `v = 0`: the path `2 -- 4 -- 3` induces a
    virtual edge of weight `1/2` between pocket atoms `2` and `3`. -/
def pocketPersistentLink0Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0;
     -1, (3 : ℝ) / 2, -(1 : ℝ) / 2;
     0, -(1 : ℝ) / 2, (1 : ℝ) / 2]

/-- Explicit `3 × 3` persistent 1-local Laplacian `Δ_1^{s,t}(K_•; 0) = Δ_0^{s,t}(Lk) + 1 1ᵀ`. -/
def pocketPersistentLocal1Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  pocketPersistentLink0Mat + allOnesMat (Fin 3)

/-- Concrete non-vacuity witness: the 5-atom binding-pocket complexes form a valid filtration
    `pocketComplexS ⊆ pocketComplexT` containing ligand atom `0`, with `|V(Lk_s(0))| = 3`,
    `|V(Lk_t(0))| = 4`, and exact total PLL descriptor count `12,960 + 2,106 = 15,066`. -/
theorem nonvacuous :
    IsSubcomplex pocketComplexS pocketComplexT ∧
    ({0} : Finset (Fin 5)) ∈ pocketComplexS.simplices ∧
    (simplicesOfDim (linkComplex pocketComplexS 0) 0).card = 3 ∧
    (simplicesOfDim (linkComplex pocketComplexT 0) 0).card = 4 ∧
    complexFeatureCount 4 10 9 + ligandFeatureCount 13 9 = 15066 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    revert s hs
    decide
  · decide
  · decide
  · decide
  · norm_num [complexFeatureCount, ligandFeatureCount]

end

end BioProblems.PersistentLocalLaplacianBinding
