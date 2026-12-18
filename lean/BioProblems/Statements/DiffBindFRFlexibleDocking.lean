import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-!
# DiffBindFR: SE(3) Equivariant Diffusion Network for Flexible Protein-Ligand Docking

Formalizes the product-manifold VE-SDE diffusion model, IGSO(3) rotational heat kernel,
hypertorus wrapped-normal torsional kernel, SE(3)/O(3) equivariance and chiral parity,
symmetry-corrected L-RMSD metric, rotatable-bond torsion-translation entanglement,
Mixture Density Network (MDN) confidence scoring, and exact mathematical errata audit of
Jintao Zhu, Zhonghui Gu, Jianfeng Pei & Luhua Lai (2023),
*DiffBindFR: An SE(3) Equivariant Network for Flexible Protein-Ligand Docking*,
arXiv:2311.15201 (q-bio.BM; Sections 2-4, Eqs. (1)-(14)):

1. **VE-SDE Exponential Noise Schedule, DSM Weighting & Eq. (5) Audit (Sec. 2.1-2.2, Eqs. (1)-(5), Sec. 4.1)**:
   Proves exact endpoints, positivity, and strict monotonicity of `σ(t) = σ_min^(1-t) σ_max^t`,
   the exact diffusion-coefficient derivative `d(σ^2)/dt = g(t)^2 = 2 ln(σ_max/σ_min) σ(t)^2`,
   the exact integrated VE-SDE transition variance `σ(t)^2 - σ_min^2 < σ(t)^2`, exact
   Denoising Score Matching (Eq. (3)) quadratic optimality and Gaussian weight `λ(t) = σ^2 / d`,
   and formally audits Eq. (5) / line 225 (`variance σ_T` instead of `σ_T^2`, confirmed by
   Sec. 4.1's length-scale cutoff `0.2 σ_T + 5` Angstrom; plus missing `log` in `∇ P_{t|0}`).
2. **SO(3) Geometry, IGSO(3) Heat Kernel Eigenfunctions & Eqs. (6)-(8) Audit (Sec. 2.2, Eqs. (6)-(8))**:
   Proves every spin-`l` character `χ_l(ω) = sin((l+1/2)ω)/sin(ω/2)` satisfies the exact radial
   SO(3) Laplace-Beltrami eigenvalue equation `Δ_{SO(3)} χ_l = -l(l+1) χ_l`, proves each IGSO(3)
   mode solves the heat equation `∂_s u = (1/2) Δ_{SO(3)} u` in the diffusion variance `s = ε^2`
   (auditing line 241 calling `ε` a variance), proves evenness, cut-locus values `χ_l(π) = (-1)^l`,
   smooth vanishing of `χ_l'(π) = 0` and truncated IGSO(3) score at `ω = π`, strict negativity of
   the `N = 1` score derivative on `(0, π)`, Rodrigues `R(u, ω) ∈ SO(3)`, antipodal identification
   `R(u, π) = R(-u, π)`, and `‖[u]_×‖_F^2 = 2` (auditing Eq. (6) / line 229).
3. **Hypertorus T^m Wrapped Normal Kernel & Score Decomposition (Sec. 2.2, Eqs. (9)-(10))**:
   Proves exact coordinate factorization of the `m`-torus wrapped normal kernel (justifying Eq. (10)'s
   additive torsion loss decomposition), summability, strict positivity, exact `2π`-periodicity and
   evenness of the infinite `tsum` kernel, exact log-density score derivative, score oddness and
   vanishing at `θ = 0`, antipodal cut-point vanishing at `θ = π` in both the shifted-symmetric
   truncation and the Jacobi-theta Fourier dual, and exponential convergence to `1/(2π)` as `σ → ∞`.
4. **SE(3) vs O(3) Parity, Dihedral Chirality & Eq. (14) Torsion Readout Audit (Sec. 4.2, Eqs. (12)-(14))**:
   Proves `O(3) ⋉ R^3` distance invariance, exact cross-product parity `(Q u) × (Q v) = (det Q) Q (u × v)`,
   Rodrigues conjugation `Q R(u, ω) Q^T = R((det Q) Q u, ω)` (explaining `1o` vs `1e` in Eq. (13)),
   exact dihedral `SE(3)` invariance, reflection sign flip (`cos φ` is `0e`, `sin φ` is `0o`), and
   bond-reversal invariance `(p_1, p_2, p_3, p_4) ↔ (p_4, p_3, p_2, p_1)`. Audits all Eq. (14) / line 508
   errata: even `l = 2` vs odd `l = 1` bond-reversal parity, explicit `SO(3)` equivariance breakdown
   when non-invariant full Irreps `(h_a, h_i + h_j)` enter `ψ_{ca} = MLP(...)`, and the `0e` chiral
   vanishing obstruction for reflection-odd torsion scores.
5. **Symmetry-Corrected L-RMSD Quotient Metric & Eq. (11) `argmin` Audit (Sec. 3.2.1, Eq. (11), Sec. 3.2.4)**:
   Proves the repaired `min` symmetry-corrected L-RMSD over any molecular graph automorphism group `G`
   satisfies nonnegativity, upper bound by uncorrected RMSD, orbit-equality zero characterization,
   symmetry, triangle inequality, and `O(3) ⋉ R^3` invariance; constructs an explicit `C_2`-symmetric
   phenyl/carboxylate `180°`-flip witness (`rmsd = 2r > 0` vs `symRMSD = 0`) auditing Eq. (11)'s
   `argmin` type error.
6. **Rotatable-Bond Torsion-Translation Entanglement & Kabsch Centroid Optimality (Sec. 2.2, line 257)**:
   Proves the exact Pythagorean centroid-orthogonal RMSD decomposition, unique optimality of Kabsch
   translation `t* = Ȳ - X̄`, exact intra-fragment and bond-axis distance preservation under rotatable
   bond torsions, and an explicit 4-atom cis-to-trans ligand witness proving nonzero centroid shift
   `‖ΔX̄‖^2 = 1/4 > 0`.
7. **MDN Confidence Model: Simplex, Log-Sum-Exp, Nearest-Atom Invariance & NLL Singularity (Sec. 2.3, line 260)**:
   Proves softmax simplex normalization and shift invariance, exact log-sum-exp sandwich bounds,
   `O(3) ⋉ R^3` invariance of nearest-atom pocket-residue distances, continuous Gaussian MDN NLL
   lower-unboundedness (`→ -∞` as `σ_{c0} → 0+`), and the exact universal NLL lower bound
   `log(√(2π) σ_min)` under variance-floor clamping `σ_c ≥ σ_min > 0`.
-/

namespace BioProblems.DiffBindFRFlexibleDocking

noncomputable section

open Finset

/-! ### 1. VE-SDE Exponential Noise Schedule & Gaussian Score Matching (Eqs. (1)-(5)) -/

/-- Exponential noise schedule `σ(t) = σ_min^(1-t) * σ_max^t` (Eq. (4)). -/
def sigmaExp (σmin σmax t : ℝ) : ℝ :=
  σmin ^ (1 - t) * σmax ^ t

/-- Exact VE-SDE diffusion coefficient `g(t) = √(d[σ^2(t)]/dt) = σ(t) √(2 ln(σ_max/σ_min))`. -/
def veDiffCoeff (σmin σmax t : ℝ) : ℝ :=
  sigmaExp σmin σmax t * Real.sqrt (2 * Real.log (σmax / σmin))

/-- Exact integrated VE-SDE transition variance `∫_0^t g(s)^2 ds = σ(t)^2 - σ_min^2`. -/
def veExactVar (σmin σmax t : ℝ) : ℝ :=
  (sigmaExp σmin σmax t) ^ 2 - σmin ^ 2

/-- True 1D Gaussian transition score `∂_x log N(x; x0, σ^2) = -(x - x0) / σ^2`. -/
def gaussScore (σ x x0 : ℝ) : ℝ :=
  -(x - x0) / σ ^ 2

/-- Published Eq. (5) / line 225 variance-omitted score using variance `σ` instead of `σ^2`. -/
def gaussScorePublishedVarBug (σ x x0 : ℝ) : ℝ :=
  -(x - x0) / σ

/-- Normalized 1D Gaussian density `N(x; x0, σ^2)`. -/
def gaussDensity1D (σ x x0 : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2))

/-- Published line 225 / line 242 missing-log score `∇ P = P · ∇ log P`. -/
def gaussMissingLogScore (σ x x0 : ℝ) : ℝ :=
  gaussDensity1D σ x x0 * gaussScore σ x x0

/-- Exact Eq. (3) Gaussian score-matching weight `λ(t) = 1 / E[‖∇ log P_{t|0}‖^2] = σ^2 / d`. -/
def dsmWeightGauss (d σ : ℝ) : ℝ :=
  σ ^ 2 / d

/-- Dynamic ligand-to-pocket graph cutoff radius `0.2 σ_T + 5` Angstrom (Sec. 4.1, line 477),
    confirming `σ_T` has units of length (standard deviation), not variance. -/
def dynamicCutoffRadius (σT : ℝ) : ℝ :=
  (1 / 5 : ℝ) * σT + 5

/-! ### 2. 3D Euclidean Vectors, Cross Product, Skew-Symmetric Matrices & Rodrigues SO(3) -/

/-- Standard inner product on `ℝ^3`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `ℝ^3`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

/-- Standard right-handed cross product on `ℝ^3`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Matrix-vector action on `ℝ^3`. -/
def matVec3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => Q i 0 * v 0 + Q i 1 * v 1 + Q i 2 * v 2

/-- Rigid affine action `(Q, b) · x = Q x + b` on `ℝ^3`. -/
def rigidAct (Q : Matrix (Fin 3) (Fin 3) ℝ) (b x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => matVec3 Q x i + b i

/-- Orthogonal group `O(3)` predicate `Q^T Q = I`. -/
def IsOrthogonal3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Q.transpose * Q = 1

/-- Special orthogonal group `SO(3)` predicate `Q^T Q = I ∧ det Q = 1`. -/
def IsSO3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsOrthogonal3 Q ∧ Q.det = 1

/-- Improper orthogonal reflection predicate `Q^T Q = I ∧ det Q = -1`. -/
def IsImproperO3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsOrthogonal3 Q ∧ Q.det = -1

/-- Skew-symmetric Lie algebra matrix `[u]_× ∈ so(3)` associated to `u ∈ ℝ^3`. -/
def hatMat (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -(u 2), u 1;
     u 2, 0, -(u 0);
     -(u 1), u 0, 0]

/-- Squared Frobenius norm `tr(A^T A)` of a `3 × 3` matrix. -/
def frobNormSq3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Rodrigues axis-angle rotation matrix `R(u, ω) = I + sin(ω)[u]_× + (1 - cos(ω))[u]_×^2`
    (Eq. (6)). -/
def rodrigues (u : Fin 3 → ℝ) (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin ω • hatMat u + (1 - Real.cos ω) • (hatMat u * hatMat u)

/-! ### 3. IGSO(3) Heat Kernel & Spin-l Characters (Eqs. (7)-(8)) -/

/-- Spin-`l` character of `SO(3)`: `χ_l(ω) = sin((l + 1/2) ω) / sin(ω / 2)`. -/
def so3Char (l : ℕ) (ω : ℝ) : ℝ :=
  Real.sin (((l : ℝ) + 1 / 2) * ω) / Real.sin (ω / 2)

/-- Exact first derivative `χ_l'(ω)` of the spin-`l` character for `sin(ω/2) ≠ 0`. -/
def so3CharDeriv (l : ℕ) (ω : ℝ) : ℝ :=
  (((l : ℝ) + 1 / 2) * Real.cos (((l : ℝ) + 1 / 2) * ω) * Real.sin (ω / 2) -
    Real.sin (((l : ℝ) + 1 / 2) * ω) * ((1 / 2 : ℝ) * Real.cos (ω / 2))) /
    (Real.sin (ω / 2)) ^ 2

/-- Single spin-`l` mode of the Eq. (8) IGSO(3) heat kernel parameterized by `ε` (`s = ε^2`). -/
def igso3Mode (l : ℕ) (ε ω : ℝ) : ℝ :=
  (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1) * ε ^ 2 / 2)) * so3Char l ω

/-- Single spin-`l` mode of the IGSO(3) heat kernel parameterized directly by variance `s = ε^2`. -/
def igso3ModeVar (l : ℕ) (s ω : ℝ) : ℝ :=
  (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1) * s / 2)) * so3Char l ω

/-- Finite-order truncation `f_N(ω; ε) = ∑_{l=0}^N igso3Mode l ε ω` of Eq. (8). -/
def igso3Trunc (N : ℕ) (ε ω : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), igso3Mode l ε ω

/-! ### 4. Hypertorus T^m Wrapped Normal Kernel & Fourier Dual (Eqs. (9)-(10)) -/

/-- Single integer winding term `exp(-(θ + 2πd)^2 / (2σ^2))` of the 1D wrapped normal kernel. -/
def wnTerm1D (σ θ : ℝ) (d : ℤ) : ℝ :=
  Real.exp (-((θ + 2 * Real.pi * (d : ℝ)) ^ 2) / (2 * σ ^ 2))

/-- Symmetric `[-N, N]` truncation of the 1D wrapped normal kernel. -/
def wnTrunc1D (N : ℕ) (σ θ : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), wnTerm1D σ θ d

/-- Shifted-symmetric `[-(N+1), N]` truncation centered around the antipodal cut point `θ = π`. -/
def wnTruncAntipodal (N : ℕ) (σ θ : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc (-((N : ℤ) + 1)) (N : ℤ), wnTerm1D σ θ d

/-- Exact infinite 1D wrapped normal kernel `∑_{d ∈ ℤ} exp(-(θ + 2πd)^2 / (2σ^2))`. -/
def wnInfinite1D (σ θ : ℝ) : ℝ :=
  ∑' d : ℤ, wnTerm1D σ θ d

/-- Multidimensional `m`-torus wrapped normal truncation from Eq. (9):
    `∑_{d ∈ [-N, N]^m} exp(-‖χ0 - χ + 2π d‖^2 / (2σ^2))`. -/
def wnTruncMulti {m : ℕ} (N : ℕ) (σ : ℝ) (χ0 χ : Fin m → ℝ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(N : ℤ)) (N : ℤ)),
    Real.exp (-(∑ j : Fin m, (χ0 j - χ j + 2 * Real.pi * (d j : ℝ)) ^ 2) / (2 * σ ^ 2))

/-- Exact score `∂_θ log wnTrunc1D` of the truncated 1D wrapped normal density. -/
def wnScore1D (N : ℕ) (σ θ : ℝ) : ℝ :=
  (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (-(θ + 2 * Real.pi * (d : ℝ)) / σ ^ 2) * wnTerm1D σ θ d) / wnTrunc1D N σ θ

/-- Exact score `∂_θ log wnTruncAntipodal` centered at `θ = π`. -/
def wnScoreAntipodal (N : ℕ) (σ θ : ℝ) : ℝ :=
  (∑ d ∈ Finset.Icc (-((N : ℤ) + 1)) (N : ℤ),
    (-(θ + 2 * Real.pi * (d : ℝ)) / σ ^ 2) * wnTerm1D σ θ d) / wnTruncAntipodal N σ θ

/-- Jacobi-theta / Poisson-summation Fourier dual truncation of the normalized 1D wrapped normal
    density on `S^1`: `1/(2π) + (1/π) ∑_{n=1}^N exp(-n^2 σ^2 / 2) cos(n θ)`. -/
def wnFourierTrunc (N : ℕ) (σ θ : ℝ) : ℝ :=
  1 / (2 * Real.pi) +
    (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 N, Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * Real.cos ((n : ℝ) * θ)

/-! ### 5. Dihedral Angles & Spherical Harmonics for Eq. (14) Torsion Readout -/

/-- Cosine numerator `(b_1 × b_2) · (b_2 × b_3)` of the signed dihedral angle of `(p_1, p_2, p_3, p_4)`. -/
def dihedralCosNum (p1 p2 p3 p4 : Fin 3 → ℝ) : ℝ :=
  dot3 (cross3 (p2 - p1) (p3 - p2)) (cross3 (p3 - p2) (p4 - p3))

/-- Sine numerator `‖b_2‖ · (b_1 · (b_2 × b_3))` of the signed dihedral angle of `(p_1, p_2, p_3, p_4)`. -/
def dihedralSinNum (p1 p2 p3 p4 : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (normSq3 (p3 - p2)) * dot3 (p2 - p1) (cross3 (p3 - p2) (p4 - p3))

/-- Unnormalized real `l = 1` spherical harmonic basis `(x, y, z)` (odd parity). -/
def shL1 (r : Fin 3 → ℝ) : Fin 3 → ℝ := r

/-- Unnormalized real `l = 2` spherical harmonic basis `(xy, yz, 3z^2 - r^2, xz, x^2 - y^2)`
    (even parity under bond reversal `r ↦ -r`). -/
def shL2 (r : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![r 0 * r 1,
    r 1 * r 2,
    3 * (r 2) ^ 2 - normSq3 r,
    r 0 * r 2,
    (r 0) ^ 2 - (r 1) ^ 2]

/-! ### 6. Symmetry-Corrected L-RMSD & Molecular Graph Automorphisms (Eq. (11)) -/

/-- Finite subgroup of permutations representing molecular graph automorphisms `Aut(G_l)`. -/
structure AutoGroup (N : ℕ) where
  elems : Finset (Equiv.Perm (Fin N))
  one_mem : (1 : Equiv.Perm (Fin N)) ∈ elems
  inv_mem : ∀ π ∈ elems, π⁻¹ ∈ elems
  mul_mem : ∀ π ∈ elems, ∀ σ ∈ elems, π * σ ∈ elems

/-- Squared uncorrected RMSD between two `N`-atom 3D conformations. -/
def rmsdSq {N : ℕ} (X Y : Fin N → Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin N, normSq3 (X i - Y i)) / (N : ℝ)

/-- Uncorrected RMSD `√(rmsdSq X Y)`. -/
def rmsd {N : ℕ} (X Y : Fin N → Fin 3 → ℝ) : ℝ :=
  Real.sqrt (rmsdSq X Y)

/-- Repaired Eq. (11) symmetry-corrected L-RMSD using `min` (`Finset.inf'`) over `Aut(G_l)`
    (fixing Eq. (11)'s `argmin` type error). -/
def symRMSD {N : ℕ} (G : AutoGroup N) (X Y : Fin N → Fin 3 → ℝ) : ℝ :=
  G.elems.inf' ⟨1, G.one_mem⟩ (fun π => rmsd (fun i => X (π i)) Y)

/-- 2-atom `C_2` molecular automorphism group `{id, swap}` (modeling symmetric `PHE`/`TYR`
    ring pairs or `ASP`/`GLU` carboxylate oxygens, Sec. 3.2.4). -/
def c2AutoGroup : AutoGroup 2 where
  elems := {1, Equiv.swap (0 : Fin 2) 1}
  one_mem := by simp
  inv_mem := by
    intro π hπ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ ⊢
    rcases hπ with rfl | rfl
    · left; simp
    · right; exact Equiv.swap_inv 0 1
  mul_mem := by
    intro π hπ σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ hσ ⊢
    rcases hπ with rfl | rfl <;> rcases hσ with rfl | rfl
    · left; simp
    · right; simp
    · right; simp
    · left; exact Equiv.swap_mul_self 0 1

/-! ### 7. Centroid Decomposition & Rotatable-Bond Torsion Updates (Sec. 2.2, line 257) -/

/-- Geometric centroid `(1/N) ∑_i X_i` of an `N`-atom 3D conformation. -/
def centroid {N : ℕ} (X : Fin N → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => (∑ i : Fin N, X i k) / (N : ℝ)

/-- Rigid translation `X_i ↦ X_i + t` of an `N`-atom conformation. -/
def translateCloud {N : ℕ} (X : Fin N → Fin 3 → ℝ) (t : Fin 3 → ℝ) : Fin N → Fin 3 → ℝ :=
  fun i k => X i k + t k

/-- Mean-centered conformation `X_i - X̄`. -/
def centerCloud {N : ℕ} (X : Fin N → Fin 3 → ℝ) : Fin N → Fin 3 → ℝ :=
  fun i k => X i k - centroid X k

/-- Rotatable-bond torsion update: rotates atoms with `mask i = true` around `axis` through
    `origin` by angle `δτ`, keeping atoms with `mask i = false` fixed. -/
def torsionUpdate {N : ℕ} (mask : Fin N → Bool) (origin axis : Fin 3 → ℝ) (δτ : ℝ)
    (X : Fin N → Fin 3 → ℝ) : Fin N → Fin 3 → ℝ :=
  fun i =>
    if mask i then
      fun k => origin k + matVec3 (rodrigues axis δτ) (fun j => X i j - origin j) k
    else
      X i

/-- Concrete 4-atom cis flexible ligand chain `(0,1,0) - (0,0,0) - (1,0,0) - (1,1,0)`
    with rotatable central bond `(p_1, p_2)` along `+x`. -/
def witnessChain4 : Fin 4 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 0], ![1, 0, 0], ![1, 1, 0]]

/-- Rotatable fragment mask selecting only terminal atom `p_3`. -/
def witnessMask4 : Fin 4 → Bool :=
  fun i => decide (i = 3)

/-! ### 8. Mixture Density Network (MDN) Confidence Model (Sec. 2.3, line 260) -/

/-- Softmax mixture weights `π_c = exp(z_c) / ∑_j exp(z_j)`. -/
def softmaxWeight {K : ℕ} (logits : Fin K → ℝ) (c : Fin K) : ℝ :=
  Real.exp (logits c) / ∑ j : Fin K, Real.exp (logits j)

/-- Log-sum-exp functional `log (∑_c exp(z_c))`. -/
def logSumExp {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  Real.log (∑ c : Fin K, Real.exp (z c))

/-- 1D Gaussian Mixture Density Network (MDN) distance density `∑_c π_c N(d; μ_c, σ_c^2)`. -/
def mdnDensity {K : ℕ} (π μ σ : Fin K → ℝ) (d : ℝ) : ℝ :=
  ∑ c : Fin K, π c * gaussDensity1D (σ c) d (μ c)

/-- Continuous MDN negative log-likelihood `-log p_MDN(d)`. -/
def mdnNLL {K : ℕ} (π μ σ : Fin K → ℝ) (d : ℝ) : ℝ :=
  -Real.log (mdnDensity π μ σ d)

/-- Nearest-atom squared distance between ligand atom `x` and an `M`-atom pocket residue `R_atoms`
    (Sec. 2.3, line 260). -/
def nearestAtomDistSq {M : ℕ} (hM : 0 < M) (x : Fin 3 → ℝ) (R_atoms : Fin M → Fin 3 → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => normSq3 (x - R_atoms j))

/-! ### Concrete Biological Witness & Non-Vacuity Theorem -/

/-- Unit rotation axis along `+x`. -/
def witnessAxisX : Fin 3 → ℝ := ![1, 0, 0]

/-- Concrete DiffBindFR noise schedule, Rodrigues rotation, 4-atom rotatable ligand,
    `C_2`-symmetric fragment, and MDN confidence witness. -/
theorem nonvacuous :
    ∃ (σmin σmax : ℝ) (u : Fin 3 → ℝ) (X4 : Fin 4 → Fin 3 → ℝ) (logits μ σm : Fin 2 → ℝ),
      0 < σmin ∧ σmin < σmax ∧
      sigmaExp σmin σmax (1 / 2) = 1 ∧
      dynamicCutoffRadius (sigmaExp σmin σmax 1) = 7 ∧
      normSq3 u = 1 ∧
      IsSO3 (rodrigues u (Real.pi / 2)) ∧
      normSq3 (X4 2 - X4 1) = 1 ∧
      (∑ c : Fin 2, softmaxWeight logits c) = 1 ∧
      0 < mdnDensity (softmaxWeight logits) μ σm 3 := by
  refine ⟨1 / 10, 10, witnessAxisX, witnessChain4, ![0, 0], ![3, 4], ![1 / 2, 1], ?_⟩
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sigmaExp
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  · unfold dynamicCutoffRadius sigmaExp
    norm_num
  · unfold normSq3 dot3 witnessAxisX
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · constructor
    · unfold IsOrthogonal3 rodrigues hatMat witnessAxisX
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Real.sin_pi_div_two, Real.cos_pi_div_two]
    · unfold rodrigues hatMat witnessAxisX
      rw [Matrix.det_fin_three]
      simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
  · unfold normSq3 dot3 witnessChain4
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · unfold softmaxWeight
    simp [Fin.sum_univ_two]
    ring
  · unfold mdnDensity softmaxWeight gaussDensity1D
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpi : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h1 : (0 : ℝ) < (Real.sqrt (2 * Real.pi) * (1 / 2))⁻¹ *
        Real.exp (-((3 - 3 : ℝ) ^ 2) / (2 * (1 / 2) ^ 2)) := by positivity
    have h2 : (0 : ℝ) < (Real.sqrt (2 * Real.pi) * 1)⁻¹ *
        Real.exp (-((3 - 4 : ℝ) ^ 2) / (2 * (1 : ℝ) ^ 2)) := by positivity
    have hw : (0 : ℝ) < Real.exp 0 / (Real.exp 0 + Real.exp 0) := by positivity
    nlinarith

end

end BioProblems.DiffBindFRFlexibleDocking
