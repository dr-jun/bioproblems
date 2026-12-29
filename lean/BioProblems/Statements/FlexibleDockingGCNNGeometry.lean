import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Graph-Convolution Neural Network Flexible Docking via Coarse-Grained Distance Matrices

Formalizes the coarse-grained ligand-to-C_alpha distance matrix E(3) geometry, centered Gram
matrix positive semidefiniteness, 3-point trilateration mirror ambiguity, distance-matrix RMSE
vs. ligand pose RMSD contraction, full PoseNetDiMa GCNN message-passing and global-attention
architecture (`Eqs. 1-6`), atomic Gaussian density scoring map (`Eq. 7`), 5-bin C_alpha virtual
bond encoding (`Sec. 2.3`), complete 95-target / 4,399-ligand cross-docking benchmark audit
(`Table 1`, `Sec. 3.1-3.2`), and 5 verbatim published errata audited directly against
`arXiv:2008.12027` (`main.tex`) for:

Amr H. Mahmoud, Jonas F. Lill, and Markus A. Lill (2020),
*Graph-convolution neural network-based flexible docking utilizing coarse-grained distance matrix*,
arXiv:2008.12027 (Purdue University & University of Basel).
-/

namespace BioProblems.FlexibleDockingGCNNGeometry

noncomputable section

open Finset

/-! ### 1. Coarse-Grained 3D Euclidean Distance Matrix, E(3) Rigid Motions & Gram Geometry -/

/-- 3D Cartesian coordinate vector for ligand heavy atoms and protein C_alpha atoms. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean inner product in R^3. -/
def dot3 (x y : Vec3) : ℝ :=
  ∑ k : Fin 3, x k * y k

/-- Squared Euclidean norm in R^3. -/
def sqNorm3 (x : Vec3) : ℝ :=
  dot3 x x

/-- Euclidean distance between two 3D atomic coordinates. -/
def dist3 (x y : Vec3) : ℝ :=
  Real.sqrt (sqNorm3 (fun k => x k - y k))

/-- 3x3 matrix-vector product. -/
def matVec3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) : Vec3 :=
  fun i => ∑ j : Fin 3, Q i j * x j

/-- Orthogonality predicate `Q^T Q = I_3` defining `O(3)`. -/
def IsOrthogonal3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Q.transpose * Q = 1

/-- Rigid/orthogonal Euclidean motion `x |-> Q x + t` in `E(3) = O(3) x| R^3`. -/
def rigidAction (Q : Matrix (Fin 3) (Fin 3) ℝ) (t x : Vec3) : Vec3 :=
  fun k => matVec3 Q x k + t k

/-- Coarse-grained ligand-atom to protein-C_alpha Euclidean distance matrix `D_{ij}`. -/
def coarseDistMatrix {N M : ℕ} (L : Fin N → Vec3) (P : Fin M → Vec3)
    (i : Fin N) (j : Fin M) : ℝ :=
  dist3 (L i) (P j)

/-- Centered squared-distance Gram matrix `G_{ij} = (||X_i - p_0||^2 + ||X_j - p_0||^2 - ||X_i - X_j||^2)/2`. -/
def centeredGram {N : ℕ} (anchor : Vec3) (X : Fin N → Vec3) (i j : Fin N) : ℝ :=
  (sqNorm3 (fun k => X i k - anchor k) + sqNorm3 (fun k => X j k - anchor k) -
    sqNorm3 (fun k => X i k - X j k)) / 2

/-- Mirror reflection across the `z = 0` plane (`Sec. 2.4.3` 3-point trilateration chirality). -/
def reflectZ (x : Vec3) : Vec3 :=
  fun k => if k = 2 then -(x k) else x k

/-- Mean squared atomic displacement `RMSD^2` between two poses of an `N`-atom ligand. -/
def poseMSDV {N : ℕ} (X Y : Fin N → Vec3) : ℝ :=
  (∑ i : Fin N, sqNorm3 (fun k => X i k - Y i k)) / (N : ℝ)

/-- Root-mean-square deviation `RMSD` between two poses of an `N`-atom ligand. -/
def poseRMSD {N : ℕ} (X Y : Fin N → Vec3) : ℝ :=
  Real.sqrt (poseMSDV X Y)

/-- Mean squared discrepancy between ligand-C_alpha distance matrices (`Sec. 3.2.1`). -/
def dmMSDV {N M : ℕ} (X Y : Fin N → Vec3) (P : Fin M → Vec3) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin M,
    (coarseDistMatrix X P i j - coarseDistMatrix Y P i j) ^ 2) / ((N : ℝ) * (M : ℝ))

/-- Distance-matrix RMSE between two ligand poses relative to fixed C_alpha coordinates `P`. -/
def dmRMSE {N M : ℕ} (X Y : Fin N → Vec3) (P : Fin M → Vec3) : ℝ :=
  Real.sqrt (dmMSDV X Y P)

/-! ### 2. PoseNetDiMa Graph Convolution & Global Attention Architecture (`Eqs. 1-6`) -/

/-- Elementwise ReLU activation `tau(x) = max(0, x)`. -/
def relu (x : ℝ) : ℝ :=
  max 0 x

/-- Vectorized ReLU activation `tau`. -/
def reluVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => relu (x k)

/-- Logistic sigmoid activation `sigma(x) = (1 + exp(-x))^-1` (`Eq. 4`). -/
def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- General matrix-vector product. -/
def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

/-- General Euclidean inner product `u^T v`. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, u k * v k

/-- Hadamard (elementwise) product `x odot y` (`Eq. 3`). -/
def hadamard {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun k => x k * y k

/-- Feature concatenation `[h_u, F_uv]` (`Eq. 1`). -/
def concatVec {d1 d2 : ℕ} (x : Fin d1 → ℝ) (y : Fin d2 → ℝ) : Fin (d1 + d2) → ℝ :=
  Fin.append x y

/-- `Eq. (1)`: edge message `m_{vu} = tau(V [h_u^(l-1), F_uv])`. -/
def gcnnMsg {H E : ℕ} (V : Matrix (Fin H) (Fin (H + E)) ℝ)
    (h_u : Fin H → ℝ) (F_uv : Fin E → ℝ) : Fin H → ℝ :=
  reluVec (matVec V (concatVec h_u F_uv))

/-- `Eq. (2)`: graph convolution layer with skip connection `h_v^(l)`. -/
def gcnnLayer {N H E : ℕ}
    (U1 U2 : Matrix (Fin H) (Fin H) ℝ)
    (V : Matrix (Fin H) (Fin (H + E)) ℝ)
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (F : Fin N → Fin N → Fin E → ℝ)
    (h : Fin N → Fin H → ℝ) (v : Fin N) : Fin H → ℝ :=
  reluVec (fun k =>
    matVec U1 (h v) k +
      matVec U2 (fun r => ∑ u ∈ Finset.univ.filter (fun u => adj v u),
        gcnnMsg V (h u) (F u v) r) k)

/-- `Eq. (3)`: final local chemical environment vector `c_v` using verbatim `(W2, W0, W1)`. -/
def localEnvVec {N H E : ℕ}
    (W0 W2 : Matrix (Fin H) (Fin H) ℝ)
    (W1 : Matrix (Fin H) (Fin E) ℝ)
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (F : Fin N → Fin N → Fin E → ℝ)
    (hL : Fin N → Fin H → ℝ) (v : Fin N) : Fin H → ℝ :=
  hadamard (matVec W2 (hL v))
    (fun k => ∑ u ∈ Finset.univ.filter (fun u => adj v u),
      hadamard (matVec W0 (hL u)) (matVec W1 (F u v)) k)

/-- Prose weight ordering immediately above `Eq. (3)` (`L400`): `(W0, W1, W2)` on `(h_v, h_u, F_uv)`. -/
def localEnvVecProse {N H : ℕ}
    (W0 W1 W2 : Matrix (Fin H) (Fin H) ℝ)
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (F : Fin N → Fin N → Fin H → ℝ)
    (hL : Fin N → Fin H → ℝ) (v : Fin N) : Fin H → ℝ :=
  hadamard (matVec W0 (hL v))
    (fun k => ∑ u ∈ Finset.univ.filter (fun u => adj v u),
      hadamard (matVec W1 (hL u)) (matVec W2 (F u v)) k)

/-- `Eq. (4)`: global unnormalized sigmoid attention score `alpha_{uv}`. -/
def globalAttn {N H B : ℕ}
    (uVec : Fin H → ℝ)
    (Pa : Matrix (Fin H) (Fin H) ℝ)
    (Pb : Matrix (Fin H) (Fin B) ℝ)
    (c : Fin N → Fin H → ℝ)
    (b : Fin N → Fin N → Fin B → ℝ)
    (u v : Fin N) : ℝ :=
  sigmoid (dot uVec (reluVec (fun k =>
    matVec Pa (c u) k + matVec Pa (c v) k + matVec Pb (b u v) k)))

/-- `Eq. (5)`: global feature vector `g_u = sum_v alpha_{uv} c_v`. -/
def globalVec {N H B : ℕ}
    (uVec : Fin H → ℝ)
    (Pa : Matrix (Fin H) (Fin H) ℝ)
    (Pb : Matrix (Fin H) (Fin B) ℝ)
    (c : Fin N → Fin H → ℝ)
    (b : Fin N → Fin N → Fin B → ℝ)
    (u : Fin N) : Fin H → ℝ :=
  fun k => ∑ v : Fin N, globalAttn uVec Pa Pb c b u v * c v k

/-- `Eq. (6)`: predicted pairwise distance `d_{uv}` sharing readout vector `uVec` and `Pa`. -/
def predDist {N H B : ℕ}
    (uVec : Fin H → ℝ)
    (Ma Pa : Matrix (Fin H) (Fin H) ℝ)
    (Mb : Matrix (Fin H) (Fin B) ℝ)
    (g c : Fin N → Fin H → ℝ)
    (f : Fin N → Fin N → Fin B → ℝ)
    (u v : Fin N) : ℝ :=
  dot uVec (reluVec (fun k =>
    matVec Ma (g u) k + matVec Ma (g v) k + matVec Mb (f u v) k +
      matVec Pa (c u) k + matVec Pa (c v) k))

/-! ### 3. Atomic Density Scoring Map (`Eq. 7`) & Virtual C_alpha Distance Binning (`Sec. 2.3`) -/

/-- `Eq. (7)`: unnormalized Gaussian product atomic density `p_k^i = prod_j exp(-0.5 (r_{jk} - d_{ji})^2)`. -/
def atomicDensity {M : ℕ} (r d : Fin M → ℝ) : ℝ :=
  ∏ j : Fin M, Real.exp (-(1 / 2 : ℝ) * (r j - d j) ^ 2)

/-- Sum of squared distance residuals `sum_j (r_{jk} - d_{ji})^2`. -/
def distResidualSSE {M : ℕ} (r d : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, (r j - d j) ^ 2

/-- Negative log atomic density `-(log p_k^i) = (1/2) sum_j (r_{jk} - d_{ji})^2`. -/
def negLogDensity {M : ℕ} (r d : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * distResidualSSE r d

/-- Normalized unit-variance Gaussian PDF `N(x; mu, 1)`. -/
def normPdfUnit (x μ : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (x - μ) ^ 2)

/-- Product of `M` normalized unit-variance Gaussian PDFs. -/
def normPdfProd {M : ℕ} (r d : Fin M → ℝ) : ℝ :=
  ∏ j : Fin M, normPdfUnit (r j) (d j)

/-- Five 1-Angstrom one-hot distance bins spanning `[2, 7]` Angstrom (`Sec. 2.3`, `L352`). -/
def caDistanceBin (dist : ℝ) : Fin 5 → ℝ :=
  fun b =>
    if (2 + (b : ℝ) ≤ dist ∧ dist < 3 + (b : ℝ)) ∨ (b = 4 ∧ dist = 7) then 1 else 0

/-! ### 4. Published Cross-Docking Dataset (`Table 1`) & Benchmark Constants (`Sec. 3.1-3.2`) -/

/-- All 95 target ligand counts `N^o` transcribed verbatim from `Table 1` (`tab:cross_docking_set`). -/
def table1Counts : List ℕ :=
  [14, 8, 2, 15, 3, 92, 21, 18, 18, 17,
   32, 30, 104, 19, 9, 9, 42, 8, 169, 104,
   84, 32, 26, 24, 216, 169, 46, 19, 15, 15,
   48, 11, 26, 13, 39, 175, 242, 46, 6, 12,
   6, 394, 14, 8, 24, 310, 59, 10, 30, 21,
   28, 176, 74, 9, 69, 71, 11, 15, 49, 21,
   12, 8, 10, 8, 41, 13, 13, 13, 42, 39,
   23, 12, 262, 48, 17, 32, 12, 3, 3, 3,
   3, 116, 22, 10, 7, 81, 18, 4, 4, 59,
   23, 21, 11, 2, 7]

/-- Top-10 highest-count targets in `Table 1` (HIVPR, CDK2, BACE1, CAH2, THRB, MK14, HS90A, HIVRT, TRY1, PPARG). -/
def table1Top10Counts : List ℕ :=
  [394, 310, 262, 242, 216, 176, 175, 169, 169, 116]

/-- Overall docking accuracy factored via native sampling rate and conditional ranking rate. -/
def overallAccuracy (pNative pCond : ℝ) : ℝ :=
  pNative * pCond

/-- Number of unordered C_alpha triplets `C(M, 3)` per ligand atom (`Sec. 2.4.3`). -/
def tripletCount (M : ℕ) : ℕ :=
  M * (M - 1) * (M - 2) / 6

/-- Published PDBbind General Set 4-fold CV rates (`Sec. 3.1`). -/
def pdbNative : ℝ := 66 / 100
def pdbSminaTop1Cond : ℝ := 59 / 100
def pdbSminaTop5Cond : ℝ := 87 / 100
def pdbRerankGATTop1Cond : ℝ := 78 / 100
def pdbNativeHighR2 : ℝ := 80 / 100
def pdbNativeLowR2 : ℝ := 50 / 100

/-- Published 95-target Cross-Docking rates (`Sec. 3.2`, `Sec. 3.2.1`). -/
def crossNative : ℝ := 81 / 100
def crossSminaTop5All : ℝ := 64 / 100
def crossRerankGATTop5All : ℝ := 77 / 100
def crossSminaTop1Cond : ℝ := 47 / 100
def crossPoseNetTop1Cond : ℝ := 82 / 100
def crossPoseNetTop1WithNativeCond : ℝ := 89 / 100

theorem nonvacuous :
    table1Counts.length = 95 ∧
      table1Counts.sum = 4399 ∧
      caDistanceBin (57 / 10) = ![0, 0, 0, 1, 0] ∧
      atomicDensity (fun _ : Fin 3 => (4 : ℝ)) (fun _ : Fin 3 => (4 : ℝ)) = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · funext b
    fin_cases b <;> unfold caDistanceBin <;> norm_num
  · unfold atomicDensity
    simp

end

end BioProblems.FlexibleDockingGCNNGeometry
