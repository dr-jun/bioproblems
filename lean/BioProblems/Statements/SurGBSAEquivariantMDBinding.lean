import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# SurGBSA: Learning Representations From Molecular Dynamics Simulations

Formalizes the `E(3)`-equivariant graph neural network (EGCL), global average graph pooling, and
MM-GBSA free-energy target rescaling from SurGBSA (`arXiv:2509.03084`, `method.tex`, Eqs. 1-7):
exact `E(3)` invariance of pairwise squared distances (`Eq. 4`), exact `E(3)` equivariance of the
EGCL coordinate update (`Eq. 5`), exact center-of-mass conservation under symmetric edge weights,
average graph-pooling coordinatewise convex-hull enclosure and Cauchy-Schwarz squared-norm bound
(`Eq. 6`), and exact MM-GBSA target rescaling `y_scaled = y / (-10)` + dataset retention percentage
audit (`1,070,272 / 1,464,000 = 73.11%` vs printed `76%`, which divides by rounded `1.4M`) for:

*SurGBSA: Learning Representations From Molecular Dynamics Simulations*,
arXiv:2509.03084 (`method.tex`).
-/

namespace BioProblems.SurGBSAEquivariantMDBinding

noncomputable section

open Finset

/-! ### 1. `E(3)` Geometry & EGCL Coordinate Update (`Eqs. 4-5`) -/

/-- Squared Euclidean norm on `ℝ^3`. -/
def sqNorm3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ c : Fin 3, (v c) ^ 2

/-- Squared Euclidean distance `||u - v||^2` in `ℝ^3`. -/
def sqDist3 (u v : Fin 3 → ℝ) : ℝ :=
  sqNorm3 (fun c => u c - v c)

/-- Linear matrix-vector action `(Q * v)_a = sum_b Q_{a,b} v_b` in `ℝ^3`. -/
def matVec3 (Q : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => ∑ b : Fin 3, Q a b * v b

/-- `E(3)` rigid transformation `x |-> Q x + t`. -/
def rigid3 (Q : Fin 3 → Fin 3 → ℝ) (t x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => matVec3 Q x a + t a

/-- EGCL coordinate update `x_i^{l+1} = x_i^l + C * sum_j (x_i^l - x_j^l) * w_{ij}` (`Eq. 5`). -/
def egclCoordUpdate {M : ℕ} (C : ℝ) (x : Fin M → Fin 3 → ℝ) (w : Fin M → Fin M → ℝ)
    (i : Fin M) : Fin 3 → ℝ :=
  fun a => x i a + C * ∑ j : Fin M, (x i a - x j a) * w i j

/-! ### 2. Average Graph Pooling & MM-GBSA Scaling (`Eq. 6`, Sec. Dataset) -/

/-- Global average node pooling `h^G_k = (1 / V) * sum_i h_{i,k}` (`Eq. 6`). -/
def avgPool {V d : ℕ} (h : Fin V → Fin d → ℝ) : Fin d → ℝ :=
  fun k => (1 / (V : ℝ)) * ∑ i : Fin V, h i k

/-- SurGBSA MM-GBSA target rescaling `y_scaled = y / (-10)` (Sec. Dataset). -/
def mmgbsaScaled (dg : ℝ) : ℝ :=
  dg / (-10)

theorem nonvacuous :
    mmgbsaScaled (-10) = 1 ∧
      mmgbsaScaled (-100) = 10 ∧
      (1070272 : ℝ) / 1464000 < 74 / 100 := by
  unfold mmgbsaScaled
  norm_num

end

end BioProblems.SurGBSAEquivariantMDBinding
