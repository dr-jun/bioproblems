import Mathlib

/-!
# Unsupervised Protein-Ligand Binding Energy Prediction via Neural Euler's Rotation Equation (NERE)

Source: Jin W, Sarkizova S, Chen X, Hacohen N, Uhler C (2023), *Unsupervised Protein-Ligand
Binding Energy Prediction via Neural Euler's Rotation Equation*, ICML 2023 / `arXiv:2301.10814`.

We formalize the complete rigid-body geometric and equivariance foundations of the NERE layer
(`methods.tex` Eqs. 5–13 & `appendix.tex` Proposition 1) and prove a precise `O(3)` vs `SO(3)`
pseudovector refinement together with the exact non-collinearity invertibility criterion for
the ligand inertia tensor:

1. **Ligand Moment-of-Inertia Tensor `I_N`: Symmetry, Exact Cross-Product Energy, Trace &
   Non-Collinearity Invertibility Criterion** (`TargetInertiaTensorStructure`):
   For centered ligand atomic coordinates `r_i = x_i - μ ∈ ℝ³` (`i : Fin n`), the inertia tensor
   `I_N = ∑_i (‖r_i‖² I_3 - r_i r_iᵀ)` is symmetric, satisfies the exact rotational kinetic energy
   identity `vᵀ I_N v = ∑_i ‖r_i × v‖² ≥ 0` (positive semi-definite), has exact trace
   `tr(I_N) = 2 ∑_i ‖r_i‖²`, and satisfies `vᵀ I_N v = 0 ↔ ∀ i, r_i × v = 0`. Consequently,
   `I_N` is strictly positive definite (and invertible for `ω = I_N⁻¹ τ Δt`) **if and only if**
   the ligand atoms are non-collinear.
2. **Exact `O(3)` / `SO(3)` Equivariance & Axial-Vector Reflection Refinement of Proposition 1**
   (`TargetProposition1EquivarianceAndPseudovectorRefinement`):
   Under any orthogonal transformation `R ∈ O(3)` (`R Rᵀ = Rᵀ R = I_3`, `det R ∈ {+1, -1}`),
   centered coordinates satisfy `r_i' = R r_i`, cross products satisfy
   `(R a) × (R b) = (det R) R (a × b)`, the inertia tensor conjugates identically as
   `I_N' = R I_N Rᵀ` for ALL `R ∈ O(3)`, and torque transforms as an axial pseudovector
   `τ' = (det R) R τ`. Thus, whenever `I_N ω = Δt τ`, the transformed angular velocity
   `ω' = (det R) R ω` solves Euler's rotation equation `I_N' ω' = Δt τ'`. For proper rotations
   `R ∈ SO(3)` (`det R = 1`), this recovers Proposition 1 (`τ' = R τ`, `ω' = R ω`), whereas under
   reflections (`det R = -1`) both `τ` and `ω` acquire a minus sign (`τ' = -R τ`, `ω' = -R ω`).
3. **Rodrigues' Rotation Formula: Axis Invariance, Rigid-Body Isometry & Full `O(3)` Equivariance**
   (`TargetRodriguesRigidBodyEquivariance`):
   For `R_ω x = x + c_1 (ω × x) + c_2 (ω × (ω × x))` with `θ = ‖ω‖`, `c_1 = sin θ / θ`,
   `c_2 = (1 - cos θ) / θ²` (`methods.tex` Eqs. 6–7), `R_ω` fixes the rotation axis (`R_ω ω = ω`),
   preserves all pairwise inner products `⟨R_ω x, R_ω y⟩ = ⟨x, y⟩` and squared norms
   `‖R_ω x‖² = ‖x‖²` (hence all inter-atomic bond lengths and angles), and is **full `O(3)`-equivariant**
   under the pseudovector angular velocity law `ω' = (det R) R ω`:
   `R_{ω'}(R x) = R (R_ω x)` for every `R ∈ O(3)` (even reflections, because `(det R)² = 1`).
-/

namespace BioProblems.Statements.NeuralEulersRotationBindingEnergy

open scoped Classical

/-- 3D Euclidean vector representing atomic coordinates, forces, torque, or angular velocity. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Vec3

def zero : Vec3 := ⟨0, 0, 0⟩
def add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def smul (c : ℝ) (a : Vec3) : Vec3 := ⟨c * a.x, c * a.y, c * a.z⟩
def dot (a b : Vec3) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z
def normSq (a : Vec3) : ℝ := dot a a
def cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def sum {n : ℕ} (f : Fin n → Vec3) : Vec3 :=
  ⟨∑ i : Fin n, (f i).x, ∑ i : Fin n, (f i).y, ∑ i : Fin n, (f i).z⟩

end Vec3

/-- 3×3 real matrix representing rotations `R` and the ligand inertia tensor `I_N`. -/
@[ext]
structure Mat3 where
  m11 : ℝ
  m12 : ℝ
  m13 : ℝ
  m21 : ℝ
  m22 : ℝ
  m23 : ℝ
  m31 : ℝ
  m32 : ℝ
  m33 : ℝ

namespace Mat3

def id : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def transpose (A : Mat3) : Mat3 :=
  ⟨A.m11, A.m21, A.m31,
   A.m12, A.m22, A.m32,
   A.m13, A.m23, A.m33⟩

def trace (A : Mat3) : ℝ := A.m11 + A.m22 + A.m33

def det (A : Mat3) : ℝ :=
  A.m11 * (A.m22 * A.m33 - A.m23 * A.m32) -
  A.m12 * (A.m21 * A.m33 - A.m23 * A.m31) +
  A.m13 * (A.m21 * A.m32 - A.m22 * A.m31)

def mulVec (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨A.m11 * v.x + A.m12 * v.y + A.m13 * v.z,
   A.m21 * v.x + A.m22 * v.y + A.m23 * v.z,
   A.m31 * v.x + A.m32 * v.y + A.m33 * v.z⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21 + A.m13 * B.m31,
   A.m11 * B.m12 + A.m12 * B.m22 + A.m13 * B.m32,
   A.m11 * B.m13 + A.m12 * B.m23 + A.m13 * B.m33,
   A.m21 * B.m11 + A.m22 * B.m21 + A.m23 * B.m31,
   A.m21 * B.m12 + A.m22 * B.m22 + A.m23 * B.m32,
   A.m21 * B.m13 + A.m22 * B.m23 + A.m23 * B.m33,
   A.m31 * B.m11 + A.m32 * B.m21 + A.m33 * B.m31,
   A.m31 * B.m12 + A.m32 * B.m22 + A.m33 * B.m32,
   A.m31 * B.m13 + A.m32 * B.m23 + A.m33 * B.m33⟩

def sum {n : ℕ} (f : Fin n → Mat3) : Mat3 :=
  ⟨∑ i : Fin n, (f i).m11, ∑ i : Fin n, (f i).m12, ∑ i : Fin n, (f i).m13,
   ∑ i : Fin n, (f i).m21, ∑ i : Fin n, (f i).m22, ∑ i : Fin n, (f i).m23,
   ∑ i : Fin n, (f i).m31, ∑ i : Fin n, (f i).m32, ∑ i : Fin n, (f i).m33⟩

/-- Orthogonality condition `R ∈ O(3)`: `R Rᵀ = I` and `Rᵀ R = I`. -/
def IsOrthogonal (R : Mat3) : Prop :=
  R.mul R.transpose = Mat3.id ∧ R.transpose.mul R = Mat3.id

/-- Proper rotation condition `R ∈ SO(3)`: `R ∈ O(3)` and `det R = 1`. -/
def IsProperRotation (R : Mat3) : Prop :=
  IsOrthogonal R ∧ R.det = 1

end Mat3

/-- Single-atom inertia contribution `‖r‖² I_3 - r rᵀ`. -/
def atomInertia (r : Vec3) : Mat3 :=
  ⟨r.y ^ 2 + r.z ^ 2, -(r.x * r.y), -(r.x * r.z),
   -(r.y * r.x), r.x ^ 2 + r.z ^ 2, -(r.y * r.z),
   -(r.z * r.x), -(r.z * r.y), r.x ^ 2 + r.y ^ 2⟩

/-- Ligand moment-of-inertia tensor `I_N = ∑_i (‖r_i‖² I_3 - r_i r_iᵀ)` (`methods.tex` Eq. 11). -/
def inertiaTensor {n : ℕ} (r : Fin n → Vec3) : Mat3 :=
  Mat3.sum (fun i => atomInertia (r i))

/-- Total rotational torque `τ = ∑_i r_i × f_i` (`methods.tex` Eq. 10). -/
def torque {n : ℕ} (r f : Fin n → Vec3) : Vec3 :=
  Vec3.sum (fun i => Vec3.cross (r i) (f i))

/-- Center of mass `μ = (1 / n) ∑_i x_i` of an `n`-atom ligand. -/
noncomputable def centerOfMass {n : ℕ} (x : Fin n → Vec3) : Vec3 :=
  Vec3.smul (1 / (n : ℝ)) (Vec3.sum x)

/-- Rodrigues' rotation action `R_ω x = x + c_1 (ω × x) + c_2 (ω × (ω × x))`
(`methods.tex` Eqs. 6–7) with `θ = ‖ω‖`, `c_1 = sin θ / θ`, `c_2 = (1 - cos θ) / θ²`. -/
noncomputable def rodrigues (ω x : Vec3) : Vec3 :=
  if ω = Vec3.zero then x
  else
    let θ := Real.sqrt (Vec3.normSq ω)
    let c1 := Real.sin θ / θ
    let c2 := (1 - Real.cos θ) / θ ^ 2
    Vec3.add x (Vec3.add (Vec3.smul c1 (Vec3.cross ω x))
      (Vec3.smul c2 (Vec3.cross ω (Vec3.cross ω x))))

/-- Target 1: Ligand inertia tensor symmetry, exact cross-product quadratic form, trace, and
non-collinearity positive-definiteness criterion. -/
def TargetInertiaTensorStructure : Prop :=
  ∀ {n : ℕ} (r : Fin n → Vec3),
    (inertiaTensor r).transpose = inertiaTensor r ∧
    (inertiaTensor r).trace = 2 * ∑ i : Fin n, Vec3.normSq (r i) ∧
    (∀ v : Vec3,
      Vec3.dot v ((inertiaTensor r).mulVec v) = ∑ i : Fin n, Vec3.normSq (Vec3.cross (r i) v) ∧
      0 ≤ Vec3.dot v ((inertiaTensor r).mulVec v) ∧
      (Vec3.dot v ((inertiaTensor r).mulVec v) = 0 ↔ ∀ i : Fin n, Vec3.cross (r i) v = Vec3.zero)) ∧
    ((∀ v : Vec3, v ≠ Vec3.zero → 0 < Vec3.dot v ((inertiaTensor r).mulVec v)) ↔
      (∀ v : Vec3, v ≠ Vec3.zero → ∃ i : Fin n, Vec3.cross (r i) v ≠ Vec3.zero))

/-- Target 2: Exact `O(3)` / `SO(3)` equivariance of center of mass, inertia tensor, torque, and
Euler's rotation equation `I_N ω = Δt τ`, formalizing Proposition 1 of Jin et al. (2023) together
with the exact axial-vector sign factor `det R ∈ {+1, -1}` under reflections. -/
def TargetProposition1EquivarianceAndPseudovectorRefinement : Prop :=
  (∀ R : Mat3, R.IsOrthogonal → R.det = 1 ∨ R.det = -1) ∧
  (∀ (R : Mat3) (a b : Vec3), R.IsOrthogonal →
    Vec3.dot (R.mulVec a) (R.mulVec b) = Vec3.dot a b ∧
    Vec3.cross (R.mulVec a) (R.mulVec b) = Vec3.smul R.det (R.mulVec (Vec3.cross a b))) ∧
  (∀ {n : ℕ} (R : Mat3) (x r f : Fin n → Vec3) (ω : Vec3) (dt : ℝ), R.IsOrthogonal →
    centerOfMass (fun i => R.mulVec (x i)) = R.mulVec (centerOfMass x) ∧
    inertiaTensor (fun i => R.mulVec (r i)) = R.mul ((inertiaTensor r).mul R.transpose) ∧
    torque (fun i => R.mulVec (r i)) (fun i => R.mulVec (f i)) =
      Vec3.smul R.det (R.mulVec (torque r f)) ∧
    ((inertiaTensor r).mulVec ω = Vec3.smul dt (torque r f) →
      (inertiaTensor (fun i => R.mulVec (r i))).mulVec (Vec3.smul R.det (R.mulVec ω)) =
        Vec3.smul dt (torque (fun i => R.mulVec (r i)) (fun i => R.mulVec (f i)))) ∧
    (R.IsProperRotation →
      torque (fun i => R.mulVec (r i)) (fun i => R.mulVec (f i)) = R.mulVec (torque r f) ∧
      ((inertiaTensor r).mulVec ω = Vec3.smul dt (torque r f) →
        (inertiaTensor (fun i => R.mulVec (r i))).mulVec (R.mulVec ω) =
          Vec3.smul dt (torque (fun i => R.mulVec (r i)) (fun i => R.mulVec (f i))))))

/-- Target 3: Rodrigues' rotation axis invariance, exact rigid-body isometry (inner-product and
norm preservation), and full `O(3)` equivariance under the pseudovector angular velocity rule
`ω' = (det R) R ω`. -/
def TargetRodriguesRigidBodyEquivariance : Prop :=
  (∀ ω : Vec3, rodrigues ω ω = ω) ∧
  (∀ (ω x y : Vec3),
    Vec3.dot (rodrigues ω x) (rodrigues ω y) = Vec3.dot x y ∧
    Vec3.normSq (rodrigues ω x) = Vec3.normSq x) ∧
  (∀ (R : Mat3) (ω x : Vec3), R.IsOrthogonal →
    rodrigues (Vec3.smul R.det (R.mulVec ω)) (R.mulVec x) = R.mulVec (rodrigues ω x))

/-- Non-vacuity witness: a non-collinear 3-atom triangular ligand (`(1,0,0), (0,1,0), (-1,-1,0)`)
has strictly positive-definite inertia tensor `diag(2, 2, 4)` (off-diagonals `(-1, -1)`),
and a 90° proper rotation around the z-axis satisfies `R ∈ SO(3)` (`det R = 1`) while a
z-reflection satisfies `R_ref ∈ O(3)` with `det R_ref = -1`. -/
theorem nonvacuous :
    let Rz : Mat3 := ⟨0, -1, 0, 1, 0, 0, 0, 0, 1⟩
    let RefZ : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, -1⟩
    let r : Fin 3 → Vec3 := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨-1, -1, 0⟩]
    Rz.IsProperRotation ∧ RefZ.IsOrthogonal ∧ RefZ.det = -1 ∧
    (inertiaTensor r).trace = 8 := by
  dsimp only
  unfold Mat3.IsProperRotation Mat3.IsOrthogonal Mat3.mul Mat3.transpose Mat3.id Mat3.det
    Mat3.trace inertiaTensor Mat3.sum atomInertia
  refine ⟨⟨⟨by simp, by simp⟩, by norm_num⟩, ⟨by simp, by simp⟩, by norm_num, ?_⟩
  simp [Fin.sum_univ_three]
  norm_num

end BioProblems.Statements.NeuralEulersRotationBindingEnergy
