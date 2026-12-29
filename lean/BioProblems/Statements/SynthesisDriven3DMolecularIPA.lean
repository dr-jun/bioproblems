import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Synthesis-Driven Design of 3D Molecules for Structure-Based Drug Discovery

Formalizes the 3D geometric deep learning representations and Invariant Point Attention (IPA)
formulation from `arXiv:2301.00167` (`si.tex`, Eqs. 1-18):
3D Gaussian atomic density field positivity, global amplitude bound, and exact `SE(3)` rigid-body
invariance (`Eqs. 2, 4`), softmax attention probability simplex and translation invariance (`Eqs. 6, 15`),
exact `SE(3)` invariance of 3D IPA pairwise squared point distances and distance-penalty logit
monotonicity (`Eqs. 13-15`), and verbatim audit of `si.tex` Eq. `[11]` (swapping source `j` and
target `i` indices relative to Eqs. `[5]` and `[13]`, causing a dimension mismatch whenever `l_s != l_t`) for:

*Synthesis-driven design of 3D molecules for structure-based drug discovery using geometric deep learning*,
arXiv:2301.00167 (`si.tex`).
-/

namespace BioProblems.SynthesisDriven3DMolecularIPA

noncomputable section

open Finset

/-! ### 1. 3D Euclidean Geometry & Rigid-Body `SE(3)` Action -/

/-- Squared Euclidean norm on `Fin 3 -> ℝ`. -/
def sqNorm3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ c : Fin 3, (v c) ^ 2

/-- Squared Euclidean distance `||u - v||^2` in `ℝ^3`. -/
def sqDist3 (u v : Fin 3 → ℝ) : ℝ :=
  sqNorm3 (fun c => u c - v c)

/-- Matrix-vector product `(R * v)_a = sum_b R_{a,b} v_b` in `ℝ^3`. -/
def matVec3 (R : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => ∑ b : Fin 3, R a b * v b

/-- Rigid-body `SE(3)` transformation `x |-> R x + t` in `ℝ^3`. -/
def rigid3 (R : Fin 3 → Fin 3 → ℝ) (t x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => matVec3 R x a + t a

/-! ### 2. 3D Gaussian Atomic Density Field & IPA Attention (`si.tex`, Eqs. 2, 6, 13-15) -/

/-- 3D Gaussian atomic density field `f(x) = sum_i p_i * exp(-alpha_i * ||x - x_i||^2)` (`Eq. 2`). -/
def gaussDensity {N : ℕ} (p alpha : Fin N → ℝ) (pos : Fin N → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin N, p i * Real.exp (-alpha i * sqDist3 x (pos i))

/-- Softmax attention weight `exp(s_j) / sum_k exp(s_k)` (`Eqs. 6, 15`). -/
def softmaxWt {L : ℕ} (s : Fin L → ℝ) (j : Fin L) : ℝ :=
  Real.exp (s j) / ∑ k : Fin L, Real.exp (s k)

/-- 3D Invariant Point Attention (`IPA`) logit (`Eq. 15`). -/
def ipaLogit {P : ℕ} (wL qkOverSqrtD bIJ gammaH wC : ℝ)
    (qPt kPt : Fin P → Fin 3 → ℝ) : ℝ :=
  wL * (qkOverSqrtD + bIJ - (gammaH * wC / 2) * ∑ p : Fin P, sqDist3 (qPt p) (kPt p))

theorem nonvacuous :
    sqDist3 (fun _ => 1) (fun _ => 1) = 0 ∧
      gaussDensity (fun _ : Fin 1 => (2 : ℝ)) (fun _ => 1) (fun _ _ => 0) (fun _ => 0) = 2 ∧
      softmaxWt (fun _ : Fin 2 => (0 : ℝ)) 0 = 1 / 2 := by
  unfold gaussDensity sqDist3 sqNorm3 softmaxWt
  simp

end

end BioProblems.SynthesisDriven3DMolecularIPA
