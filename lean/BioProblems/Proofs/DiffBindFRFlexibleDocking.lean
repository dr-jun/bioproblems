import BioProblems.Statements.DiffBindFRFlexibleDocking
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Formal Proofs for DiffBindFR: SE(3) Equivariant Flexible Protein-Ligand Docking

Complete machine-verified Lean 4.33.1 + Mathlib proofs for
Jintao Zhu, Zhonghui Gu, Jianfeng Pei & Luhua Lai (2023),
*DiffBindFR: An SE(3) Equivariant Network for Flexible Protein-Ligand Docking*,
arXiv:2311.15201 (q-bio.BM; Sections 2-4, Eqs. (1)-(14)).
-/

namespace BioProblems.DiffBindFRFlexibleDocking

noncomputable section

open Finset

/-! ### Private helper lemmas: 3D Euclidean algebra, O(3), SO(3), and Rodrigues -/

private lemma normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma normSq3_eq_zero_iff (u : Fin 3 → ℝ) : normSq3 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq3 dot3 at h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl
    unfold normSq3 dot3
    simp

private lemma normSq3_neg (u : Fin 3 → ℝ) : normSq3 (-u) = normSq3 u := by
  unfold normSq3 dot3
  simp [Pi.neg_apply]

private lemma normSq3_sub_comm (u v : Fin 3 → ℝ) : normSq3 (u - v) = normSq3 (v - u) := by
  unfold normSq3 dot3
  simp only [Pi.sub_apply]
  ring

private lemma matVec3_add (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    matVec3 Q (u + v) = matVec3 Q u + matVec3 Q v := by
  funext i
  unfold matVec3
  simp only [Pi.add_apply]
  ring

private lemma matVec3_sub (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    matVec3 Q (u - v) = matVec3 Q u - matVec3 Q v := by
  funext i
  unfold matVec3
  simp only [Pi.sub_apply]
  ring

private lemma matVec3_smul (Q : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (u : Fin 3 → ℝ) :
    matVec3 Q (c • u) = c • matVec3 Q u := by
  funext i
  unfold matVec3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma matVec3_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    matVec3 (A * B) v = matVec3 A (matVec3 B v) := by
  funext i
  unfold matVec3
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma matVec3_one (v : Fin 3 → ℝ) : matVec3 1 v = v := by
  funext i
  fin_cases i <;> simp [matVec3, Matrix.one_apply]

private lemma matVec3_hatMat (u v : Fin 3 → ℝ) :
    matVec3 (hatMat u) v = cross3 u v := by
  funext i
  fin_cases i <;> simp [matVec3, hatMat, cross3] <;> ring

private lemma eq_of_matVec3_eq {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ v : Fin 3 → ℝ, matVec3 A v = matVec3 B v) : A = B := by
  ext i j
  have hv := congrFun (h (fun k => if k = j then (1 : ℝ) else 0)) i
  fin_cases j <;> simpa [matVec3] using hv

private lemma orthogonal3_mul_transpose {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q) :
    Q * Q.transpose = 1 :=
  mul_eq_one_comm.mp hQ

private lemma orthogonal3_det_sq {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q) :
    Q.det ^ 2 = 1 := by
  have h1 : (Q.transpose * Q).det = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  nlinarith

private lemma orthogonal3_dot3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (u v : Fin 3 → ℝ) : dot3 (matVec3 Q u) (matVec3 Q v) = dot3 u v := by
  have hdot : dot3 (matVec3 Q u) (matVec3 Q v) = dot3 u (matVec3 (Q.transpose * Q) v) := by
    unfold dot3 matVec3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  rw [hdot, hQ, matVec3_one]

private lemma orthogonal3_normSq3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (u : Fin 3 → ℝ) : normSq3 (matVec3 Q u) = normSq3 u :=
  orthogonal3_dot3 hQ u u

private lemma rigidAct_sub (Q : Matrix (Fin 3) (Fin 3) ℝ) (b x y : Fin 3 → ℝ) :
    rigidAct Q b y - rigidAct Q b x = matVec3 Q (y - x) := by
  funext i
  unfold rigidAct matVec3
  simp only [Pi.sub_apply]
  ring

private lemma rigidAct_normSq3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (b x y : Fin 3 → ℝ) : normSq3 (rigidAct Q b y - rigidAct Q b x) = normSq3 (y - x) := by
  rw [rigidAct_sub, orthogonal3_normSq3 hQ]

private lemma transpose_matVec3_cross3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    matVec3 Q.transpose (cross3 (matVec3 Q u) (matVec3 Q v)) = Q.det • cross3 u v := by
  funext i
  rw [Matrix.det_fin_three]
  fin_cases i <;> simp [matVec3, cross3, Matrix.transpose_apply] <;> ring

private lemma orthogonal3_cross3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (u v : Fin 3 → ℝ) :
    cross3 (matVec3 Q u) (matVec3 Q v) = Q.det • matVec3 Q (cross3 u v) := by
  have h1 := congrArg (matVec3 Q) (transpose_matVec3_cross3 Q u v)
  rw [← matVec3_mul, orthogonal3_mul_transpose hQ, matVec3_one, matVec3_smul] at h1
  exact h1

private lemma cross3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    cross3 (c • u) v = c • cross3 u v := by
  funext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma orthogonal3_conj_hatMat {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (u : Fin 3 → ℝ) :
    Q * hatMat u * Q.transpose = hatMat (Q.det • matVec3 Q u) := by
  apply eq_of_matVec3_eq
  intro v
  rw [matVec3_hatMat, cross3_smul_left]
  rw [matVec3_mul, matVec3_mul, matVec3_hatMat]
  have hvv : v = matVec3 Q (matVec3 Q.transpose v) := by
    rw [← matVec3_mul, orthogonal3_mul_transpose hQ, matVec3_one]
  conv_rhs => rw [hvv]
  rw [orthogonal3_cross3 hQ u (matVec3 Q.transpose v)]
  have hdet2 : Q.det * Q.det = 1 := by
    have := orthogonal3_det_sq hQ
    nlinarith
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    matVec3 Q (cross3 u (matVec3 Q.transpose v)) i
      = (Q.det * Q.det) * matVec3 Q (cross3 u (matVec3 Q.transpose v)) i := by rw [hdet2, one_mul]
    _ = Q.det * (Q.det * matVec3 Q (cross3 u (matVec3 Q.transpose v)) i) := by ring

private lemma orthogonal3_conj_rodrigues {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (u : Fin 3 → ℝ) (ω : ℝ) :
    Q * rodrigues u ω * Q.transpose = rodrigues (Q.det • matVec3 Q u) ω := by
  have hQQ : Q * Q.transpose = 1 := orthogonal3_mul_transpose hQ
  have hK : Q * hatMat u * Q.transpose = hatMat (Q.det • matVec3 Q u) :=
    orthogonal3_conj_hatMat hQ u
  have hK2 : Q * (hatMat u * hatMat u) * Q.transpose =
      hatMat (Q.det • matVec3 Q u) * hatMat (Q.det • matVec3 Q u) := by
    calc
      Q * (hatMat u * hatMat u) * Q.transpose
        = (Q * hatMat u * 1) * (hatMat u * Q.transpose) := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Q * hatMat u * (Q.transpose * Q)) * (hatMat u * Q.transpose) := by rw [hQ]
      _ = (Q * hatMat u * Q.transpose) * (Q * hatMat u * Q.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = hatMat (Q.det • matVec3 Q u) * hatMat (Q.det • matVec3 Q u) := by rw [hK]
  unfold rodrigues
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hQQ, hK, hK2]

private lemma hatMat_transpose (u : Fin 3 → ℝ) : (hatMat u).transpose = -(hatMat u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMat]

private lemma hatMat_neg (u : Fin 3 → ℝ) : hatMat (-u) = -(hatMat u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMat]

private lemma hatMat_cube {u : Fin 3 → ℝ} (hu : normSq3 u = 1) :
    hatMat u * hatMat u * hatMat u = -(hatMat u) := by
  unfold normSq3 dot3 at hu
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMat, Matrix.mul_apply, Fin.sum_univ_three]
  · ring
  · linear_combination u 2 * hu
  · linear_combination -(u 1) * hu
  · linear_combination -(u 2) * hu
  · ring
  · linear_combination u 0 * hu
  · linear_combination u 1 * hu
  · linear_combination -(u 0) * hu
  · ring

private lemma rodrigues_isSO3 {u : Fin 3 → ℝ} (hu : normSq3 u = 1) (ω : ℝ) :
    IsSO3 (rodrigues u ω) := by
  constructor
  · unfold IsOrthogonal3
    have hKt : (hatMat u).transpose = -(hatMat u) := hatMat_transpose u
    have hK2t : (hatMat u * hatMat u).transpose = hatMat u * hatMat u := by
      rw [Matrix.transpose_mul, hKt, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hK3 : hatMat u * hatMat u * hatMat u = -(hatMat u) := hatMat_cube hu
    have hK4 : (hatMat u * hatMat u) * (hatMat u * hatMat u) = -(hatMat u * hatMat u) := by
      calc
        (hatMat u * hatMat u) * (hatMat u * hatMat u)
          = (hatMat u * hatMat u * hatMat u) * hatMat u := by simp only [Matrix.mul_assoc]
        _ = (-(hatMat u)) * hatMat u := by rw [hK3]
        _ = -(hatMat u * hatMat u) := by rw [Matrix.neg_mul]
    have hsc : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
    unfold rodrigues
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_smul, hKt, hK2t]
    have hA : (1 + Real.sin ω • -(hatMat u) + (1 - Real.cos ω) • (hatMat u * hatMat u)) *
        (1 + Real.sin ω • hatMat u + (1 - Real.cos ω) • (hatMat u * hatMat u)) =
        1 + (2 * (1 - Real.cos ω) - Real.sin ω ^ 2 - (1 - Real.cos ω) ^ 2) •
          (hatMat u * hatMat u) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, smul_neg]
      rw [hK4]
      have hK3' : hatMat u * (hatMat u * hatMat u) = -(hatMat u) := by
        rw [← Matrix.mul_assoc, hK3]
      rw [hK3, hK3']
      ext a b
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hA]
    have hcoeff : 2 * (1 - Real.cos ω) - Real.sin ω ^ 2 - (1 - Real.cos ω) ^ 2 = 0 := by
      nlinarith [hsc]
    rw [hcoeff, zero_smul, add_zero]
  · unfold rodrigues
    rw [Matrix.det_fin_three]
    unfold normSq3 dot3 at hu
    have hsc : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
    simp [hatMat]
    set s := Real.sin ω
    set c := Real.cos ω
    set r2 := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
    have hr : r2 = 1 := by simpa [r2, sq] using hu
    linear_combination ((1 - c) ^ 2 * r2) * hr + r2 * hsc

private lemma rodrigues_pi_antipodal (u : Fin 3 → ℝ) :
    rodrigues u Real.pi = rodrigues (-u) Real.pi := by
  unfold rodrigues
  rw [Real.sin_pi, Real.cos_pi, hatMat_neg]
  simp

private lemma frobNormSq3_hatMat (u : Fin 3 → ℝ) :
    frobNormSq3 (hatMat u) = 2 * normSq3 u := by
  unfold frobNormSq3 hatMat normSq3 dot3
  simp [Fin.sum_univ_three]
  ring

private lemma matVec3_rodrigues_axis {u : Fin 3 → ℝ} (ω : ℝ) :
    matVec3 (rodrigues u ω) u = u := by
  unfold rodrigues
  have hKu : matVec3 (hatMat u) u = 0 := by
    rw [matVec3_hatMat]
    funext i
    fin_cases i <;> simp [cross3] <;> ring
  have hK2u : matVec3 (hatMat u * hatMat u) u = 0 := by
    rw [matVec3_mul, hKu]
    funext i
    simp [matVec3]
  funext i
  have h1 : matVec3 (1 + Real.sin ω • hatMat u + (1 - Real.cos ω) • (hatMat u * hatMat u)) u i =
      matVec3 1 u i + Real.sin ω * matVec3 (hatMat u) u i +
      (1 - Real.cos ω) * matVec3 (hatMat u * hatMat u) u i := by
    unfold matVec3
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, matVec3_one, hKu, hK2u]
  simp

private lemma matVec3_rodrigues_pi_orth {u w : Fin 3 → ℝ} (hu : normSq3 u = 1)
    (horth : dot3 u w = 0) :
    matVec3 (rodrigues u Real.pi) w = -w := by
  unfold rodrigues
  rw [Real.sin_pi, Real.cos_pi]
  unfold normSq3 dot3 at hu
  unfold dot3 at horth
  funext i
  fin_cases i <;> simp [matVec3, hatMat]
  · linear_combination -2 * w 0 * hu + 2 * u 0 * horth
  · linear_combination -2 * w 1 * hu + 2 * u 1 * horth
  · linear_combination -2 * w 2 * hu + 2 * u 2 * horth

/-! ### Private helper lemmas: VE-SDE calculus, IGSO(3) characters, Wrapped Normal & RMSD -/

private lemma sigmaExp_eq_exp {σmin σmax : ℝ} (hmin : 0 < σmin) (hmax : 0 < σmax) (t : ℝ) :
    sigmaExp σmin σmax t = σmin * Real.exp (t * Real.log (σmax / σmin)) := by
  unfold sigmaExp
  rw [Real.rpow_def_of_pos hmin, Real.rpow_def_of_pos hmax, Real.log_div hmax.ne' hmin.ne']
  calc
    Real.exp (Real.log σmin * (1 - t)) * Real.exp (Real.log σmax * t)
      = Real.exp (Real.log σmin + t * (Real.log σmax - Real.log σmin)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (Real.log σmin) * Real.exp (t * (Real.log σmax - Real.log σmin)) := by
          rw [Real.exp_add]
    _ = σmin * Real.exp (t * (Real.log σmax - Real.log σmin)) := by rw [Real.exp_log hmin]

private lemma so3Char_hasDerivAt (l : ℕ) {ω : ℝ} (hsin : Real.sin (ω / 2) ≠ 0) :
    HasDerivAt (so3Char l) (so3CharDeriv l ω) ω := by
  unfold so3Char so3CharDeriv
  have hnum : HasDerivAt (fun x : ℝ => Real.sin (((l : ℝ) + 1 / 2) * x))
      (Real.cos (((l : ℝ) + 1 / 2) * ω) * ((l : ℝ) + 1 / 2)) ω := by
    have hlin : HasDerivAt (fun x : ℝ => ((l : ℝ) + 1 / 2) * x) ((l : ℝ) + 1 / 2) ω := by
      simpa using (hasDerivAt_id' ω).const_mul ((l : ℝ) + 1 / 2)
    exact (Real.hasDerivAt_sin (((l : ℝ) + 1 / 2) * ω)).comp ω hlin
  have hden : HasDerivAt (fun x : ℝ => Real.sin (x / 2))
      (Real.cos (ω / 2) * (1 / 2 : ℝ)) ω := by
    have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) ω := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ω).div_const (2 : ℝ)
    exact (Real.hasDerivAt_sin (ω / 2)).comp ω hlin
  exact (hnum.div hden hsin).congr_deriv (by ring)

private lemma so3Char_laplacian_hasDerivAt (l : ℕ) (ω : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        ((l : ℝ) + 1 / 2) * Real.cos (((l : ℝ) + 1 / 2) * x) * Real.sin (x / 2) -
          Real.sin (((l : ℝ) + 1 / 2) * x) * ((1 / 2 : ℝ) * Real.cos (x / 2)))
      (-((l : ℝ) * ((l : ℝ) + 1)) * Real.sin (ω / 2) * Real.sin (((l : ℝ) + 1 / 2) * ω)) ω := by
  set a : ℝ := (l : ℝ) + 1 / 2
  have hsin_a : HasDerivAt (fun x : ℝ => Real.sin (a * x)) (Real.cos (a * ω) * a) ω := by
    have hlin : HasDerivAt (fun x : ℝ => a * x) a ω := by
      simpa using (hasDerivAt_id' ω).const_mul a
    exact (Real.hasDerivAt_sin (a * ω)).comp ω hlin
  have hcos_a : HasDerivAt (fun x : ℝ => Real.cos (a * x)) (-Real.sin (a * ω) * a) ω := by
    have hlin : HasDerivAt (fun x : ℝ => a * x) a ω := by
      simpa using (hasDerivAt_id' ω).const_mul a
    exact (Real.hasDerivAt_cos (a * ω)).comp ω hlin
  have hsin_h : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (ω / 2) * (1 / 2 : ℝ)) ω := by
    have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) ω := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ω).div_const (2 : ℝ)
    exact (Real.hasDerivAt_sin (ω / 2)).comp ω hlin
  have hcos_h : HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-Real.sin (ω / 2) * (1 / 2 : ℝ)) ω := by
    have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) ω := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' ω).div_const (2 : ℝ)
    exact (Real.hasDerivAt_cos (ω / 2)).comp ω hlin
  have h1 : HasDerivAt (fun x : ℝ => a * Real.cos (a * x) * Real.sin (x / 2))
      ((a * (-Real.sin (a * ω) * a)) * Real.sin (ω / 2) +
        (a * Real.cos (a * ω)) * (Real.cos (ω / 2) * (1 / 2 : ℝ))) ω :=
    (hcos_a.const_mul a).mul hsin_h
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (a * x) * ((1 / 2 : ℝ) * Real.cos (x / 2)))
      ((Real.cos (a * ω) * a) * ((1 / 2 : ℝ) * Real.cos (ω / 2)) +
        Real.sin (a * ω) * ((1 / 2 : ℝ) * (-Real.sin (ω / 2) * (1 / 2 : ℝ)))) ω :=
    hsin_a.mul (hcos_h.const_mul (1 / 2 : ℝ))
  refine (h1.sub h2).congr_deriv ?_
  dsimp only [a]
  ring

private lemma sin_half_odd_pi (l : ℕ) :
    Real.sin (((l : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ l := by
  induction l with
  | zero =>
    have h : (((0 : ℕ) : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 := by push_cast; ring
    rw [h, Real.sin_pi_div_two]
    norm_num
  | succ k ih =>
    have h : (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi =
        (((k : ℝ) + 1 / 2) * Real.pi) + Real.pi := by
      push_cast
      ring
    rw [h, Real.sin_add_pi, ih, pow_succ]
    ring

private lemma cos_half_odd_pi (l : ℕ) :
    Real.cos (((l : ℝ) + 1 / 2) * Real.pi) = 0 := by
  induction l with
  | zero =>
    have h : (((0 : ℕ) : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 := by push_cast; ring
    rw [h, Real.cos_pi_div_two]
  | succ k ih =>
    have h : (((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi =
        (((k : ℝ) + 1 / 2) * Real.pi) + Real.pi := by
      push_cast
      ring
    rw [h, Real.cos_add_pi, ih, neg_zero]

private lemma wnTerm1D_pos (σ θ : ℝ) (d : ℤ) : 0 < wnTerm1D σ θ d :=
  Real.exp_pos _

private lemma wnTrunc1D_pos (N : ℕ) (σ θ : ℝ) : 0 < wnTrunc1D N σ θ := by
  unfold wnTrunc1D
  apply Finset.sum_pos
  · intro d _
    exact wnTerm1D_pos σ θ d
  · refine ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma wnTruncAntipodal_pos (N : ℕ) (σ θ : ℝ) : 0 < wnTruncAntipodal N σ θ := by
  unfold wnTruncAntipodal
  apply Finset.sum_pos
  · intro d _
    exact wnTerm1D_pos σ θ d
  · refine ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma wnTerm1D_summable {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    Summable (wnTerm1D σ θ) := by
  let r : ℝ := Real.exp (-(Real.pi ^ 2 / (2 * σ ^ 2)))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr_nonneg hr_lt_one
  have hgeom_int : Summable (fun d : ℤ => r ^ d.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa using hgeom
    · simpa using hgeom
  let M : ℕ := Nat.ceil (|θ| / Real.pi) + 1
  have hM : |θ| / Real.pi ≤ (M : ℝ) := by
    have hc : |θ| / Real.pi ≤ (Nat.ceil (|θ| / Real.pi) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (|θ| / Real.pi) : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith
    linarith
  have hcomp : Summable (fun d : ℤ => if d.natAbs ≤ M then wnTerm1D σ θ d else r ^ d.natAbs) := by
    have hfin : Set.Finite {d : ℤ | d.natAbs ≤ M} := by
      refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset ?_
      intro d hd
      change d.natAbs ≤ M at hd
      simp only [Set.mem_Icc]
      omega
    refine Summable.congr_cofinite hgeom_int ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro d hd
    change ¬ (r ^ d.natAbs = if d.natAbs ≤ M then wnTerm1D σ θ d else r ^ d.natAbs) at hd
    change d.natAbs ≤ M
    by_contra hlt
    exact hd (if_neg hlt).symm
  refine Summable.of_nonneg_of_le (fun d => (wnTerm1D_pos σ θ d).le) ?_ hcomp
  intro d
  by_cases hle : d.natAbs ≤ M
  · simp [hle]
  · simp only [hle, ite_false]
    have hd_gt : (M : ℝ) < (d.natAbs : ℝ) := by
      exact_mod_cast (Nat.lt_of_not_ge hle)
    have htheta : |θ| ≤ Real.pi * (d.natAbs : ℝ) := by
      have h1 : |θ| / Real.pi < (d.natAbs : ℝ) := lt_of_le_of_lt hM hd_gt
      have h2 := (div_lt_iff₀ Real.pi_pos).mp h1
      linarith
    have htri : Real.pi * (d.natAbs : ℝ) ≤ |θ + 2 * Real.pi * (d : ℝ)| := by
      have habs_d : |(d : ℝ)| = (d.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h2pi : |2 * Real.pi * (d : ℝ)| = 2 * Real.pi * (d.natAbs : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, habs_d]
      have hsub := abs_sub_abs_le_abs_sub (2 * Real.pi * (d : ℝ)) (-θ)
      rw [sub_neg_eq_add, add_comm, abs_neg, h2pi] at hsub
      linarith
    have hsq1 : (Real.pi * (d.natAbs : ℝ)) ^ 2 ≤ (θ + 2 * Real.pi * (d : ℝ)) ^ 2 := by
      have hnonneg : 0 ≤ Real.pi * (d.natAbs : ℝ) := by positivity
      have hsq := mul_self_le_mul_self hnonneg htri
      simpa [sq, sq_abs] using hsq
    have hnat_ge : (d.natAbs : ℝ) ≤ (d.natAbs : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (d.natAbs : ℝ) := by
        have : 1 ≤ d.natAbs := by omega
        exact_mod_cast this
      nlinarith
    have hexp_le : -((θ + 2 * Real.pi * (d : ℝ)) ^ 2) / (2 * σ ^ 2) ≤
        ((d.natAbs : ℕ) : ℝ) * (-(Real.pi ^ 2 / (2 * σ ^ 2))) := by
      have hden : 0 < 2 * σ ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
      have hstep : Real.pi ^ 2 * (d.natAbs : ℝ) ≤ (Real.pi * (d.natAbs : ℝ)) ^ 2 := by
        nlinarith [hnat_ge, hpi2]
      have hrhs : ((d.natAbs : ℝ) * -(Real.pi ^ 2 / (2 * σ ^ 2))) * (2 * σ ^ 2) =
          -(Real.pi ^ 2 * (d.natAbs : ℝ)) := by
        field_simp [hden.ne']
      rw [hrhs]
      linarith
    unfold wnTerm1D
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hexp_le

private lemma rmsdSq_nonneg {N : ℕ} (X Y : Fin N → Fin 3 → ℝ) : 0 ≤ rmsdSq X Y := by
  unfold rmsdSq
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => normSq3_nonneg _)
  · exact Nat.cast_nonneg N

private lemma rmsd_nonneg {N : ℕ} (X Y : Fin N → Fin 3 → ℝ) : 0 ≤ rmsd X Y :=
  Real.sqrt_nonneg _

private lemma rmsd_eq_zero_iff {N : ℕ} (hN : 0 < N) (X Y : Fin N → Fin 3 → ℝ) :
    rmsd X Y = 0 ↔ X = Y := by
  constructor
  · intro h
    unfold rmsd rmsdSq at h
    have hsq : (∑ i : Fin N, normSq3 (X i - Y i)) / (N : ℝ) = 0 :=
      (Real.sqrt_eq_zero (rmsdSq_nonneg X Y)).mp h
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum : ∑ i : Fin N, normSq3 (X i - Y i) = 0 :=
      (div_eq_zero_iff.mp hsq).resolve_right hNpos.ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => normSq3_nonneg (X i - Y i))).mp hsum
    funext i
    have hi := (normSq3_eq_zero_iff (X i - Y i)).mp (hall i (Finset.mem_univ i))
    exact sub_eq_zero.mp hi
  · rintro rfl
    unfold rmsd rmsdSq
    simp [normSq3, dot3]

private lemma rmsd_symm {N : ℕ} (X Y : Fin N → Fin 3 → ℝ) : rmsd X Y = rmsd Y X := by
  unfold rmsd rmsdSq
  congr 2
  refine Finset.sum_congr rfl (fun i _ => normSq3_sub_comm (X i) (Y i))

private lemma rmsd_perm_both {N : ℕ} (π : Equiv.Perm (Fin N)) (X Y : Fin N → Fin 3 → ℝ) :
    rmsd (fun i => X (π i)) (fun i => Y (π i)) = rmsd X Y := by
  unfold rmsd rmsdSq
  congr 2
  exact Equiv.sum_comp π (fun i => normSq3 (X i - Y i))

private lemma rmsd_rigidAct {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsOrthogonal3 Q)
    (b : Fin 3 → ℝ) (X Y : Fin N → Fin 3 → ℝ) :
    rmsd (fun i => rigidAct Q b (X i)) (fun i => rigidAct Q b (Y i)) = rmsd X Y := by
  unfold rmsd rmsdSq
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [normSq3_sub_comm, rigidAct_normSq3 hQ, normSq3_sub_comm]

private lemma rmsd_triangle {N : ℕ} (hN : 0 < N) (X Y Z : Fin N → Fin 3 → ℝ) :
    rmsd X Z ≤ rmsd X Y + rmsd Y Z := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let a : Fin N → Fin 3 → ℝ := fun i => X i - Y i
  let b : Fin N → Fin 3 → ℝ := fun i => Y i - Z i
  have hsum_a : ∑ i : Fin N, normSq3 (a i) =
      ∑ p : Fin N × Fin 3, (a p.1 p.2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold normSq3 dot3
    simp only [Fin.sum_univ_three]
    ring
  have hsum_b : ∑ i : Fin N, normSq3 (b i) =
      ∑ p : Fin N × Fin 3, (b p.1 p.2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold normSq3 dot3
    simp only [Fin.sum_univ_three]
    ring
  have hsum_ab : ∑ i : Fin N, dot3 (a i) (b i) =
      ∑ p : Fin N × Fin 3, a p.1 p.2 * b p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold dot3
    simp only [Fin.sum_univ_three]
  have hcs : (∑ i : Fin N, dot3 (a i) (b i)) ^ 2 ≤
      (∑ i : Fin N, normSq3 (a i)) * (∑ i : Fin N, normSq3 (b i)) := by
    rw [hsum_ab, hsum_a, hsum_b]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin N × Fin 3 => a p.1 p.2)
      (fun p => b p.1 p.2)
  have hdot_le : ∑ i : Fin N, dot3 (a i) (b i) ≤
      Real.sqrt (∑ i : Fin N, normSq3 (a i)) * Real.sqrt (∑ i : Fin N, normSq3 (b i)) := by
    have hnnA : 0 ≤ ∑ i : Fin N, normSq3 (a i) := Finset.sum_nonneg (fun i _ => normSq3_nonneg _)
    have hnnB : 0 ≤ ∑ i : Fin N, normSq3 (b i) := Finset.sum_nonneg (fun i _ => normSq3_nonneg _)
    rw [← Real.sqrt_mul hnnA]
    exact Real.le_sqrt_of_sq_le hcs
  have hexpand : ∑ i : Fin N, normSq3 (X i - Z i) =
      (∑ i : Fin N, normSq3 (a i)) + 2 * (∑ i : Fin N, dot3 (a i) (b i)) +
      (∑ i : Fin N, normSq3 (b i)) := by
    have hpt : ∀ i : Fin N, normSq3 (X i - Z i) =
        normSq3 (a i) + 2 * dot3 (a i) (b i) + normSq3 (b i) := by
      intro i
      unfold normSq3 dot3 a b
      simp only [Pi.sub_apply]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiv_le : rmsdSq X Z ≤ (rmsd X Y + rmsd Y Z) ^ 2 := by
    unfold rmsd rmsdSq
    have hnnA : 0 ≤ (∑ i : Fin N, normSq3 (a i)) / (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun i _ => normSq3_nonneg _)) hNpos.le
    have hnnB : 0 ≤ (∑ i : Fin N, normSq3 (b i)) / (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun i _ => normSq3_nonneg _)) hNpos.le
    have hsqA : Real.sqrt ((∑ i : Fin N, normSq3 (a i)) / (N : ℝ)) ^ 2 =
        (∑ i : Fin N, normSq3 (a i)) / (N : ℝ) := Real.sq_sqrt hnnA
    have hsqB : Real.sqrt ((∑ i : Fin N, normSq3 (b i)) / (N : ℝ)) ^ 2 =
        (∑ i : Fin N, normSq3 (b i)) / (N : ℝ) := Real.sq_sqrt hnnB
    have hprod : Real.sqrt ((∑ i : Fin N, normSq3 (a i)) / (N : ℝ)) *
        Real.sqrt ((∑ i : Fin N, normSq3 (b i)) / (N : ℝ)) =
        (Real.sqrt (∑ i : Fin N, normSq3 (a i)) * Real.sqrt (∑ i : Fin N, normSq3 (b i))) /
          (N : ℝ) := by
      rw [Real.sqrt_div (Finset.sum_nonneg (fun i _ => normSq3_nonneg _)),
        Real.sqrt_div (Finset.sum_nonneg (fun i _ => normSq3_nonneg _))]
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hNpos.le
      calc
        Real.sqrt (∑ i : Fin N, normSq3 (a i)) / Real.sqrt (N : ℝ) *
            (Real.sqrt (∑ i : Fin N, normSq3 (b i)) / Real.sqrt (N : ℝ))
          = (Real.sqrt (∑ i : Fin N, normSq3 (a i)) * Real.sqrt (∑ i : Fin N, normSq3 (b i))) /
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = (Real.sqrt (∑ i : Fin N, normSq3 (a i)) * Real.sqrt (∑ i : Fin N, normSq3 (b i))) /
              (N : ℝ) := by rw [hsqN]
    have hA_eq : (∑ i : Fin N, normSq3 (X i - Y i)) / (N : ℝ) =
        (∑ i : Fin N, normSq3 (a i)) / (N : ℝ) := rfl
    have hB_eq : (∑ i : Fin N, normSq3 (Y i - Z i)) / (N : ℝ) =
        (∑ i : Fin N, normSq3 (b i)) / (N : ℝ) := rfl
    rw [hA_eq, hB_eq]
    have hstep : (Real.sqrt ((∑ i : Fin N, normSq3 (a i)) / (N : ℝ)) +
        Real.sqrt ((∑ i : Fin N, normSq3 (b i)) / (N : ℝ))) ^ 2 =
        (∑ i : Fin N, normSq3 (a i)) / (N : ℝ) +
        2 * ((Real.sqrt (∑ i : Fin N, normSq3 (a i)) * Real.sqrt (∑ i : Fin N, normSq3 (b i))) /
          (N : ℝ)) +
        (∑ i : Fin N, normSq3 (b i)) / (N : ℝ) := by
      have h := add_sq (Real.sqrt ((∑ i : Fin N, normSq3 (a i)) / (N : ℝ)))
        (Real.sqrt ((∑ i : Fin N, normSq3 (b i)) / (N : ℝ)))
      rw [hsqA, hsqB] at h
      linarith [h, hprod]
    rw [hstep, hexpand]
    have hdiv : ((∑ i : Fin N, normSq3 (a i)) + 2 * (∑ i : Fin N, dot3 (a i) (b i)) +
        (∑ i : Fin N, normSq3 (b i))) / (N : ℝ) =
        (∑ i : Fin N, normSq3 (a i)) / (N : ℝ) +
        2 * ((∑ i : Fin N, dot3 (a i) (b i)) / (N : ℝ)) +
        (∑ i : Fin N, normSq3 (b i)) / (N : ℝ) := by ring
    rw [hdiv]
    have hdiv_dot : (∑ i : Fin N, dot3 (a i) (b i)) / (N : ℝ) ≤
        (Real.sqrt (∑ i : Fin N, normSq3 (a i)) * Real.sqrt (∑ i : Fin N, normSq3 (b i))) /
          (N : ℝ) := div_le_div_of_nonneg_right hdot_le hNpos.le
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (rmsd_nonneg X Y) (rmsd_nonneg Y Z), hdiv_le⟩

/-! ### Theorem 1: VE-SDE Schedule, Diffusion Coefficient, DSM Optimality & Eq. (5) Audit -/

/-- **Theorem 1 (VE-SDE Noise Schedule, Score Matching & Eq. (5) Errata Audit)**:
    For the DiffBindFR exponential noise schedule `σ(t) = σ_min^(1-t) σ_max^t` (Eq. (4))
    with `0 < σ_min < σ_max`:
    1. Exact endpoints `σ(0) = σ_min`, `σ(1) = σ_max`, strict positivity, and strict monotonicity.
    2. Exact VE-SDE diffusion coefficient identity `d(σ^2)/dt = g(t)^2 = 2 ln(σ_max/σ_min) σ(t)^2 > 0`.
    3. Exact integrated transition variance `σ(t)^2 - σ_min^2` vanishes at `t = 0`, is strictly
       less than `σ(t)^2`, and has relative offset `(σ_min / σ_max)^(2t)`.
    4. Exact Denoising Score Matching (Eq. (3)) quadratic optimality for any normalized mixture of
       conditional scores and unit-normalization identity `λ(t) · (d / σ^2) = 1`.
    5. Eq. (5) / line 225 errata audit: using variance `σ_T` instead of `σ_T^2` multiplies the
       score by `σ_T` (wrong whenever `σ_T ≠ 1, x ≠ x_0`), and omitting `log` multiplies the score
       by the Gaussian density `< 1/2` for all `σ ≥ 1`. -/
theorem solution_ve_sde_schedule_and_eq5_audit
    {σmin σmax : ℝ} (hmin : 0 < σmin) (hminmax : σmin < σmax) (t : ℝ) :
    (sigmaExp σmin σmax 0 = σmin ∧
      sigmaExp σmin σmax 1 = σmax ∧
      0 < sigmaExp σmin σmax t ∧
      (∀ t1 t2 : ℝ, t1 < t2 → sigmaExp σmin σmax t1 < sigmaExp σmin σmax t2) ∧
      HasDerivAt (fun s => (sigmaExp σmin σmax s) ^ 2) ((veDiffCoeff σmin σmax t) ^ 2) t ∧
      0 < (veDiffCoeff σmin σmax t) ^ 2 ∧
      veExactVar σmin σmax 0 = 0 ∧
      veExactVar σmin σmax t < (sigmaExp σmin σmax t) ^ 2 ∧
      ((sigmaExp σmin σmax t) ^ 2 - veExactVar σmin σmax t) / (sigmaExp σmin σmax t) ^ 2 =
        (σmin / σmax) ^ (2 * t)) ∧
    (∀ (K : ℕ) (w u : Fin K → ℝ) (_hw : ∑ i : Fin K, w i = 1) (s : ℝ),
      let ubar := ∑ i : Fin K, w i * u i
      ∑ i : Fin K, w i * (s - u i) ^ 2 =
        (s - ubar) ^ 2 + ∑ i : Fin K, w i * (ubar - u i) ^ 2) ∧
    (∀ d σ : ℝ, 0 < d → 0 < σ → dsmWeightGauss d σ * (d / σ ^ 2) = 1) ∧
    (∀ σ x x0 : ℝ, 0 < σ →
      gaussScorePublishedVarBug σ x x0 = σ * gaussScore σ x x0 ∧
      (σ ≠ 1 → x ≠ x0 → gaussScorePublishedVarBug σ x x0 ≠ gaussScore σ x x0)) ∧
    (∀ σ x x0 : ℝ, 1 ≤ σ →
      0 < gaussDensity1D σ x x0 ∧
      gaussDensity1D σ x x0 < 1 / 2 ∧
      |gaussMissingLogScore σ x x0| ≤ (1 / 2 : ℝ) * |gaussScore σ x x0|) := by
  have hmax : 0 < σmax := lt_trans hmin hminmax
  have hratio_gt : 1 < σmax / σmin := (one_lt_div hmin).mpr hminmax
  have hlog_pos : 0 < Real.log (σmax / σmin) := Real.log_pos hratio_gt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold sigmaExp
    simp
  · unfold sigmaExp
    simp
  · rw [sigmaExp_eq_exp hmin hmax]
    positivity
  · intro t1 t2 ht
    rw [sigmaExp_eq_exp hmin hmax t1, sigmaExp_eq_exp hmin hmax t2]
    apply mul_lt_mul_of_pos_left _ hmin
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right ht hlog_pos)
  · have hfn : (fun s : ℝ => (sigmaExp σmin σmax s) ^ 2) =
        fun s : ℝ => σmin ^ 2 * Real.exp (2 * Real.log (σmax / σmin) * s) := by
      funext s
      rw [sigmaExp_eq_exp hmin hmax s, mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hfn]
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.log (σmax / σmin) * s)
        (2 * Real.log (σmax / σmin)) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * Real.log (σmax / σmin))
    have hexp := (Real.hasDerivAt_exp (2 * Real.log (σmax / σmin) * t)).comp t hlin
    have hd := hexp.const_mul (σmin ^ 2)
    refine hd.congr_deriv ?_
    unfold veDiffCoeff
    rw [sigmaExp_eq_exp hmin hmax t, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (σmax / σmin)), ← Real.exp_nat_mul]
    have harg : (2 : ℕ) * (t * Real.log (σmax / σmin)) = 2 * Real.log (σmax / σmin) * t := by
      push_cast
      ring
    rw [harg]
    ring
  · unfold veDiffCoeff
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (σmax / σmin))]
    have hs : 0 < sigmaExp σmin σmax t := by
      rw [sigmaExp_eq_exp hmin hmax]
      positivity
    positivity
  · unfold veExactVar sigmaExp
    simp
  · unfold veExactVar
    nlinarith [sq_pos_of_pos hmin]
  · unfold veExactVar
    have hnum : (sigmaExp σmin σmax t) ^ 2 - ((sigmaExp σmin σmax t) ^ 2 - σmin ^ 2) =
        σmin ^ 2 := by ring
    rw [hnum, sigmaExp_eq_exp hmin hmax t, mul_pow]
    have hsig2 : σmin ^ 2 ≠ 0 := (sq_pos_of_pos hmin).ne'
    have hexp_pos : 0 < Real.exp (t * Real.log (σmax / σmin)) ^ 2 := by positivity
    rw [div_eq_iff (mul_ne_zero hsig2 hexp_pos.ne')]
    rw [Real.rpow_def_of_pos (div_pos hmin hmax), Real.log_div hmin.ne' hmax.ne',
      Real.log_div hmax.ne' hmin.ne']
    rw [← Real.exp_nat_mul]
    calc
      σmin ^ 2 = σmin ^ 2 * 1 := by ring
      _ = σmin ^ 2 * Real.exp 0 := by rw [Real.exp_zero]
      _ = σmin ^ 2 * Real.exp ((Real.log σmin - Real.log σmax) * (2 * t) +
            (2 : ℕ) * (t * (Real.log σmax - Real.log σmin))) := by
          congr 2; push_cast; ring
      _ = σmin ^ 2 * (Real.exp ((Real.log σmin - Real.log σmax) * (2 * t)) *
            Real.exp ((2 : ℕ) * (t * (Real.log σmax - Real.log σmin)))) := by
          rw [Real.exp_add]
      _ = Real.exp ((Real.log σmin - Real.log σmax) * (2 * t)) *
            (σmin ^ 2 * Real.exp ((2 : ℕ) * (t * (Real.log σmax - Real.log σmin)))) := by ring
  · intro K w u hw s
    dsimp only
    set ubar := ∑ i : Fin K, w i * u i
    have hpt : ∀ i : Fin K, w i * (s - u i) ^ 2 =
        w i * (s - ubar) ^ 2 + 2 * (s - ubar) * (w i * (ubar - u i)) + w i * (ubar - u i) ^ 2 := by
      intro i; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hcross : ∑ i : Fin K, w i * (ubar - u i) = 0 := by
      have h1 : ∀ i : Fin K, w i * (ubar - u i) = w i * ubar - w i * u i := fun i => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
      exact sub_self ubar
    rw [hw, one_mul, hcross, mul_zero, add_zero]
  · intro d σ hd hσ
    unfold dsmWeightGauss
    field_simp [hd.ne', hσ.ne']
  · intro σ x x0 hσ
    unfold gaussScorePublishedVarBug gaussScore
    constructor
    · field_simp [hσ.ne']
    · intro hne1 hnex heq
      have hmul : -(x - x0) / σ = σ * (-(x - x0) / σ ^ 2) := by field_simp [hσ.ne']
      rw [hmul] at heq
      have hnz : -(x - x0) / σ ^ 2 ≠ 0 := by
        apply div_ne_zero
        · exact neg_ne_zero.mpr (sub_ne_zero.mpr hnex)
        · exact (sq_pos_of_pos hσ).ne'
      have h1 : σ = 1 := by
        have h2 : (σ - 1) * (-(x - x0) / σ ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp h2 with hsub | h0
        · linarith
        · exact absurd h0 hnz
      exact hne1 h1
  · intro σ x x0 hσ1
    have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
    have hden_gt : 2 < Real.sqrt (2 * Real.pi) * σ := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      nlinarith
    have hdens_pos : 0 < gaussDensity1D σ x x0 := by
      unfold gaussDensity1D
      have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      positivity
    have hexp_le : Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnum : 0 ≤ (x - x0) ^ 2 := sq_nonneg _
      have hden : 0 < 2 * σ ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
    have hinv_lt : (Real.sqrt (2 * Real.pi) * σ)⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hden_gt
    have hdens_lt : gaussDensity1D σ x x0 < 1 / 2 := by
      unfold gaussDensity1D
      have hinv_pos : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
        have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        positivity
      calc
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - x0) ^ 2) / (2 * σ ^ 2))
          ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp_le hinv_pos.le
        _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ := mul_one _
        _ < 1 / 2 := hinv_lt
    refine ⟨hdens_pos, hdens_lt, ?_⟩
    unfold gaussMissingLogScore
    rw [abs_mul, abs_of_pos hdens_pos]
    exact mul_le_mul_of_nonneg_right hdens_lt.le (abs_nonneg _)

/-! ### Theorem 2: SO(3) Geometry, IGSO(3) Heat Kernel Eigenfunctions & Eqs. (6)-(8) Audit -/

/-- **Theorem 2 (IGSO(3) Heat Kernel Eigenfunctions, Cut-Locus Smoothness & Eqs. (6)-(8) Audit)**:
    1. Every spin-`l` character `χ_l(ω)` is an exact eigenfunction of the radial SO(3)
       Laplace-Beltrami operator with eigenvalue `-l(l+1)`.
    2. Each Eq. (8) mode solves the exact heat equation `∂_s u = (1/2) Δ_{SO(3)} u` in the
       diffusion variance `s = ε^2`, proving `ε` is a scale/standard-deviation parameter rather
       than a variance (auditing Sec. 2.2 line 241).
    3. Every character `χ_l` is even, satisfies `χ_l(π) = (-1)^l`, and has zero derivative at
       `ω = π`; hence every truncated IGSO(3) density `f_N` has zero derivative at the SO(3)
       antipodal cut locus `ω = π`. For `N = 1`, `f_1(ω; ε) = 1 + 3 exp(-ε^2)(1 + 2 cos ω)` has
       strictly negative derivative `-6 exp(-ε^2) sin ω < 0` on `(0, π)`.
    4. Every unit axis `u ∈ S^2` produces `R(u, ω) ∈ SO(3)`, satisfies antipodal cut-locus
       identification `R(u, π) = R(-u, π)`, and has `‖[u]_×‖_F^2 = 2` (auditing Eq. (6) / L229). -/
theorem solution_igso3_heat_kernel_and_eq6_eq8_audit :
    (∀ (l : ℕ) (ω : ℝ), Real.sin (ω / 2) ≠ 0 →
      HasDerivAt (so3Char l) (so3CharDeriv l ω) ω ∧
      HasDerivAt (fun x => (Real.sin (x / 2)) ^ 2 * so3CharDeriv l x)
        (-((l : ℝ) * ((l : ℝ) + 1)) * (Real.sin (ω / 2)) ^ 2 * so3Char l ω) ω) ∧
    (∀ (l : ℕ) (s ε ω : ℝ),
      HasDerivAt (fun τ => igso3ModeVar l τ ω)
        (-(1 / 2 : ℝ) * ((l : ℝ) * ((l : ℝ) + 1)) * igso3ModeVar l s ω) s ∧
      igso3Mode l ε ω = igso3ModeVar l (ε ^ 2) ω ∧
      HasDerivAt (fun e => igso3Mode l e ω)
        (-ε * ((l : ℝ) * ((l : ℝ) + 1)) * igso3Mode l ε ω) ε) ∧
    (∀ (l : ℕ) (ω : ℝ),
      so3Char l (-ω) = so3Char l ω ∧
      so3Char l Real.pi = (-1 : ℝ) ^ l ∧
      HasDerivAt (so3Char l) 0 Real.pi) ∧
    (∀ (N : ℕ) (ε : ℝ), HasDerivAt (igso3Trunc N ε) 0 Real.pi) ∧
    (∀ (ε ω : ℝ), Real.sin (ω / 2) ≠ 0 →
      igso3Trunc 1 ε ω = 1 + 3 * Real.exp (-(ε ^ 2)) * (1 + 2 * Real.cos ω)) ∧
    (∀ (ε ω : ℝ), 0 < ω → ω < Real.pi →
      HasDerivAt (igso3Trunc 1 ε) (-6 * Real.exp (-(ε ^ 2)) * Real.sin ω) ω ∧
      -6 * Real.exp (-(ε ^ 2)) * Real.sin ω < 0) ∧
    (∀ (u : Fin 3 → ℝ) (ω : ℝ), normSq3 u = 1 →
      IsSO3 (rodrigues u ω) ∧
      rodrigues u Real.pi = rodrigues (-u) Real.pi ∧
      frobNormSq3 (hatMat u) = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l ω hsin
    refine ⟨so3Char_hasDerivAt l hsin, ?_⟩
    have heq_nhds :
        (fun x => (Real.sin (x / 2)) ^ 2 * so3CharDeriv l x) =ᶠ[nhds ω]
        (fun x => ((l : ℝ) + 1 / 2) * Real.cos (((l : ℝ) + 1 / 2) * x) * Real.sin (x / 2) -
          Real.sin (((l : ℝ) + 1 / 2) * x) * ((1 / 2 : ℝ) * Real.cos (x / 2))) := by
      have hcont : ContinuousAt (fun x : ℝ => Real.sin (x / 2)) ω :=
        (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
      have hne : ∀ᶠ x in nhds ω, Real.sin (x / 2) ≠ 0 := hcont.eventually_ne hsin
      refine hne.mono (fun x hx => ?_)
      unfold so3CharDeriv
      have hx2 : (Real.sin (x / 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hx
      field_simp [hx2]
    have hderiv := (so3Char_laplacian_hasDerivAt l ω).congr_of_eventuallyEq heq_nhds
    refine hderiv.congr_deriv ?_
    unfold so3Char
    field_simp [hsin]
  · intro l s ε ω
    refine ⟨?_, rfl, ?_⟩
    · unfold igso3ModeVar
      have hlin : HasDerivAt (fun τ : ℝ => -((l : ℝ) * ((l : ℝ) + 1) * τ / 2))
          (-((l : ℝ) * ((l : ℝ) + 1) / 2)) s := by
        have h := (hasDerivAt_id' s).const_mul (-((l : ℝ) * ((l : ℝ) + 1) / 2))
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun τ => by ring))).congr_deriv
          (by ring)
      have hexp := (Real.hasDerivAt_exp (-((l : ℝ) * ((l : ℝ) + 1) * s / 2))).comp s hlin
      have hd := (hexp.const_mul (2 * (l : ℝ) + 1)).mul_const (so3Char l ω)
      exact hd.congr_deriv (by ring)
    · unfold igso3Mode
      have hsq : HasDerivAt (fun e : ℝ => -((l : ℝ) * ((l : ℝ) + 1) * e ^ 2 / 2))
          (-((l : ℝ) * ((l : ℝ) + 1)) * ε) ε := by
        have h := ((hasDerivAt_pow 2 ε).const_mul (-((l : ℝ) * ((l : ℝ) + 1) / 2)))
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun e => by ring))).congr_deriv
          (by ring)
      have hexp := (Real.hasDerivAt_exp (-((l : ℝ) * ((l : ℝ) + 1) * ε ^ 2 / 2))).comp ε hsq
      have hd := (hexp.const_mul (2 * (l : ℝ) + 1)).mul_const (so3Char l ω)
      exact hd.congr_deriv (by ring)
  · intro l ω
    refine ⟨?_, ?_, ?_⟩
    · unfold so3Char
      have h1 : ((l : ℝ) + 1 / 2) * (-ω) = -(((l : ℝ) + 1 / 2) * ω) := by ring
      have h2 : (-ω) / 2 = -(ω / 2) := by ring
      rw [h1, h2, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
    · unfold so3Char
      rw [sin_half_odd_pi l, Real.sin_pi_div_two, div_one]
    · have hsin_pi : Real.sin (Real.pi / 2) ≠ 0 := by
        rw [Real.sin_pi_div_two]; norm_num
      have hd := so3Char_hasDerivAt l hsin_pi
      refine hd.congr_deriv ?_
      unfold so3CharDeriv
      rw [cos_half_odd_pi l, Real.cos_pi_div_two]
      simp
  · intro N ε
    have hsum : HasDerivAt (fun ω : ℝ => ∑ l ∈ Finset.range (N + 1), igso3Mode l ε ω)
        (∑ _l ∈ Finset.range (N + 1), (0 : ℝ)) Real.pi := by
      apply HasDerivAt.fun_sum
      intro l _
      unfold igso3Mode
      have hsin_pi : Real.sin (Real.pi / 2) ≠ 0 := by
        rw [Real.sin_pi_div_two]; norm_num
      have h0 : HasDerivAt (so3Char l) 0 Real.pi := by
        refine (so3Char_hasDerivAt l hsin_pi).congr_deriv ?_
        unfold so3CharDeriv
        rw [cos_half_odd_pi l, Real.cos_pi_div_two]
        simp
      simpa using h0.const_mul
        ((2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1) * ε ^ 2 / 2)))
    exact hsum.congr_deriv (by simp)
  · intro ε ω hsin
    unfold igso3Trunc igso3Mode so3Char
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (((0 : ℕ) : ℝ) + 1 / 2) * ω = ω / 2 := by push_cast; ring
    have h1 : (((1 : ℕ) : ℝ) + 1 / 2) * ω = ω + ω / 2 := by push_cast; ring
    have h32 : Real.sin (ω + ω / 2) = Real.sin (ω / 2) * (1 + 2 * Real.cos ω) := by
      rw [Real.sin_add]
      have h2w : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
        have := Real.sin_two_mul (ω / 2)
        have h : 2 * (ω / 2) = ω := by ring
        rw [h] at this
        exact this
      have hc2 : Real.cos ω = 2 * Real.cos (ω / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (ω / 2)
        have h : 2 * (ω / 2) = ω := by ring
        rw [h] at this
        exact this
      rw [h2w]
      linear_combination -Real.sin (ω / 2) * hc2
    rw [h0, h1, h32]
    have hexp0 : -(((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) * ε ^ 2 / 2) = 0 := by norm_num
    have hexp1 : -(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * ε ^ 2 / 2) = -(ε ^ 2) := by
      push_cast; ring
    rw [hexp0, hexp1, Real.exp_zero]
    field_simp [hsin]
    ring
  · intro ε ω hω0 hωpi
    have hsin_pos : 0 < Real.sin (ω / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcont : ContinuousAt (fun x : ℝ => Real.sin (x / 2)) ω :=
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt
    have hev : (igso3Trunc 1 ε) =ᶠ[nhds ω]
        (fun x : ℝ => 1 + 3 * Real.exp (-(ε ^ 2)) * (1 + 2 * Real.cos x)) := by
      refine (hcont.eventually_ne hsin_pos.ne').mono (fun x hx => ?_)
      unfold igso3Trunc igso3Mode so3Char
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : (((0 : ℕ) : ℝ) + 1 / 2) * x = x / 2 := by push_cast; ring
      have h1 : (((1 : ℕ) : ℝ) + 1 / 2) * x = x + x / 2 := by push_cast; ring
      have h32 : Real.sin (x + x / 2) = Real.sin (x / 2) * (1 + 2 * Real.cos x) := by
        rw [Real.sin_add]
        have h2x : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
          have := Real.sin_two_mul (x / 2)
          have h : 2 * (x / 2) = x := by ring
          rw [h] at this
          exact this
        have hc2 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
          have := Real.cos_two_mul (x / 2)
          have h : 2 * (x / 2) = x := by ring
          rw [h] at this
          exact this
        rw [h2x]
        linear_combination -Real.sin (x / 2) * hc2
      rw [h0, h1, h32]
      have hexp0 : -(((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) * ε ^ 2 / 2) = 0 := by norm_num
      have hexp1 : -(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * ε ^ 2 / 2) = -(ε ^ 2) := by
        push_cast; ring
      rw [hexp0, hexp1, Real.exp_zero]
      field_simp [hx]
      ring
    have hd_rhs : HasDerivAt (fun x : ℝ => 1 + 3 * Real.exp (-(ε ^ 2)) * (1 + 2 * Real.cos x))
        (-6 * Real.exp (-(ε ^ 2)) * Real.sin ω) ω := by
      have h1 := ((Real.hasDerivAt_cos ω).const_mul (2 : ℝ)).const_add (1 : ℝ)
      have h2 := (h1.const_mul (3 * Real.exp (-(ε ^ 2)))).const_add (1 : ℝ)
      exact h2.congr_deriv (by ring)
    refine ⟨hd_rhs.congr_of_eventuallyEq hev, ?_⟩
    have hsinw : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hωpi
    have hexp : 0 < Real.exp (-(ε ^ 2)) := Real.exp_pos _
    nlinarith
  · intro u ω hu
    refine ⟨rodrigues_isSO3 hu ω, rodrigues_pi_antipodal u, ?_⟩
    rw [frobNormSq3_hatMat, hu, mul_one]

/-! ### Theorem 3: Hypertorus T^m Wrapped Normal Factorization, Periodicity & Score -/

/-- **Theorem 3 (Hypertorus `T^m` Wrapped Normal Factorization, Periodicity & Score Symmetry)**:
    1. Exact Eq. (9) `m`-torus factorization `wnTruncMulti = ∏_j wnTrunc1D` and additive
       log-density splitting `log wnTruncMulti = ∑_j log wnTrunc1D` (justifying Eq. (10)).
    2. Summability, strict positivity, exact `2π`-periodicity, and evenness of the exact
       infinite wrapped normal kernel `wnInfinite1D` for every `σ > 0`.
    3. Exact log-density score derivative `HasDerivAt (log ∘ wnTrunc1D) (wnScore1D)`, evenness
       of `wnTrunc1D`, oddness of `wnScore1D`, and exact vanishing at origin (`θ = 0`) and
       antipodal cut point (`θ = π` under shifted-symmetric truncation).
    4. Exact cut-point derivative vanishing at `θ = 0, π` and uniform error bound to `1/(2π)`
       for the Jacobi-theta Fourier dual representation. -/
theorem solution_torus_wrapped_normal_factorization_and_score :
    (∀ (m N : ℕ) (σ : ℝ) (χ0 χ : Fin m → ℝ),
      0 < wnTruncMulti N σ χ0 χ ∧
      wnTruncMulti N σ χ0 χ = ∏ j : Fin m, wnTrunc1D N σ (χ0 j - χ j) ∧
      Real.log (wnTruncMulti N σ χ0 χ) = ∑ j : Fin m, Real.log (wnTrunc1D N σ (χ0 j - χ j))) ∧
    (∀ (σ θ : ℝ) (k : ℤ), 0 < σ →
      Summable (wnTerm1D σ θ) ∧
      0 < wnInfinite1D σ θ ∧
      wnInfinite1D σ (θ + 2 * Real.pi * (k : ℝ)) = wnInfinite1D σ θ ∧
      wnInfinite1D σ (-θ) = wnInfinite1D σ θ) ∧
    (∀ (N : ℕ) (σ θ : ℝ), 0 < σ →
      HasDerivAt (fun x => Real.log (wnTrunc1D N σ x)) (wnScore1D N σ θ) θ ∧
      wnTrunc1D N σ (-θ) = wnTrunc1D N σ θ ∧
      wnScore1D N σ (-θ) = -wnScore1D N σ θ ∧
      wnScore1D N σ 0 = 0 ∧
      wnScoreAntipodal N σ Real.pi = 0) ∧
    (∀ (N : ℕ) (σ θ : ℝ),
      HasDerivAt (wnFourierTrunc N σ) 0 0 ∧
      HasDerivAt (wnFourierTrunc N σ) 0 Real.pi ∧
      |wnFourierTrunc N σ θ - 1 / (2 * Real.pi)| ≤
        (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 N, Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m N σ χ0 χ
    have hfact : wnTruncMulti N σ χ0 χ = ∏ j : Fin m, wnTrunc1D N σ (χ0 j - χ j) := by
      unfold wnTruncMulti wnTrunc1D wnTerm1D
      have hterm : ∀ d : Fin m → ℤ,
          Real.exp (-(∑ j : Fin m, (χ0 j - χ j + 2 * Real.pi * (d j : ℝ)) ^ 2) / (2 * σ ^ 2)) =
          ∏ j : Fin m, Real.exp (-((χ0 j - χ j + 2 * Real.pi * (d j : ℝ)) ^ 2) / (2 * σ ^ 2)) := by
        intro d
        rw [← Real.exp_sum]
        congr 1
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      simp_rw [hterm]
      exact (Finset.prod_univ_sum (fun _ : Fin m => Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun j r =>
          Real.exp (-((χ0 j - χ j + 2 * Real.pi * (r : ℝ)) ^ 2) / (2 * σ ^ 2)))).symm
    have hpos_prod : 0 < ∏ j : Fin m, wnTrunc1D N σ (χ0 j - χ j) :=
      Finset.prod_pos (fun j _ => wnTrunc1D_pos N σ (χ0 j - χ j))
    refine ⟨hfact ▸ hpos_prod, hfact, ?_⟩
    rw [hfact, Real.log_prod (fun j _ => (wnTrunc1D_pos N σ (χ0 j - χ j)).ne')]
  · intro σ θ k hσ
    have hsum : Summable (wnTerm1D σ θ) := wnTerm1D_summable hσ θ
    refine ⟨hsum, ?_, ?_, ?_⟩
    · unfold wnInfinite1D
      calc
        0 < wnTerm1D σ θ 0 := wnTerm1D_pos σ θ 0
        _ ≤ ∑' d : ℤ, wnTerm1D σ θ d :=
          hsum.le_tsum (0 : ℤ) (fun d _ => (wnTerm1D_pos σ θ d).le)
    · unfold wnInfinite1D
      have hshift : (fun d : ℤ => wnTerm1D σ (θ + 2 * Real.pi * (k : ℝ)) d) =
          fun d : ℤ => wnTerm1D σ θ (d + k) := by
        funext d
        unfold wnTerm1D
        congr 2
        push_cast
        ring
      rw [hshift]
      exact (Equiv.addRight k).tsum_eq (wnTerm1D σ θ)
    · unfold wnInfinite1D
      have hneg : (fun d : ℤ => wnTerm1D σ (-θ) d) = fun d : ℤ => wnTerm1D σ θ (-d) := by
        funext d
        unfold wnTerm1D
        congr 2
        push_cast
        ring
      rw [hneg]
      exact (Equiv.neg ℤ).tsum_eq (wnTerm1D σ θ)
  · intro N σ θ hσ
    have hderiv_num : HasDerivAt (wnTrunc1D N σ)
        (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-(θ + 2 * Real.pi * (d : ℝ)) / σ ^ 2) * wnTerm1D σ θ d) θ := by
      unfold wnTrunc1D
      apply HasDerivAt.fun_sum
      intro d _
      unfold wnTerm1D
      have hinner : HasDerivAt (fun x : ℝ => -((x + 2 * Real.pi * (d : ℝ)) ^ 2) / (2 * σ ^ 2))
          (-(θ + 2 * Real.pi * (d : ℝ)) / σ ^ 2) θ := by
        have h1 : HasDerivAt (fun x : ℝ => x + 2 * Real.pi * (d : ℝ)) 1 θ :=
          (hasDerivAt_id' θ).add_const (2 * Real.pi * (d : ℝ))
        have h2 := ((h1.pow 2).neg).div_const (2 * σ ^ 2)
        refine h2.congr_deriv ?_
        field_simp [hσ.ne']
        ring
      have hexp := (Real.hasDerivAt_exp (-((θ + 2 * Real.pi * (d : ℝ)) ^ 2) / (2 * σ ^ 2))).comp
        θ hinner
      exact hexp.congr_deriv (by ring)
    have hlog_deriv : HasDerivAt (fun x => Real.log (wnTrunc1D N σ x)) (wnScore1D N σ θ) θ :=
      hderiv_num.log (wnTrunc1D_pos N σ θ).ne'
    have heven : ∀ x : ℝ, wnTrunc1D N σ (-x) = wnTrunc1D N σ x := by
      intro x
      unfold wnTrunc1D
      refine Finset.sum_bij (fun d _ => -d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_Icc] at hd ⊢
        omega
      · intro d1 _ d2 _ h
        exact neg_inj.mp h
      · intro b hb
        refine ⟨-b, ?_, neg_neg b⟩
        simp only [Finset.mem_Icc] at hb ⊢
        omega
      · intro d _
        unfold wnTerm1D
        congr 2
        push_cast
        ring
    have hodd : ∀ x : ℝ, wnScore1D N σ (-x) = -wnScore1D N σ x := by
      intro x
      unfold wnScore1D
      rw [heven x, ← neg_div]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun d _ => -d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_Icc] at hd ⊢
        omega
      · intro d1 _ d2 _ h
        exact neg_inj.mp h
      · intro b hb
        refine ⟨-b, ?_, neg_neg b⟩
        simp only [Finset.mem_Icc] at hb ⊢
        omega
      · intro d _
        have hterm : wnTerm1D σ (-x) d = wnTerm1D σ x (-d) := by
          unfold wnTerm1D
          congr 2
          push_cast
          ring
        rw [hterm]
        push_cast
        ring
    have hzero : wnScore1D N σ 0 = 0 := by
      have h := hodd 0
      rw [neg_zero] at h
      linarith
    have hantipodal : wnScoreAntipodal N σ Real.pi = 0 := by
      unfold wnScoreAntipodal
      have hnum0 : ∑ d ∈ Finset.Icc (-((N : ℤ) + 1)) (N : ℤ),
          (-(Real.pi + 2 * Real.pi * (d : ℝ)) / σ ^ 2) * wnTerm1D σ Real.pi d = 0 := by
        set S := ∑ d ∈ Finset.Icc (-((N : ℤ) + 1)) (N : ℤ),
          (-(Real.pi + 2 * Real.pi * (d : ℝ)) / σ ^ 2) * wnTerm1D σ Real.pi d
        have hnegS : S = -S := by
          dsimp only [S]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun d _ => -1 - d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_Icc] at hd ⊢
            omega
          · intro d1 _ d2 _ h
            omega
          · intro b hb
            refine ⟨-1 - b, ?_, by omega⟩
            simp only [Finset.mem_Icc] at hb ⊢
            omega
          · intro d _
            have hterm : wnTerm1D σ Real.pi d = wnTerm1D σ Real.pi (-1 - d) := by
              unfold wnTerm1D
              congr 2
              push_cast
              ring
            rw [hterm]
            push_cast
            ring
        linarith
      rw [hnum0, zero_div]
    exact ⟨hlog_deriv, heven θ, hodd θ, hzero, hantipodal⟩
  · intro N σ θ
    have hd_gen : ∀ x : ℝ, HasDerivAt (wnFourierTrunc N σ)
        ((1 / Real.pi) * ∑ n ∈ Finset.Icc 1 N,
          Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * (-Real.sin ((n : ℝ) * x) * (n : ℝ))) x := by
      intro x
      unfold wnFourierTrunc
      have hsum : HasDerivAt
          (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N,
            Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * Real.cos ((n : ℝ) * y))
          (∑ n ∈ Finset.Icc 1 N,
            Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * (-Real.sin ((n : ℝ) * x) * (n : ℝ))) x := by
        apply HasDerivAt.fun_sum
        intro n _
        have hlin : HasDerivAt (fun y : ℝ => (n : ℝ) * y) (n : ℝ) x := by
          simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
        have hcos := (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x hlin
        exact hcos.const_mul _
      exact (hsum.const_mul (1 / Real.pi)).const_add (1 / (2 * Real.pi))
    refine ⟨?_, ?_, ?_⟩
    · refine (hd_gen 0).congr_deriv ?_
      simp [Real.sin_zero]
    · refine (hd_gen Real.pi).congr_deriv ?_
      have h0 : ∀ n ∈ Finset.Icc 1 N,
          Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * (-Real.sin ((n : ℝ) * Real.pi) * (n : ℝ)) = 0 := by
        intro n _
        rw [Real.sin_nat_mul_pi]
        ring
      rw [Finset.sum_eq_zero h0, mul_zero]
    · unfold wnFourierTrunc
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr Real.pi_pos.le)
      calc
        |∑ n ∈ Finset.Icc 1 N, Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * Real.cos ((n : ℝ) * θ)|
          ≤ ∑ n ∈ Finset.Icc 1 N,
              |Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * Real.cos ((n : ℝ) * θ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc
              Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * |Real.cos ((n : ℝ) * θ)|
                ≤ Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
              _ = Real.exp (-((n : ℝ) ^ 2 * σ ^ 2 / 2)) := mul_one _

/-! ### Theorem 4: SE(3) vs O(3) Parity, Dihedral Chirality & Eq. (14) Audit -/

/-- **Theorem 4 (SE(3)/O(3) Equivariance, Chiral Dihedral Parity & Eq. (14) Torsion Audit)**:
    1. Under any rigid transformation `(Q, b)` with `Q ∈ O(3)`: pairwise distances are invariant,
       cross products transform as pseudovectors `(Q u) × (Q v) = (det Q) Q (u × v)`, skew-symmetric
       generators and Rodrigues rotations conjugate by `(det Q) Q`, and under spatial inversion
       `-I` (`det = -1`), polar translation vectors (`1o`) flip sign while axial rotation vectors
       (`1e`) remain invariant (justifying Eq. (13)).
    2. For any 4 atoms `(p1, p2, p3, p4)`: `dihedralCosNum` is `O(3) ⋉ R^3`-invariant (`0e`),
       `dihedralSinNum` is `SE(3)`-invariant (`det Q = +1`) and flips sign under every reflection
       (`det Q = -1`, `0o` pseudoscalar), and BOTH are strictly invariant under bond reversal
       `(p1, p2, p3, p4) ↔ (p4, p3, p2, p1)`.
    3. Audits Eq. (14) / line 508: `shL2 (-r) = shL2 r` (even under bond reversal) whereas
       `shL1 (-r) = -shL1 r` (odd, breaking bond reversal if `l = 1` is included); any nonzero
       linear weight `w · v` on an `l = 1` vector breaks `SO(3)` invariance via a `180°` rotation
       (auditing `ψ_{ca} = MLP(μ_{ca}, h_a, h_i + h_j)`); and any even-scalar (`0e`) predictor
       satisfying chiral reflection antisymmetry vanishes identically (auditing line 508). -/
theorem solution_se3_parity_dihedral_and_eq14_audit :
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b u v x y : Fin 3 → ℝ) (ω : ℝ), IsOrthogonal3 Q →
      normSq3 (rigidAct Q b y - rigidAct Q b x) = normSq3 (y - x) ∧
      cross3 (matVec3 Q u) (matVec3 Q v) = Q.det • matVec3 Q (cross3 u v) ∧
      Q * hatMat u * Q.transpose = hatMat (Q.det • matVec3 Q u) ∧
      Q * rodrigues u ω * Q.transpose = rodrigues (Q.det • matVec3 Q u) ω) ∧
    (let P : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ);
      IsImproperO3 P ∧ ∀ u : Fin 3 → ℝ, matVec3 P u = -u ∧ P.det • matVec3 P u = u) ∧
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b p1 p2 p3 p4 : Fin 3 → ℝ), IsOrthogonal3 Q →
      dihedralCosNum (rigidAct Q b p1) (rigidAct Q b p2) (rigidAct Q b p3) (rigidAct Q b p4) =
        dihedralCosNum p1 p2 p3 p4 ∧
      dihedralSinNum (rigidAct Q b p1) (rigidAct Q b p2) (rigidAct Q b p3) (rigidAct Q b p4) =
        Q.det * dihedralSinNum p1 p2 p3 p4) ∧
    (∀ p1 p2 p3 p4 : Fin 3 → ℝ,
      dihedralCosNum p4 p3 p2 p1 = dihedralCosNum p1 p2 p3 p4 ∧
      dihedralSinNum p4 p3 p2 p1 = dihedralSinNum p1 p2 p3 p4) ∧
    (∀ r : Fin 3 → ℝ, shL2 (-r) = shL2 r ∧ shL1 (-r) = -shL1 r) ∧
    (∀ w : Fin 3 → ℝ, 0 < normSq3 w →
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, IsSO3 R ∧
        dot3 w (matVec3 R w) = -normSq3 w ∧
        dot3 w (matVec3 R w) ≠ dot3 w w) ∧
    (∀ F : (Fin 3 → ℝ) → ℝ, (∀ x, F (-x) = F x) → (∀ x, F (-x) = -F x) → ∀ x, F x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q b u v x y ω hQ
    exact ⟨rigidAct_normSq3 hQ b x y, orthogonal3_cross3 hQ u v,
      orthogonal3_conj_hatMat hQ u, orthogonal3_conj_rodrigues hQ u ω⟩
  · dsimp only
    have hP_orth : IsOrthogonal3 (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      unfold IsOrthogonal3
      simp
    have hP_det : (-(1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -1 := by
      rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
      norm_num
    refine ⟨⟨hP_orth, hP_det⟩, ?_⟩
    intro u
    have hPu : matVec3 (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) u = -u := by
      funext i
      fin_cases i <;> simp [matVec3]
    refine ⟨hPu, ?_⟩
    rw [hP_det, hPu]
    funext i
    simp
  · intro Q b p1 p2 p3 p4 hQ
    have hb1 : rigidAct Q b p2 - rigidAct Q b p1 = matVec3 Q (p2 - p1) := rigidAct_sub Q b p1 p2
    have hb2 : rigidAct Q b p3 - rigidAct Q b p2 = matVec3 Q (p3 - p2) := rigidAct_sub Q b p2 p3
    have hb3 : rigidAct Q b p4 - rigidAct Q b p3 = matVec3 Q (p4 - p3) := rigidAct_sub Q b p3 p4
    have hdet2 : Q.det ^ 2 = 1 := orthogonal3_det_sq hQ
    constructor
    · unfold dihedralCosNum
      rw [hb1, hb2, hb3, orthogonal3_cross3 hQ, orthogonal3_cross3 hQ]
      have hsmul : ∀ (c : ℝ) (a b' : Fin 3 → ℝ), dot3 (c • a) (c • b') = c ^ 2 * dot3 a b' := by
        intro c a b'
        unfold dot3
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsmul, hdet2, one_mul, orthogonal3_dot3 hQ]
    · unfold dihedralSinNum
      rw [hb1, hb2, hb3, orthogonal3_normSq3 hQ, orthogonal3_cross3 hQ]
      have hsmul : ∀ (c : ℝ) (a b' : Fin 3 → ℝ), dot3 a (c • b') = c * dot3 a b' := by
        intro c a b'
        unfold dot3
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsmul, orthogonal3_dot3 hQ]
      ring
  · intro p1 p2 p3 p4
    constructor
    · simp [dihedralCosNum, dot3, cross3]
      ring
    · unfold dihedralSinNum
      rw [normSq3_sub_comm p2 p3]
      congr 1
      simp [dot3, cross3]
      ring
  · intro r
    constructor
    · funext i
      fin_cases i <;> simp [shL2, normSq3, dot3]
    · rfl
  · intro w hw
    have hex_u : ∃ u : Fin 3 → ℝ, normSq3 u = 1 ∧ dot3 u w = 0 := by
      by_cases h01 : w 0 ^ 2 + w 1 ^ 2 = 0
      · refine ⟨![1, 0, 0], ?_, ?_⟩
        · simp [normSq3, dot3]
        · unfold dot3
          have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          simp [hw0]
      · have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm h01)
        let s : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
        have hs : 0 < s := Real.sqrt_pos.mpr hpos
        have hs2 : s ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt hpos.le
        refine ⟨![-(w 1) / s, w 0 / s, 0], ?_, ?_⟩
        · simp [normSq3, dot3]
          field_simp [hs.ne']
          nlinarith [hs2]
        · simp [dot3]
          ring
    rcases hex_u with ⟨u, hu, horth⟩
    refine ⟨rodrigues u Real.pi, rodrigues_isSO3 hu Real.pi, ?_, ?_⟩
    · rw [matVec3_rodrigues_pi_orth hu horth]
      unfold normSq3 dot3
      simp only [Pi.neg_apply]
      ring
    · rw [matVec3_rodrigues_pi_orth hu horth]
      have hneg : dot3 w (-w) = -normSq3 w := by
        unfold normSq3 dot3
        simp only [Pi.neg_apply]
        ring
      rw [hneg]
      unfold normSq3 at hw ⊢
      linarith
  · intro F hev hodd x
    have h1 := hev x
    have h2 := hodd x
    linarith

/-! ### Theorem 5: Symmetry-Corrected L-RMSD Quotient Metric & Eq. (11) `argmin` Audit -/

/-- **Theorem 5 (Symmetry-Corrected L-RMSD Quotient Metric & Eq. (11) `argmin` Audit)**:
    1. Replacing Eq. (11)'s type-erroneous `argmin` with `min` (`Finset.inf'`) over any
       molecular graph automorphism group `G : AutoGroup N` (`N > 0`) yields a genuine
       `O(3) ⋉ R^3`-invariant quotient metric: nonnegativity, upper bound by uncorrected RMSD,
       exact orbit-equality zero characterization, symmetry, and triangle inequality.
    2. Concrete `C_2`-symmetric phenyl/carboxylate `180°`-flip witness (`X = [(r,0,0), (-r,0,0)]`,
       `Y = [(-r,0,0), (r,0,0)]`): uncorrected `rmsd = 2r > 0` (`2.4 > 2` Angstrom at `r = 1.2`)
       whereas repaired symmetry-corrected `symRMSD = 0 < 2` Angstrom. -/
theorem solution_sym_lrmsd_quotient_metric_and_eq11_audit :
    (∀ (N : ℕ) (_hN : 0 < N) (G : AutoGroup N) (X Y Z : Fin N → Fin 3 → ℝ),
      0 ≤ symRMSD G X Y ∧
      symRMSD G X Y ≤ rmsd X Y ∧
      (symRMSD G X Y = 0 ↔ ∃ π ∈ G.elems, ∀ i : Fin N, X (π i) = Y i) ∧
      symRMSD G X Y = symRMSD G Y X ∧
      symRMSD G X Z ≤ symRMSD G X Y + symRMSD G Y Z ∧
      (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ), IsOrthogonal3 Q →
        symRMSD G (fun i => rigidAct Q b (X i)) (fun i => rigidAct Q b (Y i)) =
          symRMSD G X Y)) ∧
    (∀ r : ℝ, 0 < r →
      let X : Fin 2 → Fin 3 → ℝ := ![![r, 0, 0], ![-r, 0, 0]]
      let Y : Fin 2 → Fin 3 → ℝ := ![![-r, 0, 0], ![r, 0, 0]]
      rmsd X Y = 2 * r ∧
      symRMSD c2AutoGroup X Y = 0 ∧
      (r = 6 / 5 → 2 < rmsd X Y ∧ symRMSD c2AutoGroup X Y < 2)) := by
  refine ⟨?_, ?_⟩
  · intro N hN G X Y Z
    have hne : G.elems.Nonempty := ⟨1, G.one_mem⟩
    have hnn : 0 ≤ symRMSD G X Y := by
      unfold symRMSD
      exact Finset.le_inf' hne _ (fun π _ => rmsd_nonneg _ _)
    have hle : symRMSD G X Y ≤ rmsd X Y := by
      unfold symRMSD
      have h1 := Finset.inf'_le (f := fun π : Equiv.Perm (Fin N) => rmsd (fun i => X (π i)) Y)
        G.one_mem
      simpa using h1
    have hzero : symRMSD G X Y = 0 ↔ ∃ π ∈ G.elems, ∀ i : Fin N, X (π i) = Y i := by
      constructor
      · intro h
        obtain ⟨π, hπ, hmin⟩ := Finset.exists_mem_eq_inf' hne
          (fun π : Equiv.Perm (Fin N) => rmsd (fun i => X (π i)) Y)
        have hπ0 : rmsd (fun i => X (π i)) Y = 0 := by
          unfold symRMSD at h
          linarith
        have hfun := (rmsd_eq_zero_iff hN (fun i => X (π i)) Y).mp hπ0
        exact ⟨π, hπ, fun i => congrFun hfun i⟩
      · rintro ⟨π, hπ, heq⟩
        have hπ0 : rmsd (fun i => X (π i)) Y = 0 :=
          (rmsd_eq_zero_iff hN _ _).mpr (funext heq)
        have hle0 : symRMSD G X Y ≤ 0 := by
          unfold symRMSD
          calc
            G.elems.inf' hne (fun σ => rmsd (fun i => X (σ i)) Y)
              ≤ rmsd (fun i => X (π i)) Y := Finset.inf'_le _ hπ
            _ = 0 := hπ0
        linarith
    have hsymm_le : ∀ (A B : Fin N → Fin 3 → ℝ), symRMSD G A B ≤ symRMSD G B A := by
      intro A B
      unfold symRMSD
      apply Finset.le_inf' hne
      intro π hπ
      have hinv : π⁻¹ ∈ G.elems := G.inv_mem π hπ
      calc
        G.elems.inf' hne (fun σ => rmsd (fun i => A (σ i)) B)
          ≤ rmsd (fun i => A (π⁻¹ i)) B := Finset.inf'_le _ hinv
        _ = rmsd (fun i => A (π⁻¹ (π i))) (fun i => B (π i)) := (rmsd_perm_both π _ _).symm
        _ = rmsd A (fun i => B (π i)) := by simp
        _ = rmsd (fun i => B (π i)) A := rmsd_symm _ _
    have hsymm : symRMSD G X Y = symRMSD G Y X :=
      le_antisymm (hsymm_le X Y) (hsymm_le Y X)
    have htri : symRMSD G X Z ≤ symRMSD G X Y + symRMSD G Y Z := by
      obtain ⟨π1, hπ1, hmin1⟩ := Finset.exists_mem_eq_inf' hne
        (fun π : Equiv.Perm (Fin N) => rmsd (fun i => X (π i)) Y)
      obtain ⟨π2, hπ2, hmin2⟩ := Finset.exists_mem_eq_inf' hne
        (fun π : Equiv.Perm (Fin N) => rmsd (fun i => Y (π i)) Z)
      have hmul : π1 * π2 ∈ G.elems := G.mul_mem π1 hπ1 π2 hπ2
      have h12 : rmsd (fun i => X ((π1 * π2) i)) Z ≤
          rmsd (fun i => X ((π1 * π2) i)) (fun i => Y (π2 i)) + rmsd (fun i => Y (π2 i)) Z :=
        rmsd_triangle hN _ _ _
      have hperm1 : rmsd (fun i => X ((π1 * π2) i)) (fun i => Y (π2 i)) =
          rmsd (fun i => X (π1 i)) Y := by
        have hcomp : (fun i => X ((π1 * π2) i)) = (fun i => (fun j => X (π1 j)) (π2 i)) := by
          funext i
          simp [Equiv.Perm.mul_apply]
        rw [hcomp]
        exact rmsd_perm_both π2 (fun j => X (π1 j)) Y
      have hle_mul : symRMSD G X Z ≤ rmsd (fun i => X ((π1 * π2) i)) Z :=
        Finset.inf'_le _ hmul
      unfold symRMSD at hle_mul ⊢
      linarith
    have hrig : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ), IsOrthogonal3 Q →
        symRMSD G (fun i => rigidAct Q b (X i)) (fun i => rigidAct Q b (Y i)) =
          symRMSD G X Y := by
      intro Q b hQ
      unfold symRMSD
      have hcongr : (fun π : Equiv.Perm (Fin N) =>
          rmsd (fun i => rigidAct Q b (X (π i))) (fun i => rigidAct Q b (Y i))) =
          (fun π : Equiv.Perm (Fin N) => rmsd (fun i => X (π i)) Y) := by
        funext π
        exact rmsd_rigidAct hQ b (fun i => X (π i)) Y
      rw [hcongr]
    exact ⟨hnn, hle, hzero, hsymm, htri, hrig⟩
  · intro r hr
    dsimp only
    let X : Fin 2 → Fin 3 → ℝ := ![![r, 0, 0], ![-r, 0, 0]]
    let Y : Fin 2 → Fin 3 → ℝ := ![![-r, 0, 0], ![r, 0, 0]]
    have hrmsd : rmsd X Y = 2 * r := by
      unfold rmsd
      have hsq : rmsdSq X Y = (2 * r) ^ 2 := by
        unfold rmsdSq normSq3 dot3 X Y
        simp [Fin.sum_univ_two]
        ring
      rw [hsq, Real.sqrt_sq (by linarith)]
    have hsym0 : symRMSD c2AutoGroup X Y = 0 := by
      have hswap_mem : Equiv.swap (0 : Fin 2) 1 ∈ c2AutoGroup.elems := by
        unfold c2AutoGroup
        simp
      have hswap_eq : ∀ i : Fin 2, X (Equiv.swap (0 : Fin 2) 1 i) = Y i := by
        intro i
        fin_cases i <;> rfl
      have hle0 : symRMSD c2AutoGroup X Y ≤ 0 := by
        unfold symRMSD
        calc
          c2AutoGroup.elems.inf' ⟨1, c2AutoGroup.one_mem⟩
              (fun σ => rmsd (fun i => X (σ i)) Y)
            ≤ rmsd (fun i => X (Equiv.swap (0 : Fin 2) 1 i)) Y :=
              Finset.inf'_le _ hswap_mem
          _ = 0 := (rmsd_eq_zero_iff (by norm_num : 0 < 2) _ _).mpr (funext hswap_eq)
      have hge0 : 0 ≤ symRMSD c2AutoGroup X Y := by
        unfold symRMSD
        exact Finset.le_inf' ⟨1, c2AutoGroup.one_mem⟩ _ (fun σ _ => rmsd_nonneg _ _)
      linarith
    refine ⟨hrmsd, hsym0, ?_⟩
    intro hr65
    rw [hrmsd, hsym0, hr65]
    constructor <;> norm_num

/-! ### Theorem 6: Torsion-Translation Entanglement & Exact Kabsch Centroid Decomposition -/

/-- **Theorem 6 (Pythagorean Centroid Decomposition & Rotatable-Bond Torsion Entanglement)**:
    1. Exact orthogonal RMSD decomposition for any `N > 0`, conformations `X, Y`, and shift `t`:
       `rmsdSq (X + t) Y = ‖t - (Ȳ - X̄)‖^2 + rmsdSq (X - X̄) (Y - Ȳ)`, proving `t* = Ȳ - X̄`
       is the unique global minimizer of translational RMSD (Kabsch translation optimality).
    2. Rotatable-bond torsion updates preserve all intra-fragment pairwise distances and all
       distances to points on the rotatable bond axis (preserving covalent bond lengths).
    3. Concrete 4-atom cis-to-trans flexible ligand witness (`witnessChain4`, Sec. 2.2 L257):
       rotating terminal atom `p_3` by `π` preserves all covalent bond lengths and bond angles
       while inducing a strict centroid shift `ΔX̄ = (0, -1/2, 0)` with `‖ΔX̄‖^2 = 1/4 > 0`. -/
theorem solution_torsion_entanglement_and_kabsch_centroid :
    (∀ (N : ℕ) (_hN : 0 < N) (X Y : Fin N → Fin 3 → ℝ) (t : Fin 3 → ℝ),
      rmsdSq (translateCloud X t) Y =
        normSq3 (t - (centroid Y - centroid X)) + rmsdSq (centerCloud X) (centerCloud Y) ∧
      rmsdSq (centerCloud X) (centerCloud Y) ≤ rmsdSq (translateCloud X t) Y ∧
      (rmsdSq (translateCloud X t) Y = rmsdSq (centerCloud X) (centerCloud Y) ↔
        t = centroid Y - centroid X)) ∧
    (∀ (N : ℕ) (mask : Fin N → Bool) (origin axis : Fin 3 → ℝ) (δτ : ℝ)
        (X : Fin N → Fin 3 → ℝ), normSq3 axis = 1 →
      (∀ i j : Fin N, mask i = mask j →
        normSq3 (torsionUpdate mask origin axis δτ X i - torsionUpdate mask origin axis δτ X j) =
          normSq3 (X i - X j)) ∧
      (∀ (i : Fin N) (s : ℝ),
        let p : Fin 3 → ℝ := fun k => origin k + s * axis k
        normSq3 (torsionUpdate mask origin axis δτ X i - p) = normSq3 (X i - p))) ∧
    (let X' := torsionUpdate witnessMask4 (witnessChain4 1) witnessAxisX Real.pi witnessChain4;
      normSq3 (X' 1 - X' 0) = 1 ∧
      normSq3 (X' 2 - X' 1) = 1 ∧
      normSq3 (X' 3 - X' 2) = 1 ∧
      normSq3 (X' 3 - X' 1) = 2 ∧
      centroid X' - centroid witnessChain4 = ![0, -(1 / 2 : ℝ), 0] ∧
      normSq3 (centroid X' - centroid witnessChain4) = 1 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN X Y t
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set δ : Fin 3 → ℝ := t - (centroid Y - centroid X)
    have hsum_center : ∀ k : Fin 3,
        ∑ i : Fin N, (centerCloud X i k - centerCloud Y i k) = 0 := by
      intro k
      unfold centerCloud centroid
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      field_simp [hNpos.ne']
      ring
    have hdecomp : rmsdSq (translateCloud X t) Y =
        normSq3 δ + rmsdSq (centerCloud X) (centerCloud Y) := by
      unfold rmsdSq
      have hpt : ∀ i : Fin N, normSq3 (translateCloud X t i - Y i) =
          normSq3 δ +
          2 * dot3 δ (centerCloud X i - centerCloud Y i) +
          normSq3 (centerCloud X i - centerCloud Y i) := by
        intro i
        unfold normSq3 dot3 translateCloud centerCloud δ
        simp only [Pi.sub_apply]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcross : ∑ i : Fin N, 2 * dot3 δ (centerCloud X i - centerCloud Y i) = 0 := by
        have h1 : ∀ i : Fin N, 2 * dot3 δ (centerCloud X i - centerCloud Y i) =
            2 * δ 0 * (centerCloud X i 0 - centerCloud Y i 0) +
            2 * δ 1 * (centerCloud X i 1 - centerCloud Y i 1) +
            2 * δ 2 * (centerCloud X i 2 - centerCloud Y i 2) := by
          intro i
          unfold dot3
          simp only [Pi.sub_apply]
          ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_center 0, hsum_center 1, hsum_center 2]
        ring
      rw [hcross, add_zero]
      field_simp [hNpos.ne']
    refine ⟨hdecomp, ?_, ?_⟩
    · linarith [normSq3_nonneg δ]
    · rw [hdecomp]
      constructor
      · intro heq
        have h0 : normSq3 δ = 0 := by linarith
        have hδ0 : δ = 0 := (normSq3_eq_zero_iff δ).mp h0
        exact sub_eq_zero.mp hδ0
      · intro ht
        have hδ0 : δ = 0 := sub_eq_zero.mpr ht
        rw [hδ0, (normSq3_eq_zero_iff 0).mpr rfl, zero_add]
  · intro N mask origin axis δτ X haxis
    have hR : IsOrthogonal3 (rodrigues axis δτ) := (rodrigues_isSO3 haxis δτ).1
    constructor
    · intro i j hij
      unfold torsionUpdate
      rw [hij]
      cases mask j
      · rfl
      · simp only [ite_true]
        have hsub : (fun k => origin k + matVec3 (rodrigues axis δτ) (fun m => X i m - origin m) k) -
            (fun k => origin k + matVec3 (rodrigues axis δτ) (fun m => X j m - origin m) k) =
            matVec3 (rodrigues axis δτ) (X i - X j) := by
          funext k
          simp only [Pi.sub_apply]
          have hlin := congrFun (matVec3_sub (rodrigues axis δτ)
            (fun m => X i m - origin m) (fun m => X j m - origin m)) k
          have heq : (fun m => X i m - origin m) - (fun m => X j m - origin m) = X i - X j := by
            funext m; simp only [Pi.sub_apply]; ring
          rw [heq] at hlin
          simp only [Pi.sub_apply] at hlin
          linarith
        rw [hsub, orthogonal3_normSq3 hR]
    · intro i s
      dsimp only
      unfold torsionUpdate
      cases mask i
      · rfl
      · simp only [ite_true]
        have hfix : matVec3 (rodrigues axis δτ) (s • axis) = s • axis := by
          rw [matVec3_smul, matVec3_rodrigues_axis]
        have hsub : (fun k => origin k + matVec3 (rodrigues axis δτ) (fun m => X i m - origin m) k) -
            (fun k => origin k + s * axis k) =
            matVec3 (rodrigues axis δτ) (X i - fun k => origin k + s * axis k) := by
          funext k
          simp only [Pi.sub_apply]
          have h1 := congrFun (matVec3_sub (rodrigues axis δτ)
            (fun m => X i m - origin m) (s • axis)) k
          have heq : (fun m => X i m - origin m) - s • axis =
              X i - fun m => origin m + s * axis m := by
            funext m; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq, hfix] at h1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
          linarith
        rw [hsub, orthogonal3_normSq3 hR]
  · dsimp only
    set X' := torsionUpdate witnessMask4 (witnessChain4 1) witnessAxisX Real.pi witnessChain4
    have hX0 : X' 0 = ![0, 1, 0] := rfl
    have hX1 : X' 1 = ![0, 0, 0] := rfl
    have hX2 : X' 2 = ![1, 0, 0] := rfl
    have hX3 : X' 3 = ![1, -1, 0] := by
      funext k
      fin_cases k <;>
        simp [X', torsionUpdate, witnessMask4, witnessChain4, witnessAxisX,
          rodrigues, hatMat, matVec3, Real.sin_pi, Real.cos_pi]
    have hc : centroid X' - centroid witnessChain4 = ![0, -(1 / 2 : ℝ), 0] := by
      funext k
      fin_cases k <;> simp [centroid, Fin.sum_univ_four, hX0, hX1, hX2, hX3, witnessChain4]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, hc, ?_⟩
    · rw [hX1, hX0]; simp [normSq3, dot3]
    · rw [hX2, hX1]; simp [normSq3, dot3]
    · rw [hX3, hX2]; simp [normSq3, dot3]
    · rw [hX3, hX1]; simp [normSq3, dot3]; norm_num
    · rw [hc]
      simp [normSq3, dot3]
      norm_num

/-! ### Theorem 7: MDN Confidence Model Bounds, Invariance & Continuous NLL Singularity -/

/-- **Theorem 7 (MDN Confidence Model: Simplex, Log-Sum-Exp, Invariance & NLL Singularity)**:
    1. Softmax mixture weights lie strictly in `(0, 1]`, sum to `1`, and are shift-invariant.
    2. Log-sum-exp satisfies the exact sandwich `z_c ≤ logSumExp z ≤ max_j z_j + log K`.
    3. Nearest-atom pocket-residue squared distances (Sec. 2.3 L260) are strictly `O(3) ⋉ R^3`
       invariant.
    4. Continuous Gaussian MDN NLL is unbounded below (`→ -∞` at `d = μ_{c0}` as `σ_{c0} → 0+`),
       while variance-floor clamping `σ_c ≥ σ_min > 0` restores the universal lower bound
       `log(√(2π) σ_min) ≤ mdnNLL π μ σ d` for all `d, μ_c ∈ ℝ`. -/
theorem solution_mdn_confidence_bounds_invariance_and_singularity :
    (∀ (K : ℕ) (_hK : 0 < K) (logits : Fin K → ℝ) (a : ℝ),
      (∀ c : Fin K, 0 < softmaxWeight logits c ∧ softmaxWeight logits c ≤ 1) ∧
      (∑ c : Fin K, softmaxWeight logits c) = 1 ∧
      (∀ c : Fin K, softmaxWeight (fun j => logits j + a) c = softmaxWeight logits c)) ∧
    (∀ (K : ℕ) (hK : 0 < K) (z : Fin K → ℝ),
      (∀ c : Fin K, z c ≤ logSumExp z) ∧
      logSumExp z ≤
        Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ z + Real.log (K : ℝ)) ∧
    (∀ (M : ℕ) (hM : 0 < M) (Q : Matrix (Fin 3) (Fin 3) ℝ) (b x : Fin 3 → ℝ)
        (R_atoms : Fin M → Fin 3 → ℝ), IsOrthogonal3 Q →
      nearestAtomDistSq hM (rigidAct Q b x) (fun j => rigidAct Q b (R_atoms j)) =
        nearestAtomDistSq hM x R_atoms) ∧
    (∀ (K : ℕ) (π μ σbase : Fin K → ℝ) (c0 : Fin K) (B : ℝ),
      0 < π c0 → (∀ c, 0 ≤ π c) → (∀ c, 0 < σbase c) →
      ∃ s : ℝ, 0 < s ∧ mdnNLL π μ (Function.update σbase c0 s) (μ c0) < B) ∧
    (∀ (K : ℕ) (π μ σ : Fin K → ℝ) (σmin d : ℝ),
      0 < σmin → (∀ c, σmin ≤ σ c) → (∀ c, 0 ≤ π c) → (∑ c : Fin K, π c) = 1 →
      0 < mdnDensity π μ σ d ∧
      mdnDensity π μ σ d ≤ (Real.sqrt (2 * Real.pi) * σmin)⁻¹ ∧
      Real.log (Real.sqrt (2 * Real.pi) * σmin) ≤ mdnNLL π μ σ d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K hK logits a
    have hsum_pos : 0 < ∑ j : Fin K, Real.exp (logits j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c
      unfold softmaxWeight
      refine ⟨div_pos (Real.exp_pos _) hsum_pos, ?_⟩
      rw [div_le_one hsum_pos]
      exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ c)
    · unfold softmaxWeight
      rw [← Finset.sum_div, div_self hsum_pos.ne']
    · intro c
      unfold softmaxWeight
      have hexp : ∀ j : Fin K, Real.exp (logits j + a) = Real.exp (logits j) * Real.exp a :=
        fun j => Real.exp_add _ _
      simp_rw [hexp, ← Finset.sum_mul]
      exact mul_div_mul_right _ _ (Real.exp_pos a).ne'
  · intro K hK z
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hsum_pos : 0 < ∑ j : Fin K, Real.exp (z j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) hne
    constructor
    · intro c
      unfold logSumExp
      rw [← Real.log_exp (z c)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ c))
    · unfold logSumExp
      set m := Finset.univ.sup' hne z
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hle_sum : ∑ c : Fin K, Real.exp (z c) ≤ (K : ℝ) * Real.exp m := by
        calc
          ∑ c : Fin K, Real.exp (z c)
            ≤ ∑ _c : Fin K, Real.exp m :=
              Finset.sum_le_sum (fun c _ => Real.exp_le_exp.mpr
                (Finset.le_sup' z (Finset.mem_univ c)))
          _ = (K : ℝ) * Real.exp m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        Real.log (∑ c : Fin K, Real.exp (z c))
          ≤ Real.log ((K : ℝ) * Real.exp m) := Real.log_le_log hsum_pos hle_sum
        _ = Real.log (K : ℝ) + Real.log (Real.exp m) :=
            Real.log_mul hKpos.ne' (Real.exp_pos m).ne'
        _ = m + Real.log (K : ℝ) := by rw [Real.log_exp]; ring
  · intro M hM Q b x R_atoms hQ
    unfold nearestAtomDistSq
    have hfn : (fun j : Fin M => normSq3 (rigidAct Q b x - rigidAct Q b (R_atoms j))) =
        (fun j : Fin M => normSq3 (x - R_atoms j)) := by
      funext j
      exact rigidAct_normSq3 hQ b (R_atoms j) x
    rw [hfn]
  · intro K π μ σbase c0 B hπ0 hπnn hσbase
    let s : ℝ := π c0 / (Real.sqrt (2 * Real.pi) * Real.exp (max (-B + 1) 1))
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hs_pos : 0 < s := by
      dsimp only [s]
      positivity
    refine ⟨s, hs_pos, ?_⟩
    set σ := Function.update σbase c0 s
    have hσ_pos : ∀ c : Fin K, 0 < σ c := by
      intro c
      by_cases hc : c = c0
      · subst hc; simp [σ, hs_pos]
      · simp [σ, hc, hσbase c]
    have hterm_nn : ∀ c : Fin K, 0 ≤ π c * gaussDensity1D (σ c) (μ c0) (μ c) := by
      intro c
      apply mul_nonneg (hπnn c)
      unfold gaussDensity1D
      have hsc := hσ_pos c
      positivity
    have hsingle : π c0 * gaussDensity1D (σ c0) (μ c0) (μ c0) ≤ mdnDensity π μ σ (μ c0) := by
      unfold mdnDensity
      exact Finset.single_le_sum (fun c _ => hterm_nn c) (Finset.mem_univ c0)
    have hc0_val : π c0 * gaussDensity1D (σ c0) (μ c0) (μ c0) =
        Real.exp (max (-B + 1) 1) := by
      have hupd : σ c0 = s := Function.update_self c0 s σbase
      rw [hupd]
      unfold gaussDensity1D
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one]
      dsimp only [s]
      field_simp [hsqrt_pos.ne', hπ0.ne', (Real.exp_pos _).ne']
    have hdens_ge : Real.exp (max (-B + 1) 1) ≤ mdnDensity π μ σ (μ c0) := by
      linarith [hsingle, hc0_val]
    have hlog_ge : max (-B + 1) 1 ≤ Real.log (mdnDensity π μ σ (μ c0)) := by
      rw [← Real.log_exp (max (-B + 1) 1)]
      exact Real.log_le_log (Real.exp_pos _) hdens_ge
    unfold mdnNLL
    have hmax_ge : -B + 1 ≤ max (-B + 1) 1 := le_max_left _ _
    linarith
  · intro K π μ σ σmin d hσmin hσ hπnn hπsum
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hpos_term : ∀ c : Fin K, 0 < gaussDensity1D (σ c) d (μ c) := by
      intro c
      unfold gaussDensity1D
      have hsc : 0 < σ c := lt_of_lt_of_le hσmin (hσ c)
      positivity
    have hle_term : ∀ c : Fin K,
        gaussDensity1D (σ c) d (μ c) ≤ (Real.sqrt (2 * Real.pi) * σmin)⁻¹ := by
      intro c
      unfold gaussDensity1D
      have hsc : 0 < σ c := lt_of_lt_of_le hσmin (hσ c)
      have hexp : Real.exp (-((d - μ c) ^ 2) / (2 * (σ c) ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have hinv : (Real.sqrt (2 * Real.pi) * σ c)⁻¹ ≤ (Real.sqrt (2 * Real.pi) * σmin)⁻¹ := by
        rw [inv_le_inv₀ (mul_pos hsqrt_pos hsc) (mul_pos hsqrt_pos hσmin)]
        exact mul_le_mul_of_nonneg_left (hσ c) hsqrt_pos.le
      calc
        (Real.sqrt (2 * Real.pi) * σ c)⁻¹ * Real.exp (-((d - μ c) ^ 2) / (2 * (σ c) ^ 2))
          ≤ (Real.sqrt (2 * Real.pi) * σ c)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (mul_pos hsqrt_pos hsc).le)
        _ = (Real.sqrt (2 * Real.pi) * σ c)⁻¹ := mul_one _
        _ ≤ (Real.sqrt (2 * Real.pi) * σmin)⁻¹ := hinv
    have hdens_pos : 0 < mdnDensity π μ σ d := by
      unfold mdnDensity
      have hex : ∃ c : Fin K, 0 < π c := by
        by_contra hall
        push Not at hall
        have hzero : ∀ c : Fin K, π c = 0 := fun c => le_antisymm (hall c) (hπnn c)
        have hsum0 : ∑ c : Fin K, π c = 0 := Finset.sum_eq_zero (fun c _ => hzero c)
        linarith
      rcases hex with ⟨c1, hc1⟩
      calc
        0 < π c1 * gaussDensity1D (σ c1) d (μ c1) := mul_pos hc1 (hpos_term c1)
        _ ≤ ∑ c : Fin K, π c * gaussDensity1D (σ c) d (μ c) :=
          Finset.single_le_sum (fun c _ => mul_nonneg (hπnn c) (hpos_term c).le)
            (Finset.mem_univ c1)
    have hdens_le : mdnDensity π μ σ d ≤ (Real.sqrt (2 * Real.pi) * σmin)⁻¹ := by
      unfold mdnDensity
      calc
        ∑ c : Fin K, π c * gaussDensity1D (σ c) d (μ c)
          ≤ ∑ c : Fin K, π c * (Real.sqrt (2 * Real.pi) * σmin)⁻¹ :=
            Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hle_term c) (hπnn c))
        _ = (∑ c : Fin K, π c) * (Real.sqrt (2 * Real.pi) * σmin)⁻¹ :=
            (Finset.sum_mul _ _ _).symm
        _ = (Real.sqrt (2 * Real.pi) * σmin)⁻¹ := by rw [hπsum, one_mul]
    refine ⟨hdens_pos, hdens_le, ?_⟩
    unfold mdnNLL
    have hlog := Real.log_le_log hdens_pos hdens_le
    rw [Real.log_inv] at hlog
    linarith

end

end BioProblems.DiffBindFRFlexibleDocking
