import BioProblems.Statements.PocketSurfaceDDGBinding
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formal Proofs for Pocket-Surface Discrete Differential Geometry (Balcı et al., 2026)

Machine-verified Lean 4.33.1 + Mathlib proofs of the discrete differential geometry foundations,
spectral heat-kernel identities, attention/edge-metric bounds, OLS surface-area residualisation,
Taubin passband filter stability, and published-formula analytical audits for
Balcı et al. (2026), *Molecules* 31(11), 1899 (`doi:10.3390/molecules31111899`, `PMC13258241`).
-/

namespace BioProblems.PocketSurfaceDDGBinding

/-! ### Private Algebraic Helpers -/

private lemma vecNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecNorm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

private lemma vecNorm_pos {d : ℕ} {u : Fin d → ℝ} (hu : 0 < vecNormSq u) : 0 < vecNorm u :=
  Real.sqrt_pos.mpr hu

private lemma vecNorm_sq {d : ℕ} (u : Fin d → ℝ) : (vecNorm u) ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

private lemma cauchy_schwarz_sq {d : ℕ} (u v : Fin d → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  simpa only [vecDot, vecNormSq] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v)

private lemma vecNorm_triangle {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (fun k => x k + y k) ≤ vecNorm x + vecNorm y := by
  have hsq : vecNormSq (fun k => x k + y k) ≤ (vecNorm x + vecNorm y) ^ 2 := by
    have hexp : vecNormSq (fun k => x k + y k) =
        vecNormSq x + 2 * vecDot x y + vecNormSq y := by
      simp only [vecNormSq, vecDot]
      calc ∑ k : Fin d, (x k + y k) ^ 2
          = ∑ k : Fin d, ((x k) ^ 2 + (2 * (x k * y k) + (y k) ^ 2)) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin d, (x k) ^ 2) + ∑ k : Fin d, (2 * (x k * y k) + (y k) ^ 2) :=
            Finset.sum_add_distrib
        _ = (∑ k : Fin d, (x k) ^ 2) +
            ((∑ k : Fin d, 2 * (x k * y k)) + ∑ k : Fin d, (y k) ^ 2) := by
            rw [Finset.sum_add_distrib]
        _ = (∑ k : Fin d, (x k) ^ 2) + 2 * (∑ k : Fin d, x k * y k) + ∑ k : Fin d, (y k) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    have hcs : vecDot x y ≤ vecNorm x * vecNorm y := by
      have h1 : (vecDot x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
        rw [mul_pow, vecNorm_sq, vecNorm_sq]
        exact cauchy_schwarz_sq x y
      have h2 : 0 ≤ vecNorm x * vecNorm y := mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)
      nlinarith [sq_abs (vecDot x y), le_abs_self (vecDot x y)]
    have hnormx : (vecNorm x) ^ 2 = vecNormSq x := vecNorm_sq x
    have hnormy : (vecNorm y) ^ 2 = vecNormSq y := vecNorm_sq y
    nlinarith
  have hrhs : 0 ≤ vecNorm x + vecNorm y := add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)
  simpa only [vecNorm] using (Real.sqrt_le_iff.mpr ⟨hrhs, hsq⟩)

private lemma orthogonal_preserves_normSq {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.transpose * Q = 1) (u : Fin d → ℝ) :
    vecNormSq (Q.mulVec u) = vecNormSq u := by
  have h1 : vecNormSq (Q.mulVec u) = dotProduct (Q.mulVec u) (Q.mulVec u) := by
    simp only [vecNormSq, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : vecNormSq u = dotProduct u u := by
    simp only [vecNormSq, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-! ### Solution 1a: Unconditional Per-Triangle Cotangent FEM Energy PSD (Even for Obtuse Triangles) -/

private lemma cotangentTriangleEnergy_core
    (α β γ : ℝ) (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hsum : α + β + γ = Real.pi) :
    (Real.cot α * Real.cot β + Real.cot β * Real.cot γ + Real.cot γ * Real.cot α = 1) ∧
    (0 < Real.cot β + Real.cot γ) ∧
    (∀ u1 u2 u3 : ℝ, 0 ≤ cotangentTriangleEnergy α β γ u1 u2 u3) ∧
    (∀ u1 u2 u3 : ℝ, cotangentTriangleEnergy α β γ u1 u2 u3 = 0 ↔ u1 = u2 ∧ u2 = u3) := by
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hγeq : γ = Real.pi - (α + β) := by linarith
  have hsinγ : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [hγeq, Real.sin_pi_sub, Real.sin_add]
  have hcosγ : Real.cos γ = Real.sin α * Real.sin β - Real.cos α * Real.cos β := by
    rw [hγeq, Real.cos_pi_sub, Real.cos_add]; ring
  have hcot_id : Real.cot α * Real.cot β + Real.cot β * Real.cot γ + Real.cot γ * Real.cot α = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
    field_simp [ne_of_gt hsα, ne_of_gt hsβ, ne_of_gt hsγ]
    rw [hsinγ, hcosγ]
    ring
  have hP_eq : Real.cot β + Real.cot γ = Real.sin α / (Real.sin β * Real.sin γ) := by
    have hαeq : α = Real.pi - (β + γ) := by linarith
    have hsinα : Real.sin α = Real.sin β * Real.cos γ + Real.cos β * Real.sin γ := by
      rw [hαeq, Real.sin_pi_sub, Real.sin_add]
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, hsinα]
    field_simp [ne_of_gt hsβ, ne_of_gt hsγ]
    ring
  have hP_pos : 0 < Real.cot β + Real.cot γ := by
    rw [hP_eq]
    exact div_pos hsα (mul_pos hsβ hsγ)
  have hquad : ∀ u1 u2 u3 : ℝ,
      2 * (Real.cot β + Real.cot γ) * cotangentTriangleEnergy α β γ u1 u2 u3 =
        ((Real.cot β + Real.cot γ) * (u1 - u3) - Real.cot γ * (u2 - u3)) ^ 2 + (u2 - u3) ^ 2 := by
    intro u1 u2 u3
    simp only [cotangentTriangleEnergy]
    have h1 : (Real.cot β + Real.cot γ) * (Real.cot α + Real.cot γ) = 1 + (Real.cot γ) ^ 2 := by
      linarith [hcot_id]
    calc 2 * (Real.cot β + Real.cot γ) *
          ((1 / 2 : ℝ) * (Real.cot γ * (u1 - u2) ^ 2 + Real.cot α * (u2 - u3) ^ 2 +
            Real.cot β * (u3 - u1) ^ 2))
        = (Real.cot β + Real.cot γ) *
            ((Real.cot β + Real.cot γ) * (u1 - u3) ^ 2 -
              2 * Real.cot γ * (u1 - u3) * (u2 - u3) +
              (Real.cot α + Real.cot γ) * (u2 - u3) ^ 2) := by ring
      _ = (Real.cot β + Real.cot γ) ^ 2 * (u1 - u3) ^ 2 -
            2 * (Real.cot β + Real.cot γ) * Real.cot γ * (u1 - u3) * (u2 - u3) +
            ((Real.cot β + Real.cot γ) * (Real.cot α + Real.cot γ)) * (u2 - u3) ^ 2 := by ring
      _ = (Real.cot β + Real.cot γ) ^ 2 * (u1 - u3) ^ 2 -
            2 * (Real.cot β + Real.cot γ) * Real.cot γ * (u1 - u3) * (u2 - u3) +
            (1 + (Real.cot γ) ^ 2) * (u2 - u3) ^ 2 := by rw [h1]
      _ = ((Real.cot β + Real.cot γ) * (u1 - u3) - Real.cot γ * (u2 - u3)) ^ 2 + (u2 - u3) ^ 2 := by
            ring
  have hnonneg : ∀ u1 u2 u3 : ℝ, 0 ≤ cotangentTriangleEnergy α β γ u1 u2 u3 := by
    intro u1 u2 u3
    have hpos : 0 ≤ 2 * (Real.cot β + Real.cot γ) * cotangentTriangleEnergy α β γ u1 u2 u3 := by
      rw [hquad u1 u2 u3]
      positivity
    nlinarith
  have hzero : ∀ u1 u2 u3 : ℝ, cotangentTriangleEnergy α β γ u1 u2 u3 = 0 ↔ u1 = u2 ∧ u2 = u3 := by
    intro u1 u2 u3
    constructor
    · intro hE
      have hq := hquad u1 u2 u3
      rw [hE, mul_zero] at hq
      have hy : u2 - u3 = 0 := by nlinarith [sq_nonneg ((Real.cot β + Real.cot γ) * (u1 - u3) - Real.cot γ * (u2 - u3))]
      have hx_term : (Real.cot β + Real.cot γ) * (u1 - u3) - Real.cot γ * (u2 - u3) = 0 := by
        nlinarith [sq_nonneg (u2 - u3)]
      rw [hy, mul_zero, sub_zero] at hx_term
      have hx : u1 - u3 = 0 := by
        rcases mul_eq_zero.mp hx_term with h0 | h0
        · linarith
        · exact h0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h12, h23⟩
      simp only [cotangentTriangleEnergy, h12, h23, sub_self, sq, mul_zero, add_zero]
  exact ⟨hcot_id, hP_pos, hnonneg, hzero⟩

/-- Solution 1a (Equation (1) & Section 4.3 — Unconditional Cotangent FEM PSD):
    For any non-degenerate triangle with interior angles `α, β, γ ∈ (0, π)` summing to `π`:
    (1) exact cotangent identity `cot α cot β + cot β cot γ + cot γ cot α = 1`,
    (2) strict positivity `cot β + cot γ > 0`,
    (3) unconditional non-negativity `cotangentTriangleEnergy α β γ u1 u2 u3 ≥ 0` even when one
        angle is obtuse (yielding a negative cotangent edge weight),
    (4) zero-energy characterization `cotangentTriangleEnergy = 0 ↔ u1 = u2 ∧ u2 = u3`, and
    (5) concrete obtuse-triangle witness `(π/6, π/6, 2π/3)` with `cot(2π/3) < 0` yet energy `≥ 0`. -/
theorem solution_cotangent_triangle_energy_psd
    (α β γ : ℝ) (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hsum : α + β + γ = Real.pi) :
    (Real.cot α * Real.cot β + Real.cot β * Real.cot γ + Real.cot γ * Real.cot α = 1) ∧
    (0 < Real.cot β + Real.cot γ) ∧
    (∀ u1 u2 u3 : ℝ, 0 ≤ cotangentTriangleEnergy α β γ u1 u2 u3) ∧
    (∀ u1 u2 u3 : ℝ, cotangentTriangleEnergy α β γ u1 u2 u3 = 0 ↔ u1 = u2 ∧ u2 = u3) ∧
    (Real.cot (2 * Real.pi / 3) < 0 ∧
      ∀ u1 u2 u3 : ℝ, 0 ≤ cotangentTriangleEnergy (Real.pi / 6) (Real.pi / 6) (2 * Real.pi / 3) u1 u2 u3) := by
  obtain ⟨hcot_id, hP_pos, hnonneg, hzero⟩ :=
    cotangentTriangleEnergy_core α β γ hα0 hαπ hβ0 hβπ hγ0 hγπ hsum
  have hcot_obt : Real.cot (2 * Real.pi / 3) < 0 := by
    rw [Real.cot_eq_cos_div_sin]
    have h2pi3 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h2pi3, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hden : 0 < Real.sqrt 3 / 2 := div_pos hsqrt (by norm_num)
    exact div_neg_of_neg_of_pos (by norm_num) hden
  have hobt_nonneg : ∀ u1 u2 u3 : ℝ,
      0 ≤ cotangentTriangleEnergy (Real.pi / 6) (Real.pi / 6) (2 * Real.pi / 3) u1 u2 u3 :=
    (cotangentTriangleEnergy_core (Real.pi / 6) (Real.pi / 6) (2 * Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by ring)).2.2.1
  exact ⟨hcot_id, hP_pos, hnonneg, hzero, hcot_obt, hobt_nonneg⟩

/-! ### Solution 1b: Equation (1) Rigid-Motion Invariance, Scaling Law, and Sign-Loss Audit #1 -/

/-- Solution 1b (Equation (1) & Figs. 1B/A4 — E(3) Invariance, Scaling, and Sign-Loss Audit #1):
    For the discrete cotangent Laplace–Beltrami mean curvature `H = (1/2) ‖Δ_M p‖`:
    (1) `H ≥ 0` unconditionally (unsigned),
    (2) exact `E(3)` invariance under arbitrary rotation/reflection `R ∈ O(3)` and translation `t`,
    (3) exact spatial scaling law `H(c M) = c⁻¹ H(M)` for `c > 0` (with invariant cotangent
        weights and area scaling `A_i ↦ c² A_i`), and
    (4) **Audit #1 (Concave–Convex Collapse)**: opposite-sign normal curvature vectors `-2h n`
        (concave cup) and `+2h n` (convex cap) yield identical unsigned `H = h` and vanish under
        Eq. (5)'s `ΔH_ij = 0`, whereas oriented `signedMeanCurvature` separates them by `2h > 0`. -/
theorem solution_mean_curvature_eq1_invariance_scaling_and_sign_audit
    {n : ℕ} (A : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (p : Fin n → Fin 3 → ℝ) (i : Fin n) (hAi : 0 < A i)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (t : Fin 3 → ℝ)
    (c : ℝ) (hc : 0 < c)
    (nvec : Fin 3 → ℝ) (hnvec : vecNormSq nvec = 1) (h : ℝ) (hh : 0 < h) :
    (0 ≤ meanCurvatureEq1 A w p i) ∧
    (meanCurvatureEq1 A w (fun j c' => R.mulVec (p j) c' + t c') i = meanCurvatureEq1 A w p i) ∧
    (meanCurvatureEq1 (fun j => c ^ 2 * A j) w (fun j c' => c * p j c') i =
      c⁻¹ * meanCurvatureEq1 A w p i) ∧
    (let vCup : Fin 3 → ℝ := fun k => -(2 * h) * nvec k
     let vCap : Fin 3 → ℝ := fun k => (2 * h) * nvec k
     (1 / 2 : ℝ) * vecNorm vCup = h ∧
     (1 / 2 : ℝ) * vecNorm vCap = h ∧
     edgeMeanCurvDiff ((1 / 2 : ℝ) * vecNorm vCup) ((1 / 2 : ℝ) * vecNorm vCap) = 0 ∧
     signedMeanCurvature vCup nvec = -h ∧
     signedMeanCurvature vCap nvec = h ∧
     |signedMeanCurvature vCup nvec - signedMeanCurvature vCap nvec| = 2 * h) := by
  have hnonneg : 0 ≤ meanCurvatureEq1 A w p i := by
    simp only [meanCurvatureEq1]
    exact mul_nonneg (by norm_num) (vecNorm_nonneg _)
  have he3 : meanCurvatureEq1 A w (fun j c' => R.mulVec (p j) c' + t c') i =
      meanCurvatureEq1 A w p i := by
    have hlap : discreteLaplaceBeltrami A w (fun j c' => R.mulVec (p j) c' + t c') i =
        R.mulVec (discreteLaplaceBeltrami A w p i) := by
      ext c'
      simp only [discreteLaplaceBeltrami, Matrix.mulVec, dotProduct]
      calc (1 / A i) * ∑ j : Fin n, w i j * ((∑ k : Fin 3, R c' k * p j k + t c') -
            (∑ k : Fin 3, R c' k * p i k + t c'))
          = (1 / A i) * ∑ j : Fin n, ∑ k : Fin 3, R c' k * (w i j * (p j k - p i k)) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsub : (∑ k : Fin 3, R c' k * p j k + t c') - (∑ k : Fin 3, R c' k * p i k + t c') =
                ∑ k : Fin 3, R c' k * (p j k - p i k) := by
              rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [hsub, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (1 / A i) * ∑ k : Fin 3, ∑ j : Fin n, R c' k * (w i j * (p j k - p i k)) := by
            rw [Finset.sum_comm]
        _ = ∑ k : Fin 3, R c' k * ((1 / A i) * ∑ j : Fin n, w i j * (p j k - p i k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
            ring
    simp only [meanCurvatureEq1, vecNorm, hlap, orthogonal_preserves_normSq R hR]
  have hscale : meanCurvatureEq1 (fun j => c ^ 2 * A j) w (fun j c' => c * p j c') i =
      c⁻¹ * meanCurvatureEq1 A w p i := by
    have hlap : discreteLaplaceBeltrami (fun j => c ^ 2 * A j) w (fun j c' => c * p j c') i =
        fun c' => c⁻¹ * discreteLaplaceBeltrami A w p i c' := by
      ext c'
      simp only [discreteLaplaceBeltrami]
      have hsum : ∑ j : Fin n, w i j * (c * p j c' - c * p i c') =
          c * ∑ j : Fin n, w i j * (p j c' - p i c') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      field_simp [ne_of_gt hc, ne_of_gt hAi]
    simp only [meanCurvatureEq1, vecNorm, hlap]
    have hnsq : vecNormSq (fun c' => c⁻¹ * discreteLaplaceBeltrami A w p i c') =
        (c⁻¹) ^ 2 * vecNormSq (discreteLaplaceBeltrami A w p i) := by
      simp only [vecNormSq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => by ring
    rw [hnsq, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (le_of_lt (inv_pos.mpr hc))]
    ring
  have hsign_audit :
      let vCup : Fin 3 → ℝ := fun k => -(2 * h) * nvec k
      let vCap : Fin 3 → ℝ := fun k => (2 * h) * nvec k
      (1 / 2 : ℝ) * vecNorm vCup = h ∧
      (1 / 2 : ℝ) * vecNorm vCap = h ∧
      edgeMeanCurvDiff ((1 / 2 : ℝ) * vecNorm vCup) ((1 / 2 : ℝ) * vecNorm vCap) = 0 ∧
      signedMeanCurvature vCup nvec = -h ∧
      signedMeanCurvature vCap nvec = h ∧
      |signedMeanCurvature vCup nvec - signedMeanCurvature vCap nvec| = 2 * h := by
    dsimp only
    have hnvec' : ∑ k : Fin 3, (nvec k) ^ 2 = 1 := by simpa only [vecNormSq] using hnvec
    have hcup_nsq : vecNormSq (fun k => -(2 * h) * nvec k) = (2 * h) ^ 2 := by
      simp only [vecNormSq]
      calc ∑ k : Fin 3, (-(2 * h) * nvec k) ^ 2
          = (2 * h) ^ 2 * ∑ k : Fin 3, (nvec k) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (2 * h) ^ 2 := by rw [hnvec', mul_one]
    have hcap_nsq : vecNormSq (fun k => (2 * h) * nvec k) = (2 * h) ^ 2 := by
      simp only [vecNormSq]
      calc ∑ k : Fin 3, ((2 * h) * nvec k) ^ 2
          = (2 * h) ^ 2 * ∑ k : Fin 3, (nvec k) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (2 * h) ^ 2 := by rw [hnvec', mul_one]
    have hcup_norm : (1 / 2 : ℝ) * vecNorm (fun k => -(2 * h) * nvec k) = h := by
      simp only [vecNorm, hcup_nsq, Real.sqrt_sq (by linarith : 0 ≤ 2 * h)]; ring
    have hcap_norm : (1 / 2 : ℝ) * vecNorm (fun k => (2 * h) * nvec k) = h := by
      simp only [vecNorm, hcap_nsq, Real.sqrt_sq (by linarith : 0 ≤ 2 * h)]; ring
    have hcup_signed : signedMeanCurvature (fun k => -(2 * h) * nvec k) nvec = -h := by
      simp only [signedMeanCurvature, vecDot]
      calc (1 / 2 : ℝ) * ∑ k : Fin 3, -(2 * h) * nvec k * nvec k
          = -h * ∑ k : Fin 3, (nvec k) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = -h := by rw [hnvec', mul_one]
    have hcap_signed : signedMeanCurvature (fun k => (2 * h) * nvec k) nvec = h := by
      simp only [signedMeanCurvature, vecDot]
      calc (1 / 2 : ℝ) * ∑ k : Fin 3, (2 * h) * nvec k * nvec k
          = h * ∑ k : Fin 3, (nvec k) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = h := by rw [hnvec', mul_one]
    refine ⟨hcup_norm, hcap_norm, ?_, hcup_signed, hcap_signed, ?_⟩
    · simp only [edgeMeanCurvDiff, hcup_norm, hcap_norm, sub_self, abs_zero]
    · rw [hcup_signed, hcap_signed]
      have : -h - h = -(2 * h) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
  exact ⟨hnonneg, he3, hscale, hsign_audit⟩

/-! ### Solution 2: Discrete Gauss–Bonnet Invariance & Principal Curvature Algebra -/

/-- Solution 2 (Section 4.3 & Table A8 — Discrete Gauss–Bonnet & Principal Curvature Algebra):
    (1) On any closed triangulated 2-manifold `(V, E, F)` with `3 F = 2 E`, Euler characteristic
        `χ = V - E + F`, positive Voronoi areas `A_i > 0` (`A_tot = ∑ A_i > 0`), and vertex angle
        sums `Θ_i` summing to `π F`:
        `F = 2 V - 2 χ`, `∑ A_i K_i = 2 π χ`, area-weighted mean `(∑ A_i K_i) / A_tot = 2 π χ / A_tot`,
        and `K_i` scales as `c⁻²` under uniform dilation `c > 0`.
    (2) For principal curvatures `κ₁, κ₂ ∈ ℝ`, `H_s² - K = ((κ₁ - κ₂)/2)² ≥ 0` (equality iff
        umbilic `κ₁ = κ₂`), with quadratic recovery `κ₁ = H_s + √(H_s² - K)`, `κ₂ = H_s - √(H_s² - K)`
        whenever `κ₁ ≥ κ₂`, and exact `c⁻¹`, `c⁻²` scaling laws. -/
theorem solution_gauss_bonnet_and_principal_curvature_algebra
    {V : ℕ} (E F : ℕ) (hclosed : 3 * F = 2 * E)
    (A Θ : Fin V → ℝ) (hA : ∀ i, 0 < A i) (hAtot : 0 < ∑ i : Fin V, A i)
    (hΘsum : ∑ i : Fin V, Θ i = Real.pi * (F : ℝ))
    (c : ℝ) (hc : 0 < c) (k1 k2 : ℝ) :
    let χ : ℝ := (V : ℝ) - (E : ℝ) + (F : ℝ)
    let Atot : ℝ := ∑ i : Fin V, A i
    ((F : ℝ) = 2 * (V : ℝ) - 2 * χ) ∧
    (∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i) = 2 * Real.pi * χ) ∧
    ((∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i)) / Atot = 2 * Real.pi * χ / Atot) ∧
    (0 < χ → 0 < (∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i)) / Atot) ∧
    (∀ i, discreteGaussianCurvature (Θ i) (c ^ 2 * A i) =
      c⁻¹ ^ 2 * discreteGaussianCurvature (Θ i) (A i)) ∧
    ((meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2 =
      ((k1 - k2) / 2) ^ 2) ∧
    (0 ≤ (meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2) ∧
    ((meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2 = 0 ↔ k1 = k2) ∧
    (k2 ≤ k1 →
      k1 = meanCurvatureFromPrincipal k1 k2 +
        Real.sqrt ((meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2) ∧
      k2 = meanCurvatureFromPrincipal k1 k2 -
        Real.sqrt ((meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2)) ∧
    (meanCurvatureFromPrincipal (c⁻¹ * k1) (c⁻¹ * k2) = c⁻¹ * meanCurvatureFromPrincipal k1 k2 ∧
      gaussianCurvatureFromPrincipal (c⁻¹ * k1) (c⁻¹ * k2) =
        c⁻¹ ^ 2 * gaussianCurvatureFromPrincipal k1 k2) := by
  dsimp only
  have hclR : 3 * (F : ℝ) = 2 * (E : ℝ) := by exact_mod_cast hclosed
  have hF_euler : (F : ℝ) = 2 * (V : ℝ) - 2 * ((V : ℝ) - (E : ℝ) + (F : ℝ)) := by linarith
  have hGB : ∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i) =
      2 * Real.pi * ((V : ℝ) - (E : ℝ) + (F : ℝ)) := by
    have hterm : ∀ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i) = 2 * Real.pi - Θ i := by
      intro i
      simp only [discreteGaussianCurvature]
      field_simp [ne_of_gt (hA i)]
    calc ∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i)
        = ∑ i : Fin V, (2 * Real.pi - Θ i) := Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ _i : Fin V, (2 * Real.pi)) - ∑ i : Fin V, Θ i := Finset.sum_sub_distrib _ _
      _ = (V : ℝ) * (2 * Real.pi) - Real.pi * (F : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hΘsum]
      _ = Real.pi * (2 * (V : ℝ) - (F : ℝ)) := by ring
      _ = Real.pi * (2 * ((V : ℝ) - (E : ℝ) + (F : ℝ))) := by congr 1; linarith
      _ = 2 * Real.pi * ((V : ℝ) - (E : ℝ) + (F : ℝ)) := by ring
  have hKmean : (∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i)) / (∑ i : Fin V, A i) =
      2 * Real.pi * ((V : ℝ) - (E : ℝ) + (F : ℝ)) / (∑ i : Fin V, A i) := by
    rw [hGB]
  have hKmean_pos : 0 < (V : ℝ) - (E : ℝ) + (F : ℝ) →
      0 < (∑ i : Fin V, A i * discreteGaussianCurvature (Θ i) (A i)) / (∑ i : Fin V, A i) := by
    intro hχ
    rw [hKmean]
    exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hχ) hAtot
  have hKscale : ∀ i, discreteGaussianCurvature (Θ i) (c ^ 2 * A i) =
      c⁻¹ ^ 2 * discreteGaussianCurvature (Θ i) (A i) := by
    intro i
    simp only [discreteGaussianCurvature]
    field_simp [ne_of_gt hc, ne_of_gt (hA i)]
  have hdisc : (meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2 =
      ((k1 - k2) / 2) ^ 2 := by
    simp only [meanCurvatureFromPrincipal, gaussianCurvatureFromPrincipal]; ring
  have hdisc_nn : 0 ≤ (meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2 := by
    rw [hdisc]; positivity
  have hdisc_zero :
      (meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2 = 0 ↔ k1 = k2 := by
    rw [hdisc]
    constructor
    · intro h0
      have : (k1 - k2) / 2 = 0 := sq_eq_zero_iff.mp h0
      linarith
    · intro heq; rw [heq]; norm_num
  have hrec : k2 ≤ k1 →
      k1 = meanCurvatureFromPrincipal k1 k2 +
        Real.sqrt ((meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2) ∧
      k2 = meanCurvatureFromPrincipal k1 k2 -
        Real.sqrt ((meanCurvatureFromPrincipal k1 k2) ^ 2 - gaussianCurvatureFromPrincipal k1 k2) := by
    intro hle
    rw [hdisc, Real.sqrt_sq (by linarith : 0 ≤ (k1 - k2) / 2)]
    simp only [meanCurvatureFromPrincipal]
    constructor <;> ring
  have hpscale : meanCurvatureFromPrincipal (c⁻¹ * k1) (c⁻¹ * k2) = c⁻¹ * meanCurvatureFromPrincipal k1 k2 ∧
      gaussianCurvatureFromPrincipal (c⁻¹ * k1) (c⁻¹ * k2) =
        c⁻¹ ^ 2 * gaussianCurvatureFromPrincipal k1 k2 := by
    simp only [meanCurvatureFromPrincipal, gaussianCurvatureFromPrincipal]
    constructor <;> ring
  exact ⟨hF_euler, hGB, hKmean, hKmean_pos, hKscale, hdisc, hdisc_nn, hdisc_zero, hrec, hpscale⟩

/-! ### Solution 3: Equation (2) Koenderink Shape Index Audit, Polar Identity, and Classification -/

/-- Solution 3 (Equation (2) — Koenderink Shape Index Audit #2 & Classification):
    Audits `s(κ₁, κ₂) = (2/π) arctan((κ₁ + κ₂)/(κ₁ - κ₂))`:
    (1) **Strict Open-Interval Range Audit**: `-1 < s(κ₁, κ₂) < 1` strictly for all `κ₁ ≠ κ₂`
        (Eq. (2) never attains the claimed closed endpoints `±1`);
    (2) **Ordering Antisymmetry & Scale Invariance**: `s(κ₂, κ₁) = -s(κ₁, κ₂)` (sign flip if
        ordering `κ₁ ≥ κ₂` is swapped) and `s(c⁻¹ κ₁, c⁻¹ κ₂) = s(κ₁, κ₂)` for all `c > 0`;
    (3) **Unremovable Planar Essential Discontinuity at `(0, 0)`**: every value `y ∈ (-1, 1)` is
        attained arbitrarily close to `(0, 0)` with `κ₁ > κ₂`;
    (4) **Umbilical Limits & Regularized Extension**: approaching spherical cap (`κ₀ > 0`) gives
        `s → +1`, approaching spherical cup (`κ₀ < 0`) gives `s → -1`, and `shapeIndexRegularized`
        attains `[-1, 1]` on `{κ₁ ≥ κ₂} \ {(0, 0)}`;
    (5) **Polar-Curvature Decomposition & Geometry Regimes** for `κ₁ > κ₂`:
        `H_s = C sin(π s / 2)`, `(κ₁ - κ₂)/2 = C cos(π s / 2)`, `K = -C² cos(π s)`, exact
        landmarks (saddle `0`, rut `-1/2`, ridge `+1/2`), and regime equivalences for saddle
        (`K < 0 ↔ s ∈ (-1/2, 1/2)`), cup (`K > 0, H_s < 0 ↔ s ∈ (-1, -1/2)`), and cap
        (`K > 0, H_s > 0 ↔ s ∈ (1/2, 1)`). -/
theorem solution_shape_index_audit_and_classification :
    (∀ k1 k2 : ℝ, k1 ≠ k2 → -1 < shapeIndexEq2 k1 k2 ∧ shapeIndexEq2 k1 k2 < 1) ∧
    (∀ k1 k2 : ℝ, shapeIndexEq2 k2 k1 = -shapeIndexEq2 k1 k2) ∧
    (∀ c k1 k2 : ℝ, 0 < c → shapeIndexEq2 (c⁻¹ * k1) (c⁻¹ * k2) = shapeIndexEq2 k1 k2) ∧
    (∀ y ε : ℝ, -1 < y → y < 1 → 0 < ε →
      ∃ k1 k2 : ℝ, k2 < k1 ∧ k1 ^ 2 + k2 ^ 2 < ε ^ 2 ∧ shapeIndexEq2 k1 k2 = y) ∧
    (∀ k0 η : ℝ, 0 < k0 → 0 < η →
      ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
        1 - η < shapeIndexEq2 (k0 + δ) k0 ∧ shapeIndexEq2 (k0 + δ) k0 < 1) ∧
    (∀ k0 η : ℝ, k0 < 0 → 0 < η →
      ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
        -1 < shapeIndexEq2 k0 (k0 - δ) ∧ shapeIndexEq2 k0 (k0 - δ) < -1 + η) ∧
    (∀ k1 k2 : ℝ, -1 ≤ shapeIndexRegularized k1 k2 ∧ shapeIndexRegularized k1 k2 ≤ 1) ∧
    (∀ k1 k2 : ℝ, k2 < k1 →
      let s := shapeIndexEq2 k1 k2
      let C := curvedness k1 k2
      meanCurvatureFromPrincipal k1 k2 = C * Real.sin (Real.pi / 2 * s) ∧
      (k1 - k2) / 2 = C * Real.cos (Real.pi / 2 * s) ∧
      gaussianCurvatureFromPrincipal k1 k2 = -(C ^ 2) * Real.cos (Real.pi * s) ∧
      (gaussianCurvatureFromPrincipal k1 k2 < 0 ↔ -1 / 2 < s ∧ s < 1 / 2) ∧
      (0 < gaussianCurvatureFromPrincipal k1 k2 ∧ meanCurvatureFromPrincipal k1 k2 < 0 ↔
        -1 < s ∧ s < -1 / 2) ∧
      (0 < gaussianCurvatureFromPrincipal k1 k2 ∧ 0 < meanCurvatureFromPrincipal k1 k2 ↔
        1 / 2 < s ∧ s < 1)) ∧
    ((∀ k : ℝ, 0 < k → shapeIndexEq2 k (-k) = 0) ∧
     (∀ k : ℝ, k < 0 → shapeIndexEq2 0 k = -1 / 2) ∧
     (∀ k : ℝ, 0 < k → shapeIndexEq2 k 0 = 1 / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  -- (1) Strict open range (-1, 1)
  have hrange : ∀ k1 k2 : ℝ, k1 ≠ k2 → -1 < shapeIndexEq2 k1 k2 ∧ shapeIndexEq2 k1 k2 < 1 := by
    intro k1 k2 _
    simp only [shapeIndexEq2]
    have hlo : -(Real.pi / 2) < Real.arctan ((k1 + k2) / (k1 - k2)) := Real.neg_pi_div_two_lt_arctan _
    have hhi : Real.arctan ((k1 + k2) / (k1 - k2)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
    have hmul_lo := mul_lt_mul_of_pos_left hlo hpos
    have hmul_hi := mul_lt_mul_of_pos_left hhi hpos
    have h1 : 2 / Real.pi * -(Real.pi / 2) = -1 := by field_simp [hpi_ne]
    have h2 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [hpi_ne]
    exact ⟨by linarith, by linarith⟩
  -- (2a) Antisymmetry under swapping principal curvatures
  have hanti : ∀ k1 k2 : ℝ, shapeIndexEq2 k2 k1 = -shapeIndexEq2 k1 k2 := by
    intro k1 k2
    simp only [shapeIndexEq2]
    have hrat : (k2 + k1) / (k2 - k1) = -((k1 + k2) / (k1 - k2)) := by
      have : k2 - k1 = -(k1 - k2) := by ring
      rw [this, div_neg, add_comm]
    rw [hrat, Real.arctan_neg]
    ring
  -- (2b) Exact scale invariance
  have hscale : ∀ c k1 k2 : ℝ, 0 < c → shapeIndexEq2 (c⁻¹ * k1) (c⁻¹ * k2) = shapeIndexEq2 k1 k2 := by
    intro c k1 k2 hc
    simp only [shapeIndexEq2]
    have hrat : (c⁻¹ * k1 + c⁻¹ * k2) / (c⁻¹ * k1 - c⁻¹ * k2) = (k1 + k2) / (k1 - k2) := by
      have hne : c⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hc)
      calc (c⁻¹ * k1 + c⁻¹ * k2) / (c⁻¹ * k1 - c⁻¹ * k2)
          = (c⁻¹ * (k1 + k2)) / (c⁻¹ * (k1 - k2)) := by ring
        _ = (k1 + k2) / (k1 - k2) := mul_div_mul_left _ _ hne
    rw [hrat]
  -- (3) Unremovable planar essential discontinuity at (0, 0)
  have hdisc : ∀ y ε : ℝ, -1 < y → y < 1 → 0 < ε →
      ∃ k1 k2 : ℝ, k2 < k1 ∧ k1 ^ 2 + k2 ^ 2 < ε ^ 2 ∧ shapeIndexEq2 k1 k2 = y := by
    intro y ε hylo hyhi hε
    set θ := Real.pi / 2 * y
    have hθ_lo : -(Real.pi / 2) < θ := by dsimp only [θ]; nlinarith
    have hθ_hi : θ < Real.pi / 2 := by dsimp only [θ]; nlinarith
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
    set r := ε / 2
    have hr : 0 < r := by dsimp only [r]; linarith
    refine ⟨(r / 2) * (Real.sin θ + Real.cos θ), (r / 2) * (Real.sin θ - Real.cos θ), ?_, ?_, ?_⟩
    · have : (r / 2) * (Real.sin θ + Real.cos θ) - (r / 2) * (Real.sin θ - Real.cos θ) =
          r * Real.cos θ := by ring
      nlinarith [mul_pos hr hcos_pos]
    · have hsum : ((r / 2) * (Real.sin θ + Real.cos θ)) ^ 2 +
          ((r / 2) * (Real.sin θ - Real.cos θ)) ^ 2 = (r ^ 2 / 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
        ring
      rw [hsum, Real.sin_sq_add_cos_sq, mul_one]
      have : r ^ 2 / 2 = ε ^ 2 / 8 := by simp only [r]; ring
      rw [this]
      nlinarith [sq_pos_of_pos hε]
    · simp only [shapeIndexEq2]
      have hnum : (r / 2) * (Real.sin θ + Real.cos θ) + (r / 2) * (Real.sin θ - Real.cos θ) =
          r * Real.sin θ := by ring
      have hden : (r / 2) * (Real.sin θ + Real.cos θ) - (r / 2) * (Real.sin θ - Real.cos θ) =
          r * Real.cos θ := by ring
      rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hr), ← Real.tan_eq_sin_div_cos,
        Real.arctan_tan hθ_lo hθ_hi]
      simp only [θ]
      field_simp [hpi_ne]
  -- (4a) Spherical cap umbilical limit (+1)
  have hlim_cap : ∀ k0 η : ℝ, 0 < k0 → 0 < η →
      ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
        1 - η < shapeIndexEq2 (k0 + δ) k0 ∧ shapeIndexEq2 (k0 + δ) k0 < 1 := by
    intro k0 η hk0 hη
    by_cases hη2 : 2 ≤ η
    · refine ⟨1, by norm_num, fun δ hδ _ => ?_⟩
      have hr := hrange (k0 + δ) k0 (by linarith)
      exact ⟨by linarith, hr.2⟩
    · push Not at hη2
      set θ := (Real.pi / 2) * (1 - η / 2)
      have hθ_lo : -(Real.pi / 2) < θ := by dsimp only [θ]; nlinarith
      have hθ_hi : θ < Real.pi / 2 := by dsimp only [θ]; nlinarith
      have hθ_pos : 0 < θ := by dsimp only [θ]; nlinarith
      have htan_pos : 0 < Real.tan θ := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith))
          (Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩)
      refine ⟨2 * k0 / Real.tan θ, div_pos (by linarith) htan_pos, fun δ hδ hδlt => ?_⟩
      have hne : k0 + δ ≠ k0 := by linarith
      have hr := hrange (k0 + δ) k0 hne
      refine ⟨?_, hr.2⟩
      have hgt : Real.tan θ < (k0 + δ + k0) / (k0 + δ - k0) := by
        have hsub : k0 + δ - k0 = δ := by ring
        rw [hsub, lt_div_iff₀ hδ]
        have h1 : Real.tan θ * δ < Real.tan θ * (2 * k0 / Real.tan θ) :=
          mul_lt_mul_of_pos_left hδlt htan_pos
        have h2 : Real.tan θ * (2 * k0 / Real.tan θ) = 2 * k0 :=
          mul_div_cancel₀ (2 * k0) (ne_of_gt htan_pos)
        linarith
      have harc : θ < Real.arctan ((k0 + δ + k0) / (k0 + δ - k0)) := by
        rw [← Real.arctan_tan hθ_lo hθ_hi]
        exact Real.arctan_strictMono hgt
      simp only [shapeIndexEq2]
      have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
      have hmul := mul_lt_mul_of_pos_left harc hpos
      have hsimp : 2 / Real.pi * θ = 1 - η / 2 := by
        simp only [θ]; field_simp [hpi_ne]
      linarith
  -- (4b) Spherical cup umbilical limit (-1) via antisymmetry
  have hlim_cup : ∀ k0 η : ℝ, k0 < 0 → 0 < η →
      ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 →
        -1 < shapeIndexEq2 k0 (k0 - δ) ∧ shapeIndexEq2 k0 (k0 - δ) < -1 + η := by
    intro k0 η hk0 hη
    obtain ⟨δ0, hδ0, hcap⟩ := hlim_cap (-k0) η (by linarith) hη
    refine ⟨δ0, hδ0, fun δ hδ hδlt => ?_⟩
    have hc := hcap δ hδ hδlt
    have hsym : shapeIndexEq2 k0 (k0 - δ) = -shapeIndexEq2 (-k0 + δ) (-k0) := by
      simp only [shapeIndexEq2]
      have hrat : (k0 + (k0 - δ)) / (k0 - (k0 - δ)) = -((-k0 + δ + -k0) / (-k0 + δ - -k0)) := by
        have h1 : k0 - (k0 - δ) = δ := by ring
        have h2 : -k0 + δ - -k0 = δ := by ring
        rw [h1, h2]; ring
      rw [hrat, Real.arctan_neg]; ring
    rw [hsym]
    exact ⟨by linarith, by linarith⟩
  -- (4c) Regularized extension bounds [-1, 1]
  have hreg : ∀ k1 k2 : ℝ, -1 ≤ shapeIndexRegularized k1 k2 ∧ shapeIndexRegularized k1 k2 ≤ 1 := by
    intro k1 k2
    simp only [shapeIndexRegularized]
    split_ifs with hne hpos hneg
    · have hr := hrange k1 k2 hne; exact ⟨le_of_lt hr.1, le_of_lt hr.2⟩
    · norm_num
    · norm_num
    · norm_num
  -- (5) Polar-curvature decomposition & geometric classification for k2 < k1
  have hpolar : ∀ k1 k2 : ℝ, k2 < k1 →
      let s := shapeIndexEq2 k1 k2
      let C := curvedness k1 k2
      meanCurvatureFromPrincipal k1 k2 = C * Real.sin (Real.pi / 2 * s) ∧
      (k1 - k2) / 2 = C * Real.cos (Real.pi / 2 * s) ∧
      gaussianCurvatureFromPrincipal k1 k2 = -(C ^ 2) * Real.cos (Real.pi * s) ∧
      (gaussianCurvatureFromPrincipal k1 k2 < 0 ↔ -1 / 2 < s ∧ s < 1 / 2) ∧
      (0 < gaussianCurvatureFromPrincipal k1 k2 ∧ meanCurvatureFromPrincipal k1 k2 < 0 ↔
        -1 < s ∧ s < -1 / 2) ∧
      (0 < gaussianCurvatureFromPrincipal k1 k2 ∧ 0 < meanCurvatureFromPrincipal k1 k2 ↔
        1 / 2 < s ∧ s < 1) := by
    intro k1 k2 hlt
    dsimp only
    have hdiff : 0 < k1 - k2 := by linarith
    have hdiff_ne : k1 - k2 ≠ 0 := ne_of_gt hdiff
    set x := (k1 + k2) / (k1 - k2)
    set s := shapeIndexEq2 k1 k2
    set C := curvedness k1 k2
    have hC2_pos : 0 < (k1 ^ 2 + k2 ^ 2) / 2 := by
      have : k1 ^ 2 + k2 ^ 2 = ((k1 + k2) ^ 2 + (k1 - k2) ^ 2) / 2 := by ring
      nlinarith [sq_nonneg (k1 + k2), sq_pos_of_pos hdiff]
    have hC_pos : 0 < C := Real.sqrt_pos.mpr hC2_pos
    have hC_sq : C ^ 2 = (k1 ^ 2 + k2 ^ 2) / 2 := Real.sq_sqrt (le_of_lt hC2_pos)
    have hθ : Real.pi / 2 * s = Real.arctan x := by
      simp only [s, shapeIndexEq2, x]
      field_simp [hpi_ne]
    have h1x2 : 1 + x ^ 2 = (2 * C / (k1 - k2)) ^ 2 := by
      simp only [x]
      rw [div_pow, div_pow, mul_pow, hC_sq]
      field_simp [hdiff_ne]
      ring
    have hsqrt1x2 : Real.sqrt (1 + x ^ 2) = 2 * C / (k1 - k2) := by
      rw [h1x2, Real.sqrt_sq (div_nonneg (by linarith) (le_of_lt hdiff))]
    have hcos_eq : (k1 - k2) / 2 = C * Real.cos (Real.pi / 2 * s) := by
      rw [hθ, Real.cos_arctan, hsqrt1x2]
      field_simp [ne_of_gt hC_pos, hdiff_ne]
    have hsin_eq : meanCurvatureFromPrincipal k1 k2 = C * Real.sin (Real.pi / 2 * s) := by
      rw [hθ, Real.sin_arctan, hsqrt1x2]
      simp only [meanCurvatureFromPrincipal, x]
      field_simp [ne_of_gt hC_pos, hdiff_ne]
    have hK_eq : gaussianCurvatureFromPrincipal k1 k2 = -(C ^ 2) * Real.cos (Real.pi * s) := by
      have hK_diff : gaussianCurvatureFromPrincipal k1 k2 =
          (meanCurvatureFromPrincipal k1 k2) ^ 2 - ((k1 - k2) / 2) ^ 2 := by
        simp only [gaussianCurvatureFromPrincipal, meanCurvatureFromPrincipal]; ring
      rw [hK_diff, hsin_eq, hcos_eq]
      have h2m : Real.pi * s = 2 * (Real.pi / 2 * s) := by ring
      rw [h2m, Real.cos_two_mul']
      ring
    have hs_range : -1 < s ∧ s < 1 := hrange k1 k2 (ne_of_gt hlt)
    -- Sign equivalences via tan / arctan monotonicity on x = (k1 + k2)/(k1 - k2)
    have hs_lt_half : s < 1 / 2 ↔ x < 1 := by
      have h1 : s < 1 / 2 ↔ Real.arctan x < Real.pi / 4 := by
        simp only [s, shapeIndexEq2, x]
        have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
        constructor <;> intro hh
        · have : 2 / Real.pi * Real.arctan ((k1 + k2) / (k1 - k2)) < 2 / Real.pi * (Real.pi / 4) := by
            have heq : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [hpi_ne]; ring
            linarith
          exact (mul_lt_mul_iff_right₀ hpos).mp this
        · have heq : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [hpi_ne]; ring
          have := mul_lt_mul_of_pos_left hh hpos
          linarith
      rw [h1, ← Real.arctan_one]
      exact Real.arctan_strictMono.lt_iff_lt
    have hs_gt_nhalf : -1 / 2 < s ↔ -1 < x := by
      have h1 : -1 / 2 < s ↔ -(Real.pi / 4) < Real.arctan x := by
        simp only [s, shapeIndexEq2, x]
        have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
        constructor <;> intro hh
        · have : 2 / Real.pi * -(Real.pi / 4) < 2 / Real.pi * Real.arctan ((k1 + k2) / (k1 - k2)) := by
            have heq : 2 / Real.pi * -(Real.pi / 4) = -1 / 2 := by field_simp [hpi_ne]; ring
            linarith
          exact (mul_lt_mul_iff_right₀ hpos).mp this
        · have heq : 2 / Real.pi * -(Real.pi / 4) = -1 / 2 := by field_simp [hpi_ne]; ring
          have := mul_lt_mul_of_pos_left hh hpos
          linarith
      rw [h1, ← Real.arctan_one, ← Real.arctan_neg]
      exact Real.arctan_strictMono.lt_iff_lt
    have hx_gt_1 : 1 < x ↔ 0 < k2 := by
      simp only [x]
      rw [lt_div_iff₀ hdiff]
      constructor <;> intro hh <;> linarith
    have hx_lt_n1 : x < -1 ↔ k1 < 0 := by
      simp only [x]
      rw [div_lt_iff₀ hdiff]
      constructor <;> intro hh <;> linarith
    have hx_lt_1 : x < 1 ↔ k2 < 0 := by
      simp only [x]
      rw [div_lt_iff₀ hdiff]
      constructor <;> intro hh <;> linarith
    have hx_gt_n1 : -1 < x ↔ 0 < k1 := by
      simp only [x]
      rw [lt_div_iff₀ hdiff]
      constructor <;> intro hh <;> linarith
    have hsaddle : gaussianCurvatureFromPrincipal k1 k2 < 0 ↔ -1 / 2 < s ∧ s < 1 / 2 := by
      rw [hs_gt_nhalf, hs_lt_half, hx_gt_n1, hx_lt_1]
      simp only [gaussianCurvatureFromPrincipal]
      constructor
      · intro hmul
        by_contra hnot
        push Not at hnot
        by_cases hk1 : 0 < k1
        · have hk2 : 0 ≤ k2 := hnot hk1
          nlinarith
        · push Not at hk1
          have hk2 : k2 < 0 := by linarith
          nlinarith
      · rintro ⟨h1, h2⟩; nlinarith
    have hcup : 0 < gaussianCurvatureFromPrincipal k1 k2 ∧ meanCurvatureFromPrincipal k1 k2 < 0 ↔
        -1 < s ∧ s < -1 / 2 := by
      have hs_lt_nhalf : s < -1 / 2 ↔ x < -1 := by
        have h1 : s < -1 / 2 ↔ Real.arctan x < -(Real.pi / 4) := by
          simp only [s, shapeIndexEq2, x]
          have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
          constructor <;> intro hh
          · have : 2 / Real.pi * Real.arctan ((k1 + k2) / (k1 - k2)) < 2 / Real.pi * -(Real.pi / 4) := by
              have heq : 2 / Real.pi * -(Real.pi / 4) = -1 / 2 := by field_simp [hpi_ne]; ring
              linarith
            exact (mul_lt_mul_iff_right₀ hpos).mp this
          · have heq : 2 / Real.pi * -(Real.pi / 4) = -1 / 2 := by field_simp [hpi_ne]; ring
            have := mul_lt_mul_of_pos_left hh hpos
            linarith
        rw [h1, ← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_strictMono.lt_iff_lt
      rw [hs_lt_nhalf, hx_lt_n1]
      simp only [gaussianCurvatureFromPrincipal, meanCurvatureFromPrincipal]
      constructor
      · rintro ⟨hKpos, hHneg⟩
        refine ⟨hs_range.1, ?_⟩
        by_contra hnot
        push Not at hnot
        nlinarith
      · rintro ⟨_, hk1neg⟩
        exact ⟨by nlinarith, by linarith⟩
    have hcap : 0 < gaussianCurvatureFromPrincipal k1 k2 ∧ 0 < meanCurvatureFromPrincipal k1 k2 ↔
        1 / 2 < s ∧ s < 1 := by
      have hs_gt_half : 1 / 2 < s ↔ 1 < x := by
        have h1 : 1 / 2 < s ↔ Real.pi / 4 < Real.arctan x := by
          simp only [s, shapeIndexEq2, x]
          have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
          constructor <;> intro hh
          · have : 2 / Real.pi * (Real.pi / 4) < 2 / Real.pi * Real.arctan ((k1 + k2) / (k1 - k2)) := by
              have heq : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [hpi_ne]; ring
              linarith
            exact (mul_lt_mul_iff_right₀ hpos).mp this
          · have heq : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [hpi_ne]; ring
            have := mul_lt_mul_of_pos_left hh hpos
            linarith
        rw [h1, ← Real.arctan_one]
        exact Real.arctan_strictMono.lt_iff_lt
      rw [hs_gt_half, hx_gt_1]
      simp only [gaussianCurvatureFromPrincipal, meanCurvatureFromPrincipal]
      constructor
      · rintro ⟨hKpos, hHpos⟩
        refine ⟨?_, hs_range.2⟩
        by_contra hnot
        push Not at hnot
        nlinarith
      · rintro ⟨hk2pos, _⟩
        exact ⟨by nlinarith, by linarith⟩
    exact ⟨hsin_eq, hcos_eq, hK_eq, hsaddle, hcup, hcap⟩
  -- (6) Canonical landmarks: saddle 0, rut -1/2, ridge +1/2
  have hland : (∀ k : ℝ, 0 < k → shapeIndexEq2 k (-k) = 0) ∧
      (∀ k : ℝ, k < 0 → shapeIndexEq2 0 k = -1 / 2) ∧
      (∀ k : ℝ, 0 < k → shapeIndexEq2 k 0 = 1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k _
      simp only [shapeIndexEq2, add_neg_cancel, zero_div, Real.arctan_zero, mul_zero]
    · intro k hk
      simp only [shapeIndexEq2, zero_add, zero_sub]
      rw [div_neg, div_self (ne_of_lt hk), Real.arctan_neg, Real.arctan_one]
      field_simp [hpi_ne]; ring
    · intro k hk
      simp only [shapeIndexEq2, add_zero, sub_zero, div_self (ne_of_gt hk), Real.arctan_one]
      field_simp [hpi_ne]; ring
  exact ⟨hrange, hanti, hscale, hdisc, hlim_cap, hlim_cup, hreg, hpolar, hland⟩

/-! ### Solution 4: Equation (3) HKS Monotonicity, Log-Convexity, Heat Trace & Scaling -/

/-- Solution 4 (Equation (3), Section 2.4/2.6 & Fig. A5 — HKS Spectral Theory):
    For any `m`-mode truncated HKS `HKS_t(v) = ∑_{i=1}^m e^{-λ_i t} φ_i(v)²` with `λ_i ≥ 0`:
    (1) non-negativity and monotone decrease in diffusion time `t₁ ≤ t₂ → HKS_{t₂} ≤ HKS_{t₁}`
        (proving Fig. A5);
    (2) exact 1st and 2nd time derivatives (`HKS' ≤ 0`, `HKS'' ≥ 0`) and **log-convexity**
        `HKS · HKS'' - (HKS')² = (1/2) ∑_{i,j} a_i a_j (λ_i - λ_j)² ≥ 0`;
    (3) **Spectral Heat Trace Identity**: for `M`-orthonormal eigenfunctions `∑_v A_v Φ_i(v)² = 1`
        and total surface area `A_tot = ∑_v A_v > 0`,
        `⟨HKS_t⟩_area = A_tot⁻¹ ∑_{i=1}^m e^{-λ_i t}` (a deterministic function of surface area
        and eigenvalues alone, reducing at `t = 0` to `m / A_tot` = `16 / A_tot` for Eq. (3) and
        satisfying the short-time linear lower bound `(m - t ∑ λ_i) / A_tot`), explaining Table 2
        sub-additivity and `HKS_{t_0}` TreeSHAP dominance;
    (4) exact spatial scaling law `HKS_t^{(cM)} = c⁻² HKS_{t/c²}^{(M)}` (non-scale-invariance);
    (5) exact orthogonal eigenspace basis invariance for degenerate eigenvalues. -/
theorem solution_hks_spectral_monotonicity_trace_and_scaling
    {m n d : ℕ} (lam : Fin m → ℝ) (hlam : ∀ i, 0 ≤ lam i) (phi : Fin m → ℝ)
    (t t1 t2 : ℝ) (ht : t1 ≤ t2)
    (A : Fin n → ℝ) (hAtot : 0 < ∑ v : Fin n, A v)
    (Phi : Fin m → Fin n → ℝ) (hortho : ∀ i, ∑ v : Fin n, A v * (Phi i v) ^ 2 = 1)
    (c : ℝ) (hc : 0 < c)
    (lam0 : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.transpose * Q = 1) (psi : Fin d → ℝ) :
    let hks1 := -(∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2)
    let hks2 := ∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2
    let Atot := ∑ v : Fin n, A v
    (0 ≤ hksTruncated lam phi t) ∧
    (hksTruncated lam phi t2 ≤ hksTruncated lam phi t1) ∧
    (HasDerivAt (hksTruncated lam phi) hks1 t ∧ hks1 ≤ 0) ∧
    (HasDerivAt (fun s => -(∑ i : Fin m, lam i * Real.exp (-(lam i) * s) * (phi i) ^ 2)) hks2 t ∧
      0 ≤ hks2) ∧
    (hksTruncated lam phi t * hks2 - hks1 ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        (Real.exp (-(lam i) * t) * (phi i) ^ 2) * (Real.exp (-(lam j) * t) * (phi j) ^ 2) *
          (lam i - lam j) ^ 2 ∧
      0 ≤ hksTruncated lam phi t * hks2 - hks1 ^ 2) ∧
    (∑ v : Fin n, A v * hksTruncated lam (fun i => Phi i v) t = heatTraceTruncated lam t) ∧
    ((∑ v : Fin n, A v * hksTruncated lam (fun i => Phi i v) t) / Atot =
      heatTraceTruncated lam t / Atot) ∧
    ((∑ v : Fin n, A v * hksTruncated lam (fun i => Phi i v) 0) / Atot = (m : ℝ) / Atot) ∧
    (((m : ℝ) - t * ∑ i : Fin m, lam i) / Atot ≤ heatTraceTruncated lam t / Atot) ∧
    (hksTruncated (fun i => c⁻¹ ^ 2 * lam i) (fun i => c⁻¹ * phi i) t =
      c⁻¹ ^ 2 * hksTruncated lam phi (t / c ^ 2)) ∧
    (hksTruncated (fun _ : Fin d => lam0) (Q.mulVec psi) t =
      hksTruncated (fun _ : Fin d => lam0) psi t) := by
  dsimp only
  -- (1a) Non-negativity
  have hnn : 0 ≤ hksTruncated lam phi t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
  -- (1b) Monotone decrease in t
  have hmono : hksTruncated lam phi t2 ≤ hksTruncated lam phi t1 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hexp : Real.exp (-(lam i) * t2) ≤ Real.exp (-(lam i) * t1) :=
      Real.exp_le_exp.mpr (by nlinarith [hlam i, ht])
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  -- (2a) First derivative
  have hd1 : HasDerivAt (hksTruncated lam phi)
      (-(∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2)) t := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun s => Real.exp (-(lam i) * s) * (phi i) ^ 2)
          (-(lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2)) t := by
      intro i _
      have hl : HasDerivAt (fun s : ℝ => -(lam i) * s) (-(lam i)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(lam i))
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(lam i) * s))
          (Real.exp (-(lam i) * t) * -(lam i)) t := hl.exp
      have hmc := he.mul_const ((phi i) ^ 2)
      have heq : Real.exp (-(lam i) * t) * -(lam i) * (phi i) ^ 2 =
          -(lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2) := by ring
      rwa [heq] at hmc
    have hsum := HasDerivAt.fun_sum hterm
    have hval : ∑ i : Fin m, -(lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2) =
        -(∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2) := by
      rw [Finset.sum_neg_distrib]
    rw [hval] at hsum
    exact hsum
  have hd1_le : -(∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2) ≤ 0 := by
    have : 0 ≤ ∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))) (sq_nonneg _)
    linarith
  -- (2b) Second derivative
  have hd2 : HasDerivAt (fun s => -(∑ i : Fin m, lam i * Real.exp (-(lam i) * s) * (phi i) ^ 2))
      (∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2) t := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun s => lam i * Real.exp (-(lam i) * s) * (phi i) ^ 2)
          (-((lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2)) t := by
      intro i _
      have hl : HasDerivAt (fun s : ℝ => -(lam i) * s) (-(lam i)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(lam i))
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(lam i) * s))
          (Real.exp (-(lam i) * t) * -(lam i)) t := hl.exp
      have h1 := (he.const_mul (lam i)).mul_const ((phi i) ^ 2)
      have heq : lam i * (Real.exp (-(lam i) * t) * -(lam i)) * (phi i) ^ 2 =
          -((lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2) := by ring
      rwa [heq] at h1
    have hsum := (HasDerivAt.fun_sum hterm).neg
    have hval : -(∑ i : Fin m, -((lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2)) =
        ∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2 := by
      rw [Finset.sum_neg_distrib, neg_neg]
    rwa [hval] at hsum
  have hd2_ge : 0 ≤ ∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))) (sq_nonneg _)
  -- (2c) Exact log-convexity / spectral variance identity
  have hlogconv_id :
      hksTruncated lam phi t * (∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2) -
        (-(∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        (Real.exp (-(lam i) * t) * (phi i) ^ 2) * (Real.exp (-(lam j) * t) * (phi j) ^ 2) *
          (lam i - lam j) ^ 2 := by
    let a : Fin m → ℝ := fun i => Real.exp (-(lam i) * t) * (phi i) ^ 2
    have hS0 : hksTruncated lam phi t = ∑ i : Fin m, a i := rfl
    have hS1 : ∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2 =
        ∑ i : Fin m, a i * lam i := Finset.sum_congr rfl fun i _ => by simp only [a]; ring
    have hS2 : ∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2 =
        ∑ i : Fin m, a i * (lam i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp only [a]; ring
    rw [hS0, hS1, hS2, neg_sq]
    have hA : (∑ i : Fin m, a i) * (∑ j : Fin m, a j * (lam j) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam j) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hB : (∑ i : Fin m, a i * (lam i) ^ 2) * (∑ j : Fin m, a j) =
        ∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hC : (∑ i : Fin m, a i * lam i) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i * lam j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i - lam j) ^ 2 =
        (∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i) ^ 2) -
        2 * (∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i * lam j)) +
        (∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam j) ^ 2) := by
      calc ∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i - lam j) ^ 2
          = ∑ i : Fin m, ∑ j : Fin m,
              (a i * a j * (lam i) ^ 2 - 2 * (a i * a j * (lam i * lam j)) +
                a i * a j * (lam j) ^ 2) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam i) ^ 2) -
            (∑ i : Fin m, ∑ j : Fin m, 2 * (a i * a j * (lam i * lam j))) +
            (∑ i : Fin m, ∑ j : Fin m, a i * a j * (lam j) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by
            congr 1; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hAB : (∑ i : Fin m, a i) * (∑ j : Fin m, a j * (lam j) ^ 2) =
        (∑ i : Fin m, a i * (lam i) ^ 2) * (∑ j : Fin m, a j) := mul_comm _ _
    rw [hR, ← hA, ← hB, ← hC, ← hAB]
    ring
  have hlogconv_nn :
      0 ≤ hksTruncated lam phi t * (∑ i : Fin m, (lam i) ^ 2 * Real.exp (-(lam i) * t) * (phi i) ^ 2) -
        (-(∑ i : Fin m, lam i * Real.exp (-(lam i) * t) * (phi i) ^ 2)) ^ 2 := by
    rw [hlogconv_id]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    have ha : ∀ k, 0 ≤ Real.exp (-(lam k) * t) * (phi k) ^ 2 := fun k =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (ha i) (ha j)) (sq_nonneg _)
  -- (3) Spectral Heat Trace Identity
  have htrace : ∀ s : ℝ, ∑ v : Fin n, A v * hksTruncated lam (fun i => Phi i v) s =
      heatTraceTruncated lam s := by
    intro s
    simp only [hksTruncated, heatTraceTruncated]
    calc ∑ v : Fin n, A v * ∑ i : Fin m, Real.exp (-(lam i) * s) * (Phi i v) ^ 2
        = ∑ v : Fin n, ∑ i : Fin m, Real.exp (-(lam i) * s) * (A v * (Phi i v) ^ 2) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin m, ∑ v : Fin n, Real.exp (-(lam i) * s) * (A v * (Phi i v) ^ 2) :=
          Finset.sum_comm
      _ = ∑ i : Fin m, Real.exp (-(lam i) * s) * ∑ v : Fin n, A v * (Phi i v) ^ 2 :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin m, Real.exp (-(lam i) * s) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hortho i, mul_one]
  have htrace_t := htrace t
  have htrace_mean : (∑ v : Fin n, A v * hksTruncated lam (fun i => Phi i v) t) / (∑ v : Fin n, A v) =
      heatTraceTruncated lam t / (∑ v : Fin n, A v) := by rw [htrace_t]
  have htrace_0 : (∑ v : Fin n, A v * hksTruncated lam (fun i => Phi i v) 0) / (∑ v : Fin n, A v) =
      (m : ℝ) / (∑ v : Fin n, A v) := by
    rw [htrace 0]
    simp only [heatTraceTruncated, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htaylor : ((m : ℝ) - t * ∑ i : Fin m, lam i) / (∑ v : Fin n, A v) ≤
      heatTraceTruncated lam t / (∑ v : Fin n, A v) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hAtot)
    have hsum_le : ∑ i : Fin m, (1 - lam i * t) ≤ ∑ i : Fin m, Real.exp (-(lam i) * t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := Real.add_one_le_exp (-(lam i) * t)
      linarith
    have hlhs : ∑ i : Fin m, (1 - lam i * t) = (m : ℝ) - t * ∑ i : Fin m, lam i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    simpa only [heatTraceTruncated, hlhs] using hsum_le
  -- (4) Exact spatial scaling law (non-scale-invariance)
  have hscale : hksTruncated (fun i => c⁻¹ ^ 2 * lam i) (fun i => c⁻¹ * phi i) t =
      c⁻¹ ^ 2 * hksTruncated lam phi (t / c ^ 2) := by
    simp only [hksTruncated]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : -(c⁻¹ ^ 2 * lam i) * t = -(lam i) * (t / c ^ 2) := by
      field_simp [ne_of_gt hc]
    rw [hexp]
    ring
  -- (5) Orthogonal eigenspace basis invariance
  have horth_inv : hksTruncated (fun _ : Fin d => lam0) (Q.mulVec psi) t =
      hksTruncated (fun _ : Fin d => lam0) psi t := by
    simp only [hksTruncated, ← Finset.mul_sum]
    have hns := orthogonal_preserves_normSq Q hQ psi
    simp only [vecNormSq] at hns
    rw [hns]
  exact ⟨hnn, hmono, ⟨hd1, hd1_le⟩, ⟨hd2, hd2_ge⟩, ⟨hlogconv_id, hlogconv_nn⟩,
    htrace_t, htrace_mean, htrace_0, htaylor, hscale, horth_inv⟩

/-! ### Solution 5: Equations (4)–(5) Cross-Attention Bounds, HKS Metric Audit #3 & Dimension Audit #4 -/

/-- Solution 5 (Equations (4)–(5) & Section 4.7 — Attention Bias, Pairwise Edge Metrics & Audits #3–#4):
    (1) **Eq. (4) Attention Bias**: `|cos(u, v)| ≤ 1`, `|α̃_ij - α_ij| ≤ β` for `β ≥ 0`, exact
        positive scaling invariance `cos(λ u, μ v) = cos(u, v)`, exact softmax multiplicative
        envelope `e^{-2β} p_j ≤ p̃_j ≤ e^{2β} p_j`, and uniform-geometry cancellation (`p̃_j = p_j`);
    (2) **Eq. (5) Curvature Edge Pseudometrics**: `ΔH_ij` and `Δκ_ij` are exact pseudometrics
        scaling as `c⁻¹`;
    (3) **Eq. (5) Tight HKS Cone Range**: on the nonnegative HKS cone (`u_k, v_k ≥ 0`),
        `0 ≤ d^{HKS}(u, v) ≤ 1` (strictly half the `[0, 2]` general cosine-distance range);
    (4) **Audit #3 (Triangle-Inequality Counterexample & Repaired Chordal Metric)**:
        The three strictly positive decreasing 2-mode HKS vectors `u=(15,8)`, `v=(4,3)`, `w=(21,20)`
        (realized verbatim by Eq. (3) with `λ = (0, ln 2)`, `t = (0, 1)`) satisfy
        `d^{HKS}(u,v) = 1/85`, `d^{HKS}(v,w) = 1/145`, `d^{HKS}(u,w) = 18/493`, violating the
        triangle inequality (`46/2465 < 90/2465`); meanwhile `√(2 d^{HKS}) = ‖û - v̂‖₂` IS an exact
        pseudometric and `d^{HKS}` obeys the sharp 2-relaxed semimetric inequality
        `d^{HKS}(u,w) ≤ 2(d^{HKS}(u,v) + d^{HKS}(v,w))`;
    (5) **Audit #4 (Section 4.7 Dimension Enumeration Discrepancy)**: global descriptor `= 59`,
        concat+DDG `= 2107`, B.3.3 edge width `= 80`, whereas the enumerated per-atom DDG slice
        components sum to `1 + 1 + 2 + 1 + 10 = 15 ≠ 16`. -/
theorem solution_attention_bias_and_edge_metric_audit
    {d N : ℕ} (u v w : Fin d → ℝ)
    (hu : 0 < vecNormSq u) (hv : 0 < vecNormSq v) (hw : 0 < vecNormSq w)
    (alpha beta lam mu : ℝ) (hbeta : 0 ≤ beta) (hlam : 0 < lam) (hmu : 0 < mu)
    (scores b : Fin N → ℝ) (hb : ∀ k, |b k| ≤ beta) (j : Fin N) (cShift : ℝ)
    (Hi Hj Hk : ℝ) :
    (-1 ≤ cosineSim u v ∧ cosineSim u v ≤ 1) ∧
    (|biasedAttentionScore alpha beta u v - alpha| ≤ beta) ∧
    (cosineSim (fun k => lam * u k) (fun k => mu * v k) = cosineSim u v) ∧
    (Real.exp (-2 * beta) * softmaxWeight scores j ≤
      softmaxWeight (fun k => scores k + b k) j ∧
     softmaxWeight (fun k => scores k + b k) j ≤
      Real.exp (2 * beta) * softmaxWeight scores j) ∧
    (softmaxWeight (fun k => scores k + cShift) j = softmaxWeight scores j) ∧
    (0 ≤ edgeMeanCurvDiff Hi Hj ∧
      edgeMeanCurvDiff Hi Hj = edgeMeanCurvDiff Hj Hi ∧
      edgeMeanCurvDiff Hi Hi = 0 ∧
      edgeMeanCurvDiff Hi Hk ≤ edgeMeanCurvDiff Hi Hj + edgeMeanCurvDiff Hj Hk ∧
      edgeMeanCurvDiff (lam⁻¹ * Hi) (lam⁻¹ * Hj) = lam⁻¹ * edgeMeanCurvDiff Hi Hj) ∧
    ((∀ k, 0 ≤ u k) → (∀ k, 0 ≤ v k) →
      0 ≤ hksCosineDistance u v ∧ hksCosineDistance u v ≤ 1) ∧
    ((∀ k : Fin 2, witnessHKSu k = hksTruncated ![0, Real.log 2] ![1, Real.sqrt 14] (k : ℝ)) ∧
     (∀ k : Fin 2, witnessHKSv k = hksTruncated ![0, Real.log 2] ![Real.sqrt 2, Real.sqrt 2] (k : ℝ)) ∧
     (∀ k : Fin 2, witnessHKSw k = hksTruncated ![0, Real.log 2] ![Real.sqrt 19, Real.sqrt 2] (k : ℝ)) ∧
     hksCosineDistance witnessHKSu witnessHKSv = 1 / 85 ∧
     hksCosineDistance witnessHKSv witnessHKSw = 1 / 145 ∧
     hksCosineDistance witnessHKSu witnessHKSw = 18 / 493 ∧
     hksCosineDistance witnessHKSu witnessHKSv + hksCosineDistance witnessHKSv witnessHKSw <
       hksCosineDistance witnessHKSu witnessHKSw) ∧
    (2 * hksCosineDistance u v = vecNormSq (fun k => u k / vecNorm u - v k / vecNorm v) ∧
     hksChordalDistance u w ≤ hksChordalDistance u v + hksChordalDistance v w ∧
     hksCosineDistance u w ≤ 2 * (hksCosineDistance u v + hksCosineDistance v w)) ∧
    (paperDescriptorDim = 59 ∧ paperConcatDDGDim = 2107 ∧ paperB33EdgeDim = 80 ∧
      paperEnumeratedPerAtomSliceDim = 15 ∧ paperEnumeratedPerAtomSliceDim ≠ 16) := by
  have hnu : 0 < vecNorm u := vecNorm_pos hu
  have hnv : 0 < vecNorm v := vecNorm_pos hv
  have hnw : 0 < vecNorm w := vecNorm_pos hw
  have hnuv : 0 < vecNorm u * vecNorm v := mul_pos hnu hnv
  -- (1a) Cosine similarity in [-1, 1]
  have hcos_abs : |cosineSim u v| ≤ 1 := by
    simp only [cosineSim]
    rw [abs_div, abs_of_pos hnuv, div_le_one hnuv]
    have hcs := cauchy_schwarz_sq u v
    have hsq : |vecDot u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
      rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]; exact hcs
    nlinarith [abs_nonneg (vecDot u v)]
  have hcos_bounds : -1 ≤ cosineSim u v ∧ cosineSim u v ≤ 1 := abs_le.mp hcos_abs
  -- (1b) Attention bias bound
  have hbias_bound : |biasedAttentionScore alpha beta u v - alpha| ≤ beta := by
    simp only [biasedAttentionScore, add_sub_cancel_left, abs_mul, abs_of_nonneg hbeta]
    nlinarith
  -- (1c) Positive scaling invariance of cosine similarity
  have hcos_scale : cosineSim (fun k => lam * u k) (fun k => mu * v k) = cosineSim u v := by
    simp only [cosineSim, vecDot, vecNorm, vecNormSq]
    have hd : ∑ k : Fin d, lam * u k * (mu * v k) = lam * mu * ∑ k : Fin d, u k * v k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsu : ∑ k : Fin d, (lam * u k) ^ 2 = lam ^ 2 * ∑ k : Fin d, (u k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hsv : ∑ k : Fin d, (mu * v k) ^ 2 = mu ^ 2 * ∑ k : Fin d, (v k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hd, hsu, hsv, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam),
      Real.sqrt_mul (sq_nonneg mu), Real.sqrt_sq (le_of_lt hmu)]
    have hne1 : lam ≠ 0 := ne_of_gt hlam
    have hne2 : mu ≠ 0 := ne_of_gt hmu
    have hne3 : Real.sqrt (∑ k : Fin d, u k ^ 2) ≠ 0 := ne_of_gt hnu
    have hne4 : Real.sqrt (∑ k : Fin d, v k ^ 2) ≠ 0 := ne_of_gt hnv
    field_simp [hne1, hne2, hne3, hne4]
  -- (1d) Softmax multiplicative envelope
  have hsoft_env :
      Real.exp (-2 * beta) * softmaxWeight scores j ≤
        softmaxWeight (fun k => scores k + b k) j ∧
      softmaxWeight (fun k => scores k + b k) j ≤
        Real.exp (2 * beta) * softmaxWeight scores j := by
    simp only [softmaxWeight]
    have hZ_pos : 0 < ∑ k : Fin N, Real.exp (scores k) :=
      Finset.sum_pos' (fun k _ => le_of_lt (Real.exp_pos _)) ⟨j, Finset.mem_univ j, Real.exp_pos _⟩
    have hZb_pos : 0 < ∑ k : Fin N, Real.exp (scores k + b k) :=
      Finset.sum_pos' (fun k _ => le_of_lt (Real.exp_pos _)) ⟨j, Finset.mem_univ j, Real.exp_pos _⟩
    have hnum_lo : Real.exp (-beta) * Real.exp (scores j) ≤ Real.exp (scores j + b j) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb j)).1])
    have hnum_hi : Real.exp (scores j + b j) ≤ Real.exp beta * Real.exp (scores j) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb j)).2])
    have hden_lo : Real.exp (-beta) * ∑ k : Fin N, Real.exp (scores k) ≤
        ∑ k : Fin N, Real.exp (scores k + b k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb k)).1])
    have hden_hi : ∑ k : Fin N, Real.exp (scores k + b k) ≤
        Real.exp beta * ∑ k : Fin N, Real.exp (scores k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb k)).2])
    constructor
    · rw [mul_div_assoc', div_le_div_iff₀ hZ_pos hZb_pos]
      have h1 : Real.exp (-2 * beta) * Real.exp (scores j) *
          (∑ k : Fin N, Real.exp (scores k + b k)) ≤
          Real.exp (-2 * beta) * Real.exp (scores j) *
          (Real.exp beta * ∑ k : Fin N, Real.exp (scores k)) :=
        mul_le_mul_of_nonneg_left hden_hi (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      have h2 : Real.exp (-2 * beta) * Real.exp beta = Real.exp (-beta) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-2 * beta) * Real.exp (scores j) *
          (Real.exp beta * ∑ k : Fin N, Real.exp (scores k)) =
          (Real.exp (-beta) * Real.exp (scores j)) * ∑ k : Fin N, Real.exp (scores k) := by
        rw [← h2]; ring
      have h4 : (Real.exp (-beta) * Real.exp (scores j)) * ∑ k : Fin N, Real.exp (scores k) ≤
          Real.exp (scores j + b j) * ∑ k : Fin N, Real.exp (scores k) :=
        mul_le_mul_of_nonneg_right hnum_lo (le_of_lt hZ_pos)
      linarith
    · rw [mul_div_assoc', div_le_div_iff₀ hZb_pos hZ_pos]
      have h1 : Real.exp (scores j + b j) * ∑ k : Fin N, Real.exp (scores k) ≤
          (Real.exp beta * Real.exp (scores j)) * ∑ k : Fin N, Real.exp (scores k) :=
        mul_le_mul_of_nonneg_right hnum_hi (le_of_lt hZ_pos)
      have h2 : Real.exp (2 * beta) * Real.exp (-beta) = Real.exp beta := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : (Real.exp beta * Real.exp (scores j)) * ∑ k : Fin N, Real.exp (scores k) =
          Real.exp (2 * beta) * Real.exp (scores j) *
            (Real.exp (-beta) * ∑ k : Fin N, Real.exp (scores k)) := by
        rw [← h2]; ring
      have h4 : Real.exp (2 * beta) * Real.exp (scores j) *
          (Real.exp (-beta) * ∑ k : Fin N, Real.exp (scores k)) ≤
          Real.exp (2 * beta) * Real.exp (scores j) * ∑ k : Fin N, Real.exp (scores k + b k) :=
        mul_le_mul_of_nonneg_left hden_lo
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      linarith
  -- (1e) Uniform-geometry shift cancellation
  have hsoft_shift : softmaxWeight (fun k => scores k + cShift) j = softmaxWeight scores j := by
    simp only [softmaxWeight]
    have hsum : ∑ k : Fin N, Real.exp (scores k + cShift) =
        Real.exp cShift * ∑ k : Fin N, Real.exp (scores k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Real.exp_add]; ring
    rw [Real.exp_add, hsum]
    have hc_ne : Real.exp cShift ≠ 0 := ne_of_gt (Real.exp_pos cShift)
    calc Real.exp (scores j) * Real.exp cShift / (Real.exp cShift * ∑ k : Fin N, Real.exp (scores k))
        = (Real.exp cShift * Real.exp (scores j)) / (Real.exp cShift * ∑ k : Fin N, Real.exp (scores k)) := by
          ring
      _ = Real.exp (scores j) / ∑ k : Fin N, Real.exp (scores k) := mul_div_mul_left _ _ hc_ne
  -- (2) Curvature edge pseudometric
  have hcurv_pm : 0 ≤ edgeMeanCurvDiff Hi Hj ∧
      edgeMeanCurvDiff Hi Hj = edgeMeanCurvDiff Hj Hi ∧
      edgeMeanCurvDiff Hi Hi = 0 ∧
      edgeMeanCurvDiff Hi Hk ≤ edgeMeanCurvDiff Hi Hj + edgeMeanCurvDiff Hj Hk ∧
      edgeMeanCurvDiff (lam⁻¹ * Hi) (lam⁻¹ * Hj) = lam⁻¹ * edgeMeanCurvDiff Hi Hj := by
    simp only [edgeMeanCurvDiff]
    refine ⟨abs_nonneg _, abs_sub_comm _ _, by simp, abs_sub_le _ _ _, ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
  -- (3) Tight HKS cone range [0, 1]
  have hcone : (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ v k) →
      0 ≤ hksCosineDistance u v ∧ hksCosineDistance u v ≤ 1 := by
    intro hu_nn hv_nn
    simp only [hksCosineDistance]
    have hdot_nn : 0 ≤ vecDot u v := Finset.sum_nonneg fun k _ => mul_nonneg (hu_nn k) (hv_nn k)
    have hcos_nn : 0 ≤ cosineSim u v := div_nonneg hdot_nn (le_of_lt hnuv)
    exact ⟨by linarith [hcos_bounds.2], by linarith⟩
  -- (4) Exact 2-mode positive HKS triangle-inequality counterexample
  have hcounter :
      (∀ k : Fin 2, witnessHKSu k = hksTruncated ![0, Real.log 2] ![1, Real.sqrt 14] (k : ℝ)) ∧
      (∀ k : Fin 2, witnessHKSv k = hksTruncated ![0, Real.log 2] ![Real.sqrt 2, Real.sqrt 2] (k : ℝ)) ∧
      (∀ k : Fin 2, witnessHKSw k = hksTruncated ![0, Real.log 2] ![Real.sqrt 19, Real.sqrt 2] (k : ℝ)) ∧
      hksCosineDistance witnessHKSu witnessHKSv = 1 / 85 ∧
      hksCosineDistance witnessHKSv witnessHKSw = 1 / 145 ∧
      hksCosineDistance witnessHKSu witnessHKSw = 18 / 493 ∧
      hksCosineDistance witnessHKSu witnessHKSv + hksCosineDistance witnessHKSv witnessHKSw <
        hksCosineDistance witnessHKSu witnessHKSw := by
    have hexp_nlog2 : Real.exp (-Real.log 2 * 1) = 1 / 2 := by
      rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hreal_u : ∀ k : Fin 2,
        witnessHKSu k = hksTruncated ![0, Real.log 2] ![1, Real.sqrt 14] (k : ℝ) := by
      intro k; fin_cases k
      · simp only [witnessHKSu, hksTruncated, Fin.sum_univ_two, Fin.isValue,
          Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.exp_zero,
          one_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
        norm_num
      · simp only [witnessHKSu, hksTruncated, Fin.sum_univ_two, Fin.isValue,
          Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul, Real.exp_zero,
          one_mul, hexp_nlog2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
        norm_num
    have hreal_v : ∀ k : Fin 2,
        witnessHKSv k = hksTruncated ![0, Real.log 2] ![Real.sqrt 2, Real.sqrt 2] (k : ℝ) := by
      intro k; fin_cases k
      · simp only [witnessHKSv, hksTruncated, Fin.sum_univ_two, Fin.isValue,
          Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.exp_zero,
          one_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · simp only [witnessHKSv, hksTruncated, Fin.sum_univ_two, Fin.isValue,
          Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul, Real.exp_zero,
          one_mul, hexp_nlog2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
    have hreal_w : ∀ k : Fin 2,
        witnessHKSw k = hksTruncated ![0, Real.log 2] ![Real.sqrt 19, Real.sqrt 2] (k : ℝ) := by
      intro k; fin_cases k
      · simp only [witnessHKSw, hksTruncated, Fin.sum_univ_two, Fin.isValue,
          Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.exp_zero,
          one_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · simp only [witnessHKSw, hksTruncated, Fin.sum_univ_two, Fin.isValue,
          Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul, Real.exp_zero,
          one_mul, hexp_nlog2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
    have hnu_w : vecNorm witnessHKSu = 17 := by
      simp only [vecNorm, vecNormSq, witnessHKSu, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (15 : ℝ) ^ 2 + 8 ^ 2 = 17 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hnv_w : vecNorm witnessHKSv = 5 := by
      simp only [vecNorm, vecNormSq, witnessHKSv, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hnw_w : vecNorm witnessHKSw = 29 := by
      simp only [vecNorm, vecNormSq, witnessHKSw, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (21 : ℝ) ^ 2 + 20 ^ 2 = 29 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hduv : hksCosineDistance witnessHKSu witnessHKSv = 1 / 85 := by
      simp only [hksCosineDistance, cosineSim]
      rw [hnu_w, hnv_w]
      simp only [vecDot, witnessHKSu, witnessHKSv, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hdvw : hksCosineDistance witnessHKSv witnessHKSw = 1 / 145 := by
      simp only [hksCosineDistance, cosineSim]
      rw [hnv_w, hnw_w]
      simp only [vecDot, witnessHKSv, witnessHKSw, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hduw : hksCosineDistance witnessHKSu witnessHKSw = 18 / 493 := by
      simp only [hksCosineDistance, cosineSim]
      rw [hnu_w, hnw_w]
      simp only [vecDot, witnessHKSu, witnessHKSw, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact ⟨hreal_u, hreal_v, hreal_w, hduv, hdvw, hduw, by rw [hduv, hdvw, hduw]; norm_num⟩
  -- (5) Repaired chordal pseudometric & sharp 2-relaxed semimetric inequality
  have hchord_id : ∀ (a b' : Fin d → ℝ), 0 < vecNormSq a → 0 < vecNormSq b' →
      2 * hksCosineDistance a b' = vecNormSq (fun k => a k / vecNorm a - b' k / vecNorm b') := by
    intro a b' ha hb'
    have hna : vecNorm a ≠ 0 := ne_of_gt (vecNorm_pos ha)
    have hnb : vecNorm b' ≠ 0 := ne_of_gt (vecNorm_pos hb')
    have hna2 : (vecNorm a) ^ 2 = vecNormSq a := vecNorm_sq a
    have hnb2 : (vecNorm b') ^ 2 = vecNormSq b' := vecNorm_sq b'
    simp only [hksCosineDistance, cosineSim, vecNormSq, vecDot]
    calc 2 * (1 - (∑ k : Fin d, a k * b' k) / (vecNorm a * vecNorm b'))
        = (∑ k : Fin d, (a k) ^ 2) / (vecNorm a) ^ 2 -
            2 * (∑ k : Fin d, a k * b' k) / (vecNorm a * vecNorm b') +
            (∑ k : Fin d, (b' k) ^ 2) / (vecNorm b') ^ 2 := by
          have h1 : (∑ k : Fin d, (a k) ^ 2) / (vecNorm a) ^ 2 = 1 := by
            rw [hna2]; exact div_self (ne_of_gt ha)
          have h2 : (∑ k : Fin d, (b' k) ^ 2) / (vecNorm b') ^ 2 = 1 := by
            rw [hnb2]; exact div_self (ne_of_gt hb')
          rw [h1, h2]; ring
      _ = ∑ k : Fin d, (a k / vecNorm a - b' k / vecNorm b') ^ 2 := by
          rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp [hna, hnb]
          ring
  have hchord_uv := hchord_id u v hu hv
  have hchord_vw := hchord_id v w hv hw
  have hchord_uw := hchord_id u w hu hw
  have hchord_tri : hksChordalDistance u w ≤ hksChordalDistance u v + hksChordalDistance v w := by
    simp only [hksChordalDistance, hchord_uv, hchord_vw, hchord_uw]
    have hsplit : (fun k => u k / vecNorm u - w k / vecNorm w) =
        (fun k => (u k / vecNorm u - v k / vecNorm v) + (v k / vecNorm v - w k / vecNorm w)) := by
      ext k; ring
    rw [hsplit]
    exact vecNorm_triangle _ _
  have h2relax : hksCosineDistance u w ≤ 2 * (hksCosineDistance u v + hksCosineDistance v w) := by
    have hnn_uv : 0 ≤ 2 * hksCosineDistance u v := by rw [hchord_uv]; exact vecNormSq_nonneg _
    have hnn_vw : 0 ≤ 2 * hksCosineDistance v w := by rw [hchord_vw]; exact vecNormSq_nonneg _
    have hnn_uw : 0 ≤ 2 * hksCosineDistance u w := by rw [hchord_uw]; exact vecNormSq_nonneg _
    have hsq : (hksChordalDistance u w) ^ 2 ≤ (hksChordalDistance u v + hksChordalDistance v w) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hchord_tri 2
    have hcs2 : (hksChordalDistance u v + hksChordalDistance v w) ^ 2 ≤
        2 * ((hksChordalDistance u v) ^ 2 + (hksChordalDistance v w) ^ 2) := by
      nlinarith [sq_nonneg (hksChordalDistance u v - hksChordalDistance v w)]
    have hsq_uv : (hksChordalDistance u v) ^ 2 = 2 * hksCosineDistance u v := Real.sq_sqrt hnn_uv
    have hsq_vw : (hksChordalDistance v w) ^ 2 = 2 * hksCosineDistance v w := Real.sq_sqrt hnn_vw
    have hsq_uw : (hksChordalDistance u w) ^ 2 = 2 * hksCosineDistance u w := Real.sq_sqrt hnn_uw
    linarith
  exact ⟨hcos_bounds, hbias_bound, hcos_scale, hsoft_env, hsoft_shift, hcurv_pm, hcone,
    hcounter, ⟨hchord_uv, hchord_tri, h2relax⟩, ⟨rfl, rfl, rfl, rfl, by decide⟩⟩

/-! ### Solution 6: OLS Surface-Area Residualisation (Audit #5) & Taubin Smoothing Stability -/

/-- Solution 6 (Section 2.3 / Fig. A8 & Section 4.2 / Table A8):
    (1) **OLS Surface-Area Residualisation**: for any `n ≥ 1` and non-constant surface-area vector
        `a`, `r(x; a) = olsAreaResidual x a` has zero sum, exact orthogonality to both centered and
        raw surface area (`⟨r, ã⟩ = ⟨r, a⟩ = 0`), Pythagorean variance reduction
        `‖r‖² + ⟨x̃, ã⟩²/‖ã‖² = ‖x̃‖²`, idempotence `r(r(x; a); a) = r(x; a)`, and annihilates all
        affine size confounders `c₀ + c₁ a`.
    (2) **Audit #5 (Nonlinear Area Leakage for Tree Models)**: for any three strictly distinct
        positive areas `0 < a₁ < a₂ < a₃`, the exact short-time heat-trace channel `16 / a_k`
        (Theorem 4) is never affine in `a_k`; on `a = (1, 2, 4)`, `r(16/a; a) = (12/7, -18/7, 6/7)`
        has three strictly distinct coordinates, showing that linear residualisation preserves a
        bijective encoding of pocket surface area accessible to nonlinear GBT models.
    (3) **Taubin Smoothing Stability (`λ = 1/2, μ = -53/100`)**: exact DC preservation `f(0) = 1`,
        passband cutoff `k_PB = 6/53` with `f(6/53) = 1`, peak `f(3/53) = 10609/10600`, exact
        Nyquist annihilation `f(2) = 0`, uniform stability `0 ≤ f(k) ≤ 10609/10600` on `[0, 2]`,
        and strict high-frequency attenuation `0 ≤ f(k) < 1` on `(6/53, 2]`. -/
theorem solution_ols_area_residualisation_and_taubin_filter
    {n : ℕ} (hn : 0 < n) (x a : Fin n → ℝ) (ha : vecNormSq (centeredVec a) ≠ 0)
    (c0 c1 : ℝ) :
    (∑ k : Fin n, olsAreaResidual x a k = 0) ∧
    (vecDot (olsAreaResidual x a) (centeredVec a) = 0 ∧ vecDot (olsAreaResidual x a) a = 0) ∧
    (vecNormSq (olsAreaResidual x a) +
      (vecDot (centeredVec x) (centeredVec a)) ^ 2 / vecNormSq (centeredVec a) =
      vecNormSq (centeredVec x) ∧
     vecNormSq (olsAreaResidual x a) ≤ vecNormSq (centeredVec x)) ∧
    (olsAreaResidual (olsAreaResidual x a) a = olsAreaResidual x a) ∧
    (olsAreaResidual (fun k => c0 + c1 * a k) a = 0) ∧
    (∀ a1 a2 a3 : ℝ, 0 < a1 → a1 < a2 → a2 < a3 →
      ¬∃ b0 b1 : ℝ, 16 / a1 = b0 + b1 * a1 ∧ 16 / a2 = b0 + b1 * a2 ∧ 16 / a3 = b0 + b1 * a3) ∧
    (let aW : Fin 3 → ℝ := ![1, 2, 4]
     let xW : Fin 3 → ℝ := fun k => 16 / aW k
     let rW := olsAreaResidual xW aW
     rW 0 = 12 / 7 ∧ rW 1 = -18 / 7 ∧ rW 2 = 6 / 7 ∧
     rW 0 ≠ rW 1 ∧ rW 1 ≠ rW 2 ∧ rW 0 ≠ rW 2) ∧
    (taubinTransfer (1 / 2) (-53 / 100) 0 = 1 ∧
     taubinTransfer (1 / 2) (-53 / 100) (6 / 53) = 1 ∧
     taubinTransfer (1 / 2) (-53 / 100) (3 / 53) = 10609 / 10600 ∧
     taubinTransfer (1 / 2) (-53 / 100) 2 = 0 ∧
     (∀ k : ℝ, 0 ≤ k → k ≤ 2 →
       0 ≤ taubinTransfer (1 / 2) (-53 / 100) k ∧
       taubinTransfer (1 / 2) (-53 / 100) k ≤ 10609 / 10600) ∧
     (∀ k : ℝ, 6 / 53 < k → k ≤ 2 →
       0 ≤ taubinTransfer (1 / 2) (-53 / 100) k ∧
       taubinTransfer (1 / 2) (-53 / 100) k < 1)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum_centered : ∀ y : Fin n → ℝ, ∑ k : Fin n, centeredVec y k = 0 := by
    intro y
    simp only [centeredVec, sampleMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR]
    ring
  -- (1a) Zero sum
  have hsum_r : ∑ k : Fin n, olsAreaResidual x a k = 0 := by
    simp only [olsAreaResidual, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_centered]
    ring
  -- (1b) Orthogonality to centered and raw surface area
  have horth_c : vecDot (olsAreaResidual x a) (centeredVec a) = 0 := by
    simp only [olsAreaResidual, vecDot, vecNormSq]
    have hsplit : ∑ k : Fin n,
        (centeredVec x k - vecDot (centeredVec x) (centeredVec a) / vecNormSq (centeredVec a) *
          centeredVec a k) * centeredVec a k =
        vecDot (centeredVec x) (centeredVec a) -
        (vecDot (centeredVec x) (centeredVec a) / vecNormSq (centeredVec a)) *
          vecNormSq (centeredVec a) := by
      simp only [vecDot, vecNormSq]
      calc ∑ k : Fin n,
            (centeredVec x k - (∑ j, centeredVec x j * centeredVec a j) /
              (∑ j, centeredVec a j ^ 2) * centeredVec a k) * centeredVec a k
          = (∑ k : Fin n, centeredVec x k * centeredVec a k) -
            (∑ k : Fin n, ((∑ j, centeredVec x j * centeredVec a j) /
              (∑ j, centeredVec a j ^ 2)) * (centeredVec a k) ^ 2) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by rw [← Finset.mul_sum]
    have h1 : (∑ k : Fin n,
        (centeredVec x k - (∑ j, centeredVec x j * centeredVec a j) /
          (∑ j, centeredVec a j ^ 2) * centeredVec a k) * centeredVec a k) =
        vecDot (centeredVec x) (centeredVec a) -
        (vecDot (centeredVec x) (centeredVec a) / vecNormSq (centeredVec a)) *
          vecNormSq (centeredVec a) := by
      simpa only [vecDot, vecNormSq] using hsplit
    rw [h1, div_mul_cancel₀ _ ha, sub_self]
  have horth_raw : vecDot (olsAreaResidual x a) a = 0 := by
    have hdecomp : vecDot (olsAreaResidual x a) a =
        vecDot (olsAreaResidual x a) (centeredVec a) +
          sampleMean a * ∑ k : Fin n, olsAreaResidual x a k := by
      simp only [vecDot, centeredVec]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdecomp, horth_c, hsum_r, mul_zero, add_zero]
  -- (1c) Pythagorean identity and norm contraction
  have hpyth : vecNormSq (olsAreaResidual x a) +
      (vecDot (centeredVec x) (centeredVec a)) ^ 2 / vecNormSq (centeredVec a) =
      vecNormSq (centeredVec x) := by
    set s := vecDot (centeredVec x) (centeredVec a) / vecNormSq (centeredVec a)
    have hexp : vecNormSq (olsAreaResidual x a) =
        vecNormSq (centeredVec x) - 2 * s * vecDot (centeredVec x) (centeredVec a) +
          s ^ 2 * vecNormSq (centeredVec a) := by
      simp only [olsAreaResidual, vecNormSq, vecDot]
      calc ∑ k : Fin n, (centeredVec x k - s * centeredVec a k) ^ 2
          = ∑ k : Fin n, ((centeredVec x k) ^ 2 - 2 * s * (centeredVec x k * centeredVec a k) +
              s ^ 2 * (centeredVec a k) ^ 2) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin n, (centeredVec x k) ^ 2) -
            (∑ k : Fin n, 2 * s * (centeredVec x k * centeredVec a k)) +
            (∑ k : Fin n, s ^ 2 * (centeredVec a k) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]
    simp only [s]
    field_simp [ha]
    ring
  have hnorm_le : vecNormSq (olsAreaResidual x a) ≤ vecNormSq (centeredVec x) := by
    have hnn : 0 ≤ (vecDot (centeredVec x) (centeredVec a)) ^ 2 / vecNormSq (centeredVec a) :=
      div_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    linarith
  -- (1d) Idempotence
  have hidem : olsAreaResidual (olsAreaResidual x a) a = olsAreaResidual x a := by
    have hcent_r : centeredVec (olsAreaResidual x a) = olsAreaResidual x a := by
      ext k
      simp only [centeredVec, sampleMean, hsum_r, zero_div, sub_zero]
    ext k
    change centeredVec (olsAreaResidual x a) k -
      vecDot (centeredVec (olsAreaResidual x a)) (centeredVec a) /
        vecNormSq (centeredVec a) * centeredVec a k = olsAreaResidual x a k
    rw [hcent_r, horth_c, zero_div, zero_mul, sub_zero]
  -- (1e) Affine annihilation
  have haff : olsAreaResidual (fun k => c0 + c1 * a k) a = 0 := by
    have hcent_aff : centeredVec (fun k => c0 + c1 * a k) = fun k => c1 * centeredVec a k := by
      ext k
      simp only [centeredVec, sampleMean, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hnR]
      ring
    ext k
    simp only [olsAreaResidual, hcent_aff, Pi.zero_apply]
    have hdot : vecDot (fun j => c1 * centeredVec a j) (centeredVec a) =
        c1 * vecNormSq (centeredVec a) := by
      simp only [vecDot, vecNormSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, mul_div_cancel_right₀ _ ha, sub_self]
  -- (2a) General non-collinearity of 16/a on 3 distinct positive areas
  have hnonaff : ∀ a1 a2 a3 : ℝ, 0 < a1 → a1 < a2 → a2 < a3 →
      ¬∃ b0 b1 : ℝ, 16 / a1 = b0 + b1 * a1 ∧ 16 / a2 = b0 + b1 * a2 ∧ 16 / a3 = b0 + b1 * a3 := by
    intro a1 a2 a3 ha1 h12 h23 ⟨b0, b1, e1, e2, e3⟩
    have ha2 : 0 < a2 := by linarith
    have ha3 : 0 < a3 := by linarith
    have hq1 : b1 * a1 ^ 2 + b0 * a1 - 16 = 0 := by
      have := (div_eq_iff (ne_of_gt ha1)).mp e1; linarith
    have hq2 : b1 * a2 ^ 2 + b0 * a2 - 16 = 0 := by
      have := (div_eq_iff (ne_of_gt ha2)).mp e2; linarith
    have hq3 : b1 * a3 ^ 2 + b0 * a3 - 16 = 0 := by
      have := (div_eq_iff (ne_of_gt ha3)).mp e3; linarith
    have hd12 : (a2 - a1) * (b1 * (a1 + a2) + b0) = 0 := by linarith
    have hd23 : (a3 - a2) * (b1 * (a2 + a3) + b0) = 0 := by linarith
    have hlin1 : b1 * (a1 + a2) + b0 = 0 := by
      rcases mul_eq_zero.mp hd12 with h0 | h0
      · linarith
      · exact h0
    have hlin2 : b1 * (a2 + a3) + b0 = 0 := by
      rcases mul_eq_zero.mp hd23 with h0 | h0
      · linarith
      · exact h0
    have hb1 : b1 = 0 := by
      have : b1 * (a3 - a1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · linarith
    have hb0 : b0 = 0 := by rw [hb1, zero_mul, zero_add] at hlin1; exact hlin1
    rw [hb1, hb0] at hq1
    norm_num at hq1
  -- (2b) Concrete injective residual witness on a = (1, 2, 4), x = (16, 8, 4)
  have hwit :
      let aW : Fin 3 → ℝ := ![1, 2, 4]
      let xW : Fin 3 → ℝ := fun k => 16 / aW k
      let rW := olsAreaResidual xW aW
      rW 0 = 12 / 7 ∧ rW 1 = -18 / 7 ∧ rW 2 = 6 / 7 ∧
      rW 0 ≠ rW 1 ∧ rW 1 ≠ rW 2 ∧ rW 0 ≠ rW 2 := by
    dsimp only
    have hr0 : olsAreaResidual (fun k => 16 / (![1, 2, 4] : Fin 3 → ℝ) k) ![1, 2, 4] 0 = 12 / 7 := by
      simp only [olsAreaResidual, centeredVec, sampleMean, vecDot, vecNormSq,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hr1 : olsAreaResidual (fun k => 16 / (![1, 2, 4] : Fin 3 → ℝ) k) ![1, 2, 4] 1 = -18 / 7 := by
      simp only [olsAreaResidual, centeredVec, sampleMean, vecDot, vecNormSq,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hr2 : olsAreaResidual (fun k => 16 / (![1, 2, 4] : Fin 3 → ℝ) k) ![1, 2, 4] 2 = 6 / 7 := by
      simp only [olsAreaResidual, centeredVec, sampleMean, vecDot, vecNormSq,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    exact ⟨hr0, hr1, hr2, by rw [hr0, hr1]; norm_num, by rw [hr1, hr2]; norm_num,
      by rw [hr0, hr2]; norm_num⟩
  -- (3) Taubin passband filter stability (λ = 1/2, μ = -53/100)
  have htaubin :
      taubinTransfer (1 / 2) (-53 / 100) 0 = 1 ∧
      taubinTransfer (1 / 2) (-53 / 100) (6 / 53) = 1 ∧
      taubinTransfer (1 / 2) (-53 / 100) (3 / 53) = 10609 / 10600 ∧
      taubinTransfer (1 / 2) (-53 / 100) 2 = 0 ∧
      (∀ k : ℝ, 0 ≤ k → k ≤ 2 →
        0 ≤ taubinTransfer (1 / 2) (-53 / 100) k ∧
        taubinTransfer (1 / 2) (-53 / 100) k ≤ 10609 / 10600) ∧
      (∀ k : ℝ, 6 / 53 < k → k ≤ 2 →
        0 ≤ taubinTransfer (1 / 2) (-53 / 100) k ∧
        taubinTransfer (1 / 2) (-53 / 100) k < 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [taubinTransfer]; norm_num
    · simp only [taubinTransfer]; norm_num
    · simp only [taubinTransfer]; norm_num
    · simp only [taubinTransfer]; norm_num
    · intro k hk0 hk2
      simp only [taubinTransfer]
      constructor
      · nlinarith
      · have hsq : 0 ≤ (53 * k - 3) ^ 2 := sq_nonneg _
        nlinarith
    · intro k hklo hk2
      simp only [taubinTransfer]
      constructor
      · nlinarith
      · have hfac : (1 - (1 / 2 : ℝ) * k) * (1 - (-53 / 100 : ℝ) * k) - 1 =
            -(k * (53 * k - 6)) / 200 := by ring
        have hpos : 0 < k * (53 * k - 6) := mul_pos (by linarith) (by linarith)
        linarith
  exact ⟨hsum_r, ⟨horth_c, horth_raw⟩, ⟨hpyth, hnorm_le⟩, hidem, haff, hnonaff, hwit, htaubin⟩

end BioProblems.PocketSurfaceDDGBinding
