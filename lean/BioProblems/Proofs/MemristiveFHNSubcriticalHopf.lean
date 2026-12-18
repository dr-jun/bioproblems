import BioProblems.Statements.MemristiveFHNSubcriticalHopf
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for the Memristive FitzHugh-Nagumo Subcritical Hopf & Transcritical Audit

Proves all structural, bifurcation, first Lyapunov coefficient, and published-paper audit
theorems for Fu, Kang & Xie (2018), *Frontiers in Computational Neuroscience* 12:6 (PMC5808182).
-/

namespace BioProblems.MemristiveFHNSubcriticalHopf

/-- Solution 1: Exact equilibrium characterization.
    (v, w, phi) is an equilibrium of Eq. (2) iff w = v / d, phi = (k1 v + phi_ext) / k2,
    and v * (A v^2 + B v + C) = 0. In particular E01 = (0, 0, phi_ext / k2) persists for all phi_ext. -/
theorem solution_equilibrium_factorization (p : MemristiveFHNParams) (v w phi : ℝ) :
    IsEquilibrium p v w phi ↔
      w = v / p.d ∧
      phi = (p.k1 * v + p.phi_ext) / p.k2 ∧
      v * (coeffA p * v ^ 2 + coeffB p * v + coeffC p) = 0 := by
  have heps : p.eps ≠ 0 := ne_of_gt p.h_eps
  have hd : p.d ≠ 0 := ne_of_gt p.h_d
  have hk2 : p.k2 ≠ 0 := ne_of_gt p.h_k2
  constructor
  · rintro ⟨hv, hw, hphi⟩
    have hw_eq : w = v / p.d := by
      simp only [fw] at hw
      have h1 : v - p.d * w = 0 := (mul_eq_zero.mp hw).resolve_left heps
      field_simp [hd]
      linarith
    have hphi_eq : phi = (p.k1 * v + p.phi_ext) / p.k2 := by
      simp only [fphi] at hphi
      field_simp [hk2]
      linarith
    refine ⟨hw_eq, hphi_eq, ?_⟩
    rw [hw_eq, hphi_eq] at hv
    simp only [fv, coeffA, coeffB, coeffC] at hv ⊢
    have hEq : v * ((3 * p.k * p.k1 ^ 2 * p.beta / p.k2 ^ 2 - 1) * v ^ 2 +
        (6 * p.k * p.k1 * p.beta * p.phi_ext / p.k2 ^ 2 + 1 + p.a) * v +
        (3 * p.k * p.beta * p.phi_ext ^ 2 / p.k2 ^ 2 - p.a - 1 / p.d + p.k * p.alpha)) =
      v * (v - p.a) * (1 - v) - v / p.d +
        p.k * (p.alpha + 3 * p.beta * ((p.k1 * v + p.phi_ext) / p.k2) ^ 2) * v := by
      field_simp [hd, hk2]
      ring
    linarith
  · rintro ⟨hw_eq, hphi_eq, hpoly⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hw_eq, hphi_eq]
      simp only [fv, coeffA, coeffB, coeffC] at hpoly ⊢
      have hEq : v * (v - p.a) * (1 - v) - v / p.d +
          p.k * (p.alpha + 3 * p.beta * ((p.k1 * v + p.phi_ext) / p.k2) ^ 2) * v =
        v * ((3 * p.k * p.k1 ^ 2 * p.beta / p.k2 ^ 2 - 1) * v ^ 2 +
          (6 * p.k * p.k1 * p.beta * p.phi_ext / p.k2 ^ 2 + 1 + p.a) * v +
          (3 * p.k * p.beta * p.phi_ext ^ 2 / p.k2 ^ 2 - p.a - 1 / p.d + p.k * p.alpha)) := by
        field_simp [hd, hk2]
        ring
      linarith
    · simp only [fw, hw_eq]
      field_simp [hd]
      ring
    · simp only [fphi, hphi_eq]
      field_simp [hk2]
      ring

/-- E01 = (0, 0, phi_ext / k2) is an equilibrium for every external flux bias phi_ext. -/
theorem solution_E01_always_equilibrium (p : MemristiveFHNParams) :
    IsEquilibrium p 0 0 (p.phi_ext / p.k2) := by
  rw [solution_equilibrium_factorization]
  exact ⟨by ring, by ring, by ring⟩

/-- Solution 2: Exact 3x3 characteristic polynomial factorization at E01 and determinant identity. -/
theorem solution_charPoly_E01_factorization (p : MemristiveFHNParams) (lam : ℝ) :
    Matrix.det (charMatrixE01 p lam) =
      (lam + p.k2) * ((lam - A1Val p) * (lam + p.eps * p.d) + p.eps) := by
  simp [charMatrixE01, jacobian, A1Val, Matrix.det_fin_three]
  ring

/-- Exact identity relating det(-J(E01)) directly to the equilibrium constant term C(phi_ext). -/
theorem solution_det_neg_J_E01 (p : MemristiveFHNParams) :
    Matrix.det (charMatrixE01 p 0) = -p.eps * p.d * p.k2 * coeffC p := by
  rw [solution_charPoly_E01_factorization]
  have hd : p.d ≠ 0 := ne_of_gt p.h_d
  have hk2 : p.k2 ≠ 0 := ne_of_gt p.h_k2
  simp only [A1Val, coeffC]
  field_simp [hd, hk2]
  ring

/-- Solution 3: Exact Hopf bifurcation condition at E01, Hurwitz stability window, and paper values. -/
theorem solution_hopf_E01_iff (p : MemristiveFHNParams) :
    A1Val p = p.eps * p.d ↔
      p.phi_ext ^ 2 = (p.eps * p.d + p.a - p.k * p.alpha) * p.k2 ^ 2 / (3 * p.k * p.beta) := by
  have hk : p.k ≠ 0 := ne_of_gt p.h_k
  have hb : p.beta ≠ 0 := ne_of_gt p.h_beta
  have hk2 : p.k2 ≠ 0 := ne_of_gt p.h_k2
  have hden : 3 * p.k * p.beta ≠ 0 := by positivity
  simp only [A1Val]
  constructor
  · intro h
    field_simp [hk2, hden] at h ⊢
    linarith
  · intro h
    field_simp [hk2, hden] at h ⊢
    linarith

/-- Hurwitz stability of E01: the quadratic factor (lam - A1)(lam + eps d) + eps has
    positive trace (eps d - A1 > 0) and positive constant term (eps (1 - d A1) > 0)
    iff A1 < eps d and A1 < 1 / d. -/
theorem solution_E01_hurwitz_window (p : MemristiveFHNParams) :
    (p.eps * p.d - A1Val p > 0 ∧ p.eps * (1 - p.d * A1Val p) > 0) ↔
      (A1Val p < p.eps * p.d ∧ A1Val p < 1 / p.d) := by
  have heps : 0 < p.eps := p.h_eps
  have hd : 0 < p.d := p.h_d
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have h3 : 1 - p.d * A1Val p > 0 := by nlinarith
    rw [lt_div_iff₀ hd]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [lt_div_iff₀ hd] at h2
    have h3 : 0 < 1 - p.d * A1Val p := by linarith
    exact mul_pos heps h3

/-- At paper parameters, E01 is strictly Hurwitz stable iff phi_ext^2 < 567/100 = ((9/10) sqrt 7)^2,
    with Hopf points A, B at phi_ext = ± (9/10) sqrt 7 and exact rational frequency omega = 7/50. -/
theorem solution_paper_E01_stability_and_hopf (phi_ext : ℝ) :
    let p := paperParams phi_ext
    (A1Val p < p.eps * p.d ∧ A1Val p < 1 / p.d ↔ phi_ext ^ 2 < 567 / 100) ∧
    (A1Val p = p.eps * p.d ↔ phi_ext = (9 / 10 : ℝ) * Real.sqrt 7 ∨
                              phi_ext = -(9 / 10 : ℝ) * Real.sqrt 7) ∧
    (p.eps * (1 - p.eps * p.d ^ 2) = (7 / 50 : ℝ) ^ 2) := by
  dsimp only
  have hA1 : A1Val (paperParams phi_ext) = -2 / 5 + (2 / 27 : ℝ) * phi_ext ^ 2 := by
    simp only [A1Val, paperParams]
    ring
  have hsq : ((9 / 10 : ℝ) * Real.sqrt 7) ^ 2 = 567 / 100 := by
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h7]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hA1]
    simp only [paperParams]
    constructor
    · rintro ⟨h1, _⟩
      linarith
    · intro h
      constructor <;> linarith
  · rw [hA1]
    simp only [paperParams]
    constructor
    · intro h
      have hsq2 : phi_ext ^ 2 = ((9 / 10 : ℝ) * Real.sqrt 7) ^ 2 := by
        rw [hsq]; linarith
      simpa [neg_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
    · rintro (rfl | rfl)
      · rw [hsq]; norm_num
      · have hneg : (-(9 / 10 : ℝ) * Real.sqrt 7) ^ 2 = ((9 / 10 : ℝ) * Real.sqrt 7) ^ 2 := by ring
        rw [hneg, hsq]; norm_num
  · simp only [paperParams]
    norm_num

/-- Non-zero Hopf transversality: d(A1)/d(phi_ext) = 6 k beta phi_ext / k2^2 is strictly positive
    at B (phi_ext > 0) and strictly negative at A (phi_ext < 0). -/
theorem solution_hopf_transversality (p : MemristiveFHNParams) :
    HasDerivAt (fun x : ℝ => -p.a + p.k * (p.alpha + 3 * p.beta * (x / p.k2) ^ 2))
      (6 * p.k * p.beta * p.phi_ext / p.k2 ^ 2) p.phi_ext := by
  have hk2 : p.k2 ≠ 0 := ne_of_gt p.h_k2
  have h1 : HasDerivAt (fun x : ℝ => x / p.k2) (1 / p.k2) p.phi_ext :=
    (hasDerivAt_id p.phi_ext).div_const p.k2
  have h2 : HasDerivAt (fun x : ℝ => (x / p.k2) ^ 2)
      (2 * (p.phi_ext / p.k2) ^ (2 - 1) * (1 / p.k2)) p.phi_ext :=
    h1.pow 2
  have h3 : HasDerivAt (fun x : ℝ => 3 * p.beta * (x / p.k2) ^ 2)
      ((3 * p.beta) * (2 * (p.phi_ext / p.k2) ^ (2 - 1) * (1 / p.k2))) p.phi_ext :=
    h2.const_mul (3 * p.beta)
  have h4 : HasDerivAt (fun x : ℝ => p.alpha + 3 * p.beta * (x / p.k2) ^ 2)
      ((3 * p.beta) * (2 * (p.phi_ext / p.k2) ^ (2 - 1) * (1 / p.k2))) p.phi_ext :=
    h3.const_add p.alpha
  have h5 : HasDerivAt (fun x : ℝ => p.k * (p.alpha + 3 * p.beta * (x / p.k2) ^ 2))
      (p.k * ((3 * p.beta) * (2 * (p.phi_ext / p.k2) ^ (2 - 1) * (1 / p.k2)))) p.phi_ext :=
    h4.const_mul p.k
  have h6 : HasDerivAt (fun x : ℝ => -p.a + p.k * (p.alpha + 3 * p.beta * (x / p.k2) ^ 2))
      (p.k * ((3 * p.beta) * (2 * (p.phi_ext / p.k2) ^ (2 - 1) * (1 / p.k2)))) p.phi_ext :=
    h5.const_add (-p.a)
  convert h6 using 1
  simp only [Nat.reduceSub, pow_one]
  field_simp [hk2]
  ring

/-- Helper: non-vanishing of k2 + i*omega in C when k2 > 0. -/
private lemma denom_k2_add_I_omega_ne_zero {k2 omega : ℝ} (hk2 : 0 < k2) :
    ((k2 : ℂ) + Complex.I * (omega : ℂ)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private lemma denom_k2_sub_I_omega_ne_zero {k2 omega : ℝ} (hk2 : 0 < k2) :
    ((k2 : ℂ) - Complex.I * (omega : ℂ)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private lemma denom_k2_add_2I_omega_ne_zero {k2 omega : ℝ} (hk2 : 0 < k2) :
    ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

/-- Solution 4a: Exact 3D Kuznetsov eigenbasis and linear-system verification for the
    first Lyapunov coefficient l1 at E01.
    Proves that:
      (1) A * q = i * omega * q,
      (2) A^T * p = -i * omega * p,
      (3) <p, q> = 1,
      (4) explicit vectors u0, u2 solve A * u0 = B(q, qbar) and (2 i omega I - A) * u2 = B(q, q),
      (5) Re(<p, C(q,q,qbar)> - 2 <p, B(q, u0)> + <p, B(qbar, u2)>) / (2 omega) = firstLyapunovE01. -/
theorem solution_kuznetsov_first_lyapunov_exact
    (omega mu k1 k2 c2 m q3 : ℝ) (h_om : 0 < omega) (h_k2 : 0 < k2) :
    let A := hopfLinC omega mu k1 k2
    let q := rightEigQ omega mu k1 k2
    let p := leftEigP omega mu
    let qbar : Fin 3 → ℂ := fun i => star (q i)
    let b0 : ℂ := (bilinearB c2 m q qbar) 0
    let b2 : ℂ := (bilinearB c2 m q q) 0
    let u0 : Fin 3 → ℂ :=
      ![-((mu : ℂ) * b0) / ((omega ^ 2 : ℝ) : ℂ),
        -(((omega ^ 2 + mu ^ 2 : ℝ) : ℂ) * b0) / ((omega ^ 2 : ℝ) : ℂ),
        -((k1 : ℂ) * (mu : ℂ) * b0) / ((k2 : ℂ) * ((omega ^ 2 : ℝ) : ℂ))]
    let u2 : Fin 3 → ℂ :=
      ![-((2 * Complex.I * (omega : ℂ) + (mu : ℂ)) * b2) / (3 * ((omega ^ 2 : ℝ) : ℂ)),
        -(((omega ^ 2 + mu ^ 2 : ℝ) : ℂ) * b2) / (3 * ((omega ^ 2 : ℝ) : ℂ)),
        -((k1 : ℂ) * (2 * Complex.I * (omega : ℂ) + (mu : ℂ)) * b2) /
          (3 * ((omega ^ 2 : ℝ) : ℂ) * ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)))]
    (A.mulVec q = fun i => (Complex.I * (omega : ℂ)) * q i) ∧
    (A.transpose.mulVec p = fun i => -(Complex.I * (omega : ℂ)) * p i) ∧
    (hermInner p q = 1) ∧
    (A.mulVec u0 = bilinearB c2 m q qbar) ∧
    (((Matrix.scalar (Fin 3) (2 * Complex.I * (omega : ℂ)) - A).mulVec u2) = bilinearB c2 m q q) ∧
    ((hermInner p (trilinearC q3 q q qbar)
        - 2 * hermInner p (bilinearB c2 m q u0)
        + hermInner p (bilinearB c2 m qbar u2)).re / (2 * omega)
      = firstLyapunovE01 omega mu k1 k2 c2 m q3) := by
  have homC : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h_om)
  have hk2C : (k2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h_k2)
  have hd1 : ((k2 : ℂ) + Complex.I * (omega : ℂ)) ≠ 0 := denom_k2_add_I_omega_ne_zero h_k2
  have hd1' : ((k2 : ℂ) - Complex.I * (omega : ℂ)) ≠ 0 := denom_k2_sub_I_omega_ne_zero h_k2
  have hd2 : ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)) ≠ 0 := denom_k2_add_2I_omega_ne_zero h_k2
  have hsq_pos : 0 < k2 ^ 2 + omega ^ 2 := by positivity
  have hsq2_pos : 0 < k2 ^ 2 + 4 * omega ^ 2 := by positivity
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [hopfLinC, rightEigQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [hopfLinC, rightEigQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring_nf
      simp
    · simp [hopfLinC, rightEigQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hd1]
      ring
  · ext i
    fin_cases i
    · simp [hopfLinC, leftEigP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC]
      ring_nf
      simp
    · simp [hopfLinC, leftEigP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC]
      ring_nf
      simp
    · simp [hopfLinC, leftEigP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [hermInner, leftEigP, rightEigQ]
    field_simp [homC]
    ring_nf
    simp
    ring
  · ext i
    fin_cases i
    · simp [hopfLinC, bilinearB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC]
      ring
    · simp [hopfLinC, bilinearB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC]
      ring
    · simp [hopfLinC, bilinearB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC, hk2C]
      ring
  · ext i
    fin_cases i
    · simp [hopfLinC, bilinearB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC]
      ring_nf
      simp
      ring
    · simp [hopfLinC, bilinearB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC]
      ring
    · simp [hopfLinC, bilinearB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [homC, hd2]
      ring
  · -- Compute exact real part of the Kuznetsov cubic combination by explicit rationalization
    have hq0 : (rightEigQ omega mu k1 k2) 0 = 1 := rfl
    have hq2 : (rightEigQ omega mu k1 k2) 2 =
        (k1 : ℂ) * ((k2 : ℂ) - Complex.I * (omega : ℂ)) / (((k2 ^ 2 + omega ^ 2 : ℝ) : ℂ)) := by
      change (k1 : ℂ) / ((k2 : ℂ) + Complex.I * (omega : ℂ)) = _
      have hden_ne : (((k2 ^ 2 + omega ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hsq_pos)
      field_simp [hd1, hden_ne]
      push_cast
      ring_nf
      simp
    have hq2_star : star ((rightEigQ omega mu k1 k2) 2) =
        (k1 : ℂ) * ((k2 : ℂ) + Complex.I * (omega : ℂ)) / (((k2 ^ 2 + omega ^ 2 : ℝ) : ℂ)) := by
      rw [hq2]
      simp [Complex.conj_ofReal]
    have hdiv_repl : ∀ z : ℂ,
        z / (3 * ((omega ^ 2 : ℝ) : ℂ) * ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ))) =
        z * ((k2 : ℂ) - 2 * Complex.I * (omega : ℂ)) /
          (3 * ((omega ^ 2 : ℝ) : ℂ) * (((k2 ^ 2 + 4 * omega ^ 2 : ℝ) : ℂ))) := by
      intro z
      have hden_ne : (((k2 ^ 2 + 4 * omega ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)
      have hprod : ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)) * ((k2 : ℂ) - 2 * Complex.I * (omega : ℂ)) =
          (((k2 ^ 2 + 4 * omega ^ 2 : ℝ) : ℂ)) := by
        push_cast
        ring_nf
        simp
      have hom2_ne : (((omega ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos h_om))
      have hdL : 3 * ((omega ^ 2 : ℝ) : ℂ) * ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hom2_ne) hd2
      have hdR : 3 * ((omega ^ 2 : ℝ) : ℂ) * (((k2 ^ 2 + 4 * omega ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hom2_ne) hden_ne
      rw [div_eq_div_iff hdL hdR]
      rw [← hprod]
      ring
    have hp0 : star ((leftEigP omega mu) 0) =
        ((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ)) := by
      change star (((omega : ℂ) + Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) = _
      simp [Complex.conj_ofReal]
      ring
    have hherm : ∀ z : ℂ, hermInner (leftEigP omega mu) ![z, 0, 0] =
        (((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) * z := by
      intro z
      change star ((leftEigP omega mu) 0) * z + star ((leftEigP omega mu) 1) * 0 +
        star ((leftEigP omega mu) 2) * 0 = _
      rw [hp0]
      ring
    -- Evaluate each term cleanly via coordinate projections
    set q2 : ℂ := (k1 : ℂ) * ((k2 : ℂ) - Complex.I * (omega : ℂ)) / (((k2 ^ 2 + omega ^ 2 : ℝ) : ℂ))
    set q2s : ℂ := (k1 : ℂ) * ((k2 : ℂ) + Complex.I * (omega : ℂ)) / (((k2 ^ 2 + omega ^ 2 : ℝ) : ℂ))
    have hb0_eq : (bilinearB c2 m (rightEigQ omega mu k1 k2)
        (fun i => star (rightEigQ omega mu k1 k2 i))) 0 =
        2 * (c2 : ℂ) + (m : ℂ) * (q2s + q2) := by
      change 2 * (c2 : ℂ) * (rightEigQ omega mu k1 k2 0) * star (rightEigQ omega mu k1 k2 0) +
        (m : ℂ) * (rightEigQ omega mu k1 k2 0 * star (rightEigQ omega mu k1 k2 2) +
          rightEigQ omega mu k1 k2 2 * star (rightEigQ omega mu k1 k2 0)) = _
      rw [hq2_star, hq0, hq2]
      simp only [star_one, one_mul, mul_one]
    have hb2_eq : (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2)) 0 =
        2 * (c2 : ℂ) + 2 * (m : ℂ) * q2 := by
      change 2 * (c2 : ℂ) * (rightEigQ omega mu k1 k2 0) * (rightEigQ omega mu k1 k2 0) +
        (m : ℂ) * (rightEigQ omega mu k1 k2 0 * rightEigQ omega mu k1 k2 2 +
          rightEigQ omega mu k1 k2 2 * rightEigQ omega mu k1 k2 0) = _
      rw [hq0, hq2]
      ring
    have htril : hermInner (leftEigP omega mu)
        (trilinearC q3 (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2)
          (fun i => star (rightEigQ omega mu k1 k2 i))) =
        (((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) *
          (-6 + 2 * (q3 : ℂ) * (q2 * q2s + q2 * q2s + q2 * q2)) := by
      rw [trilinearC, hherm, hq2_star, hq0, hq2]
      simp only [star_one, one_mul, mul_one]
    have hbil0 : hermInner (leftEigP omega mu)
        (bilinearB c2 m (rightEigQ omega mu k1 k2)
          ![-((mu : ℂ) * (bilinearB c2 m (rightEigQ omega mu k1 k2)
                (fun i => star (rightEigQ omega mu k1 k2 i)) 0)) / ((omega ^ 2 : ℝ) : ℂ),
            -(((omega ^ 2 + mu ^ 2 : ℝ) : ℂ) * (bilinearB c2 m (rightEigQ omega mu k1 k2)
                (fun i => star (rightEigQ omega mu k1 k2 i)) 0)) / ((omega ^ 2 : ℝ) : ℂ),
            -((k1 : ℂ) * (mu : ℂ) * (bilinearB c2 m (rightEigQ omega mu k1 k2)
                (fun i => star (rightEigQ omega mu k1 k2 i)) 0)) /
              ((k2 : ℂ) * ((omega ^ 2 : ℝ) : ℂ))]) =
        (((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) *
          ((2 * (c2 : ℂ) * (-(mu : ℂ) / ((omega ^ 2 : ℝ) : ℂ)) +
            (m : ℂ) * (-((k1 : ℂ) * (mu : ℂ)) / ((k2 : ℂ) * ((omega ^ 2 : ℝ) : ℂ)) +
              q2 * (-(mu : ℂ) / ((omega ^ 2 : ℝ) : ℂ)))) *
            (2 * (c2 : ℂ) + (m : ℂ) * (q2s + q2))) := by
      rw [bilinearB, hherm]
      change (((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) *
        (2 * (c2 : ℂ) * rightEigQ omega mu k1 k2 0 *
            (-((mu : ℂ) * (bilinearB c2 m (rightEigQ omega mu k1 k2)
                (fun i => star (rightEigQ omega mu k1 k2 i)) 0)) / ((omega ^ 2 : ℝ) : ℂ)) +
          (m : ℂ) * (rightEigQ omega mu k1 k2 0 *
            (-((k1 : ℂ) * (mu : ℂ) * (bilinearB c2 m (rightEigQ omega mu k1 k2)
                (fun i => star (rightEigQ omega mu k1 k2 i)) 0)) /
              ((k2 : ℂ) * ((omega ^ 2 : ℝ) : ℂ))) +
            rightEigQ omega mu k1 k2 2 *
            (-((mu : ℂ) * (bilinearB c2 m (rightEigQ omega mu k1 k2)
                (fun i => star (rightEigQ omega mu k1 k2 i)) 0)) / ((omega ^ 2 : ℝ) : ℂ)))) = _
      rw [hb0_eq, hq0, hq2]
      ring
    have hbil2 : hermInner (leftEigP omega mu)
        (bilinearB c2 m (fun i => star (rightEigQ omega mu k1 k2 i))
          ![-((2 * Complex.I * (omega : ℂ) + (mu : ℂ)) *
                (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2) 0)) /
              (3 * ((omega ^ 2 : ℝ) : ℂ)),
            -(((omega ^ 2 + mu ^ 2 : ℝ) : ℂ) *
                (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2) 0)) /
              (3 * ((omega ^ 2 : ℝ) : ℂ)),
            -((k1 : ℂ) * (2 * Complex.I * (omega : ℂ) + (mu : ℂ)) *
                (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2) 0)) /
              (3 * ((omega ^ 2 : ℝ) : ℂ) * ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)))]) =
        (((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) *
          ((2 * (c2 : ℂ) * (-(2 * Complex.I * (omega : ℂ) + (mu : ℂ)) / (3 * ((omega ^ 2 : ℝ) : ℂ))) +
            (m : ℂ) * (-((k1 : ℂ) * (2 * Complex.I * (omega : ℂ) + (mu : ℂ))) *
                ((k2 : ℂ) - 2 * Complex.I * (omega : ℂ)) /
                (3 * ((omega ^ 2 : ℝ) : ℂ) * (((k2 ^ 2 + 4 * omega ^ 2 : ℝ) : ℂ))) +
              q2s * (-(2 * Complex.I * (omega : ℂ) + (mu : ℂ)) / (3 * ((omega ^ 2 : ℝ) : ℂ))))) *
            (2 * (c2 : ℂ) + 2 * (m : ℂ) * q2)) := by
      rw [bilinearB, hherm]
      change (((omega : ℂ) - Complex.I * (mu : ℂ)) / (2 * (omega : ℂ))) *
        (2 * (c2 : ℂ) * star (rightEigQ omega mu k1 k2 0) *
            (-((2 * Complex.I * (omega : ℂ) + (mu : ℂ)) *
                (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2) 0)) /
              (3 * ((omega ^ 2 : ℝ) : ℂ))) +
          (m : ℂ) * (star (rightEigQ omega mu k1 k2 0) *
            (-((k1 : ℂ) * (2 * Complex.I * (omega : ℂ) + (mu : ℂ)) *
                (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2) 0)) /
              (3 * ((omega ^ 2 : ℝ) : ℂ) * ((k2 : ℂ) + 2 * Complex.I * (omega : ℂ)))) +
            star (rightEigQ omega mu k1 k2 2) *
            (-((2 * Complex.I * (omega : ℂ) + (mu : ℂ)) *
                (bilinearB c2 m (rightEigQ omega mu k1 k2) (rightEigQ omega mu k1 k2) 0)) /
              (3 * ((omega ^ 2 : ℝ) : ℂ))))) = _
      rw [hq2_star, hb2_eq, hq0, hdiv_repl]
      simp only [star_one, one_mul, mul_one]
      ring
    rw [htril, hbil0, hbil2]
    simp only [q2, q2s, firstLyapunovE01,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.div_ofReal_im,
      ← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
    have h_om_ne : omega ≠ 0 := ne_of_gt h_om
    have h_k2_ne : k2 ≠ 0 := ne_of_gt h_k2
    have hsq_ne : k2 ^ 2 + omega ^ 2 ≠ 0 := ne_of_gt hsq_pos
    have hsq2_ne : k2 ^ 2 + 4 * omega ^ 2 ≠ 0 := ne_of_gt hsq2_pos
    field_simp [h_om_ne, h_k2_ne, hsq_ne, hsq2_ne]
    ring

/-- Uncoupled classical FHN limit (k1 = 0): l1 collapses cleanly to (2 c2^2 mu - 3 omega^2) / (2 omega^3). -/
theorem solution_first_lyapunov_uncoupled_limit (omega mu k2 c2 m q3 : ℝ)
    (h_om : 0 < omega) (h_k2 : 0 < k2) :
    firstLyapunovE01 omega mu 0 k2 c2 m q3 = (2 * c2 ^ 2 * mu - 3 * omega ^ 2) / (2 * omega ^ 3) := by
  have h_om_ne : omega ≠ 0 := ne_of_gt h_om
  have h_k2_ne : k2 ≠ 0 := ne_of_gt h_k2
  have hsq_ne : k2 ^ 2 + omega ^ 2 ≠ 0 := by positivity
  have hsq2_ne : k2 ^ 2 + 4 * omega ^ 2 ≠ 0 := by positivity
  simp only [firstLyapunovE01]
  field_simp [h_om_ne, h_k2_ne, hsq_ne, hsq2_ne]
  ring

/-- Solution 4b: Exact evaluation, subcriticality (l1 > 0), and strict hysteresis asymmetry
    at BOTH Hopf points A (phi0 = -sqrt 7) and B (phi0 = +sqrt 7) for Fu et al. (2018) parameters. -/
theorem solution_paper_subcritical_and_asymmetric :
    let l1A := firstLyapunovE01 (7 / 50) (1 / 50) (1 / 2) (9 / 10) (3 / 2)
      (-(3 / 25 : ℝ) * Real.sqrt 7) (3 / 50)
    let l1B := firstLyapunovE01 (7 / 50) (1 / 50) (1 / 2) (9 / 10) (3 / 2)
      ((3 / 25 : ℝ) * Real.sqrt 7) (3 / 50)
    l1A = 19272822129075 / 3276877321228 - 564915500 * Real.sqrt 7 / 789989711 ∧
    l1B = 19272822129075 / 3276877321228 + 564915500 * Real.sqrt 7 / 789989711 ∧
    39 / 10 < l1A ∧
    77 / 10 < l1B ∧
    37 / 10 < l1B - l1A := by
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsqrt7_lo : (264 / 100 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt7_hi : Real.sqrt 7 < (265 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hl1A : firstLyapunovE01 (7 / 50) (1 / 50) (1 / 2) (9 / 10) (3 / 2)
      (-(3 / 25 : ℝ) * Real.sqrt 7) (3 / 50) =
      19272822129075 / 3276877321228 - 564915500 * Real.sqrt 7 / 789989711 := by
    simp only [firstLyapunovE01]
    ring_nf
    rw [h7]
    ring
  have hl1B : firstLyapunovE01 (7 / 50) (1 / 50) (1 / 2) (9 / 10) (3 / 2)
      ((3 / 25 : ℝ) * Real.sqrt 7) (3 / 50) =
      19272822129075 / 3276877321228 + 564915500 * Real.sqrt 7 / 789989711 := by
    simp only [firstLyapunovE01]
    ring_nf
    rw [h7]
    ring
  dsimp only
  rw [hl1A, hl1B]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> nlinarith

/-- Solution 5 (Published-Paper Audit): Points G and H (phi_ext = ± (3/10) sqrt 210 ≈ ± 4.3474)
    are TRANSCRITICAL bifurcations of E01 and E02, NOT "saddle-knot" (saddle-node) bifurcations.
    Proves:
      (1) C(phi_ext) = 0 iff phi_ext = ± (3/10) sqrt 210;
      (2) E01 persists for all phi_ext while det(-J(E01)) = -(9/500) C(phi_ext) crosses zero transversely;
      (3) At G and H, charPoly(E01) = (lam + 9/10) * lam * (lam - 49/50) (simple zero eigenvalue);
      (4) At G and H, the non-trivial quadratic factors as v * (A v + B) = 0 with B ≠ 0,
          so exactly one branch crosses E01 at v = 0 while the third equilibrium stays away from 0. -/
theorem solution_audit_G_H_transcritical (phi_ext : ℝ) :
    let p := paperParams phi_ext
    (coeffC p = 0 ↔ phi_ext = (3 / 10 : ℝ) * Real.sqrt 210 ∨
                     phi_ext = -(3 / 10 : ℝ) * Real.sqrt 210) ∧
    (Matrix.det (charMatrixE01 p 0) = -(9 / 500 : ℝ) * coeffC p) ∧
    (HasDerivAt (fun x : ℝ => coeffC (paperParams x)) ((4 / 27 : ℝ) * phi_ext) phi_ext) ∧
    (coeffC p = 0 →
      (∀ lam : ℝ, Matrix.det (charMatrixE01 p lam) = (lam + 9 / 10) * lam * (lam - 49 / 50)) ∧
      coeffB p ≠ 0) := by
  dsimp only
  have hC : coeffC (paperParams phi_ext) = (2 / 27 : ℝ) * phi_ext ^ 2 - 7 / 5 := by
    simp only [coeffC, paperParams]; ring
  have hB : coeffB (paperParams phi_ext) = (2 / 27 : ℝ) * phi_ext + 3 / 2 := by
    simp only [coeffB, paperParams]; ring
  have hsq210 : ((3 / 10 : ℝ) * Real.sqrt 210) ^ 2 = 189 / 10 := by
    have h210 : Real.sqrt 210 ^ 2 = 210 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h210]; norm_num
  have hsqrt210_hi : Real.sqrt 210 < 15 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC]
    constructor
    · intro h
      have hsq : phi_ext ^ 2 = ((3 / 10 : ℝ) * Real.sqrt 210) ^ 2 := by
        rw [hsq210]; linarith
      simpa [neg_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · rintro (rfl | rfl)
      · rw [hsq210]; norm_num
      · have hneg : (-(3 / 10 : ℝ) * Real.sqrt 210) ^ 2 = ((3 / 10 : ℝ) * Real.sqrt 210) ^ 2 := by ring
        rw [hneg, hsq210]; norm_num
  · rw [solution_det_neg_J_E01]
    simp only [paperParams]
    ring
  · have hfn : (fun x : ℝ => coeffC (paperParams x)) =
        (fun x : ℝ => (2 / 27 : ℝ) * x ^ 2 - 7 / 5) := by
      funext x; simp only [coeffC, paperParams]; ring
    rw [hfn]
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * phi_ext) phi_ext := by
      simpa using hasDerivAt_pow 2 phi_ext
    have hd : HasDerivAt (fun x : ℝ => (2 / 27 : ℝ) * x ^ 2 - 7 / 5)
        ((2 / 27 : ℝ) * (2 * phi_ext)) phi_ext :=
      (h1.const_mul (2 / 27 : ℝ)).sub_const (7 / 5 : ℝ)
    convert hd using 1
    ring
  · intro hC0
    have hA1 : A1Val (paperParams phi_ext) = 1 := by
      have hrel : A1Val (paperParams phi_ext) = coeffC (paperParams phi_ext) + 1 := by
        simp only [A1Val, coeffC, paperParams]; ring
      linarith
    refine ⟨?_, ?_⟩
    · intro lam
      rw [solution_charPoly_E01_factorization, hA1]
      simp only [paperParams]
      ring
    · rw [hC] at hC0
      have hsq : phi_ext ^ 2 = ((3 / 10 : ℝ) * Real.sqrt 210) ^ 2 := by
        rw [hsq210]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · rw [hB]
        have hpos : 0 < Real.sqrt 210 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      · rw [hB]
        linarith

/-- Solution 6: True saddle-node (fold) bifurcations where E02 and E03 coalesce (Delta = 0)
    occur at the asymmetric exact thresholds phi_ext = -3/8 ± sqrt(17755)/40 (≈ -3.7062, +2.9562),
    strictly distinct from G and H (± 3 sqrt 210 / 10 ≈ ± 4.3474). -/
theorem solution_true_saddle_node_asymmetric (phi_ext : ℝ) :
    let p := paperParams phi_ext
    (quadDisc p = 0 ↔
      phi_ext = -3 / 8 + Real.sqrt 17755 / 40 ∨
      phi_ext = -3 / 8 - Real.sqrt 17755 / 40) ∧
    (quadDisc p = 0 → coeffC p ≠ 0) := by
  dsimp only
  have hD : quadDisc (paperParams phi_ext) =
      (8 / 27 : ℝ) * (phi_ext + 3 / 8) ^ 2 - 3551 / 1080 := by
    simp only [quadDisc, coeffA, coeffB, coeffC, paperParams]
    ring
  have hsq17755 : (Real.sqrt 17755 / 40 : ℝ) ^ 2 = 17755 / 1600 := by
    have h1 : Real.sqrt 17755 ^ 2 = 17755 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h1]; norm_num
  have hiff : quadDisc (paperParams phi_ext) = 0 ↔
      phi_ext = -3 / 8 + Real.sqrt 17755 / 40 ∨
      phi_ext = -3 / 8 - Real.sqrt 17755 / 40 := by
    rw [hD]
    constructor
    · intro h
      have hsq : (phi_ext + 3 / 8) ^ 2 = (Real.sqrt 17755 / 40) ^ 2 := by
        rw [hsq17755]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl)
      · have h1 : (-3 / 8 + Real.sqrt 17755 / 40 + 3 / 8 : ℝ) ^ 2 = 17755 / 1600 := by
          have : (-3 / 8 + Real.sqrt 17755 / 40 + 3 / 8 : ℝ) = Real.sqrt 17755 / 40 := by ring
          rw [this]; exact hsq17755
        rw [h1]; norm_num
      · have h1 : (-3 / 8 - Real.sqrt 17755 / 40 + 3 / 8 : ℝ) ^ 2 = 17755 / 1600 := by
          have : (-3 / 8 - Real.sqrt 17755 / 40 + 3 / 8 : ℝ) = -(Real.sqrt 17755 / 40) := by ring
          rw [this, neg_sq]; exact hsq17755
        rw [h1]; norm_num
  refine ⟨hiff, ?_⟩
  intro hD0 hC0
  have hA : coeffA (paperParams phi_ext) = -53 / 54 := by
    simp only [coeffA, paperParams]; ring
  have hB : coeffB (paperParams phi_ext) = (2 / 27 : ℝ) * phi_ext + 3 / 2 := by
    simp only [coeffB, paperParams]; ring
  have hB0 : coeffB (paperParams phi_ext) = 0 := by
    simp only [quadDisc, hC0, mul_zero, sub_zero] at hD0
    exact sq_eq_zero_iff.mp hD0
  rw [hB] at hB0
  have hphi_val : phi_ext = -81 / 4 := by linarith
  have hC : coeffC (paperParams phi_ext) = (2 / 27 : ℝ) * phi_ext ^ 2 - 7 / 5 := by
    simp only [coeffC, paperParams]; ring
  rw [hC, hphi_val] at hC0
  norm_num at hC0

end BioProblems.MemristiveFHNSubcriticalHopf
