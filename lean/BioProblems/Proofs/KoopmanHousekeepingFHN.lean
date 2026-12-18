import BioProblems.Statements.KoopmanHousekeepingFHN

/-!
# Formal Proofs for Koopman Mode Decomposition of Thermodynamic Dissipation
# in Nonlinear Langevin Dynamics (Noisy FitzHugh–Nagumo Model)

Proves all core theorems of Sekizawa, Ito & Oizumi (2026), *PNAS* 123(25):e2530617123 (`PMC13291601`):
1. `solution_geometric_epr_decomposition`: Geometric excess–housekeeping Pythagorean decomposition
   (Eqs. [4]–[5]), conservative-field metric cancellation, second-law nonnegativity, and steady-state equality.
2. `solution_skew_adjoint_koopman_spectrum`: Skew-adjointness of the Koopman generator `K` implies
   purely imaginary eigenvalues, signed frequency identity `λ = 2π χ̃ i`, and orthogonality of
   eigenfunctions belonging to distinct eigenvalues (Eq. [6]).
3. `solution_koopman_epr_decomposition_and_bound`: Exact degenerate (corrected Eq. [11]) and
   non-degenerate (Eq. [10]) Koopman mode decompositions of `σ_t^hk`, frequency–intensity
   thermodynamic bound (Eq. [12]), and exact factor-of-2 conjugate-pair tightening.
4. `solution_erratum_eq8_modulus_counterexample_and_fix`: Formal counterexamples proving that the
   published absolute-value definition `χ_k = |λ_k / (2π i)|` in Eq. [8] breaks both Eq. [7]
   (producing a non-real state at quarter-period) and Eq. [11] (dropping all negative-frequency
   conjugate modes and losing 50% of `σ_t^hk`), together with the exact signed-frequency repair.
5. `solution_fhn_equilibria_hopf_and_bistability`: Exact FHN equilibria, Jacobian trace/determinant,
   global uniqueness and supercritical Hopf bifurcation (`x_1^H = 2√6/5`, `I_H = 66√6/125 < 1.3 < 1.5`,
   `det(J_H) = (7/25)^2`, `Re(c_1(0)) = -1/98 < 0`), deterministic stable-node proof for `I ≥ 2`,
   Fig. 3 unstable origin for `τ > 1/2`, and Fig. 6 coherent-resonance bistability.
6. `solution_linear_2d_langevin_koopman_exact`: Exact closed-form 2D linear Langevin steady-state
   covariance `Σ`, skew-adjoint local mean velocity `B = A + T Σ^{-1}`, `ω_LSA^2 = det(B)`,
   `σ^hk = (a_12 - a_21)^2 / (-tr A)`, and exact recovery of Eq. [10] / ref. 8.
7. `solution_fhn_weak_noise_circulation`: Specialization to linearized FHN proving unconditional
   detailed-balance breaking and diffusion-induced circulation (`ω_LSA > 0`) even at deterministic
   stable nodes (`I = 2.4, 2.5`), monotone decay of `σ^hk_lin` in `x_1^2`, and exact rational
   values at the Fig. 6 coherent-resonance foci (`486/275` and `1296/11125`).
8. `solution_pidmd_unitarity_and_empirical_epr`: PiDMD stationarity unitarity under whitening,
   unit-modulus spectrum of unitary Koopman matrices, and empirical ensemble estimator bounds
   (Materials & Methods, Eqs. [14]–[16]).
-/

namespace BioProblems.KoopmanHousekeepingFHN

/-! ### Private algebraic helpers -/

private lemma dotProduct_symm_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hMsym : M.transpose = M) (u w : Fin d → ℝ) :
    dotProduct u (M.mulVec w) = dotProduct w (M.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ i : Fin d, u i * ∑ j : Fin d, M i j * w j
      = ∑ i : Fin d, ∑ j : Fin d, u i * M i j * w j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin d, ∑ i : Fin d, u i * M i j * w j := Finset.sum_comm
    _ = ∑ j : Fin d, w j * ∑ i : Fin d, M j i * u i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hij : M j i = M i j := by
          have h := congr_fun (congr_fun hMsym i) j
          simpa [Matrix.transpose_apply] using h
        rw [hij]
        ring

private lemma quadC_nonneg_of_psd {d : ℕ} (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (hDsym : Dinv.transpose = Dinv)
    (hDpsd : ∀ w : Fin d → ℝ, 0 ≤ dotProduct w (Dinv.mulVec w))
    (u : Fin d → ℂ) :
    0 ≤ (quadC Dinv u u).re := by
  have hre : (quadC Dinv u u).re =
      dotProduct (fun a => (u a).re) (Dinv.mulVec (fun a => (u a).re)) +
      dotProduct (fun a => (u a).im) (Dinv.mulVec (fun a => (u a).im)) := by
    have hqre : (quadC Dinv u u).re =
        ∑ a : Fin d, ∑ b : Fin d,
          ((u a).re * Dinv a b * (u b).re + (u a).im * Dinv a b * (u b).im) := by
      simp only [quadC, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hqre]
    simp only [Finset.sum_add_distrib, dotProduct, Matrix.mulVec]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
  have _ := hDsym
  rw [hre]
  exact add_nonneg (hDpsd _) (hDpsd _)

private lemma eprC_nonneg_of_psd {N d : ℕ} (p : Fin N → ℝ) (hp : ∀ x, 0 ≤ p x)
    (Dinv : Matrix (Fin d) (Fin d) ℝ) (hDsym : Dinv.transpose = Dinv)
    (hDpsd : ∀ w : Fin d → ℝ, 0 ≤ dotProduct w (Dinv.mulVec w))
    (u : Fin N → Fin d → ℂ) :
    0 ≤ eprC p Dinv u := by
  simp only [eprC, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (quadC_nonneg_of_psd Dinv hDsym hDpsd (u x))

private lemma eprC_eq_sum_pairs {r N d : ℕ} (p : Fin N → ℝ) (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (c : Fin r → ℂ) (φ : Fin r → Fin N → ℂ) (v : Fin r → Fin d → ℂ) :
    eprC p Dinv (fun x a => ∑ k : Fin r, c k * φ k x * v k a) =
      (∑ j : Fin r, ∑ k : Fin r,
        starRingEnd ℂ (c j) * c k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)).re := by
  simp only [eprC, quadC, ipC]
  congr 1
  have hpoint : ∀ x : Fin N,
      (p x : ℂ) *
        ∑ a : Fin d, ∑ b : Fin d,
          starRingEnd ℂ (∑ j : Fin r, c j * φ j x * v j a) * (Dinv a b : ℂ) *
            (∑ k : Fin r, c k * φ k x * v k b) =
      ∑ j : Fin r, ∑ k : Fin r,
        (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x *
          ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b := by
    intro x
    calc (p x : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d,
            starRingEnd ℂ (∑ j : Fin r, c j * φ j x * v j a) * (Dinv a b : ℂ) *
              (∑ k : Fin r, c k * φ k x * v k b)
        = (p x : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin r, ∑ k : Fin r,
            starRingEnd ℂ (c j * φ j x * v j a) * (Dinv a b : ℂ) * (c k * φ k x * v k b) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [map_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin r, ∑ k : Fin r,
            (p x : ℂ) * (starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x) *
              (starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_mul]
          ring
      _ = ∑ j : Fin r, ∑ k : Fin r, ∑ a : Fin d, ∑ b : Fin d,
            (p x : ℂ) * (starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x) *
              (starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b) := by
          trans (∑ a : Fin d, ∑ j : Fin r, ∑ b : Fin d, ∑ k : Fin r,
            (p x : ℂ) * (starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x) *
              (starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b))
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          trans (∑ j : Fin r, ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin r,
            (p x : ℂ) * (starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x) *
              (starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b))
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun j _ => ?_
          trans (∑ a : Fin d, ∑ k : Fin r, ∑ b : Fin d,
            (p x : ℂ) * (starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x) *
              (starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b))
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          exact Finset.sum_comm
      _ = ∑ j : Fin r, ∑ k : Fin r,
            (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x *
              ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  calc ∑ x : Fin N,
        (p x : ℂ) *
          ∑ a : Fin d, ∑ b : Fin d,
            starRingEnd ℂ (∑ j : Fin r, c j * φ j x * v j a) * (Dinv a b : ℂ) *
              (∑ k : Fin r, c k * φ k x * v k b)
      = ∑ x : Fin N, ∑ j : Fin r, ∑ k : Fin r,
          (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x *
            ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b :=
        Finset.sum_congr rfl fun x _ => hpoint x
    _ = ∑ j : Fin r, ∑ x : Fin N, ∑ k : Fin r,
          (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x *
            ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b :=
        Finset.sum_comm
    _ = ∑ j : Fin r, ∑ k : Fin r, ∑ x : Fin N,
          (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x *
            ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin r, ∑ k : Fin r,
          starRingEnd ℂ (c j) * c k *
            (∑ x : Fin N, (p x : ℂ) * starRingEnd ℂ (φ j x) * φ k x) *
              ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        set Q : ℂ := ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (v j a) * (Dinv a b : ℂ) * v k b
        calc ∑ x : Fin N, (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x * Q
            = (∑ x : Fin N, (p x : ℂ) * starRingEnd ℂ (c j) * c k * starRingEnd ℂ (φ j x) * φ k x) * Q :=
              (Finset.sum_mul _ _ Q).symm
          _ = (starRingEnd ℂ (c j) * c k * ∑ x : Fin N, (p x : ℂ) * starRingEnd ℂ (φ j x) * φ k x) * Q := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring

private lemma purely_imag_eq_two_pi_signed_I (lam : ℂ) (hre : lam.re = 0) :
    lam = (2 * Real.pi * (koopmanSignedFreq lam : ℂ)) * Complex.I := by
  have hlam : lam = (lam.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hfreq : koopmanSignedFreq lam = lam.im / (2 * Real.pi) := by
    simp only [koopmanSignedFreq]
    have hcancel : lam / (2 * Real.pi * Complex.I) = ((lam.im / (2 * Real.pi) : ℝ) : ℂ) := by
      conv_lhs => rw [hlam]
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [Complex.ofReal_div, Complex.ofReal_mul, ← h2]
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
    rw [hcancel, Complex.ofReal_re]
  rw [hfreq]
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hcast : (2 * Real.pi * ((lam.im / (2 * Real.pi) : ℝ) : ℂ)) * Complex.I =
      ((2 * Real.pi * (lam.im / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
    rw [h2]; push_cast; ring
  rw [hcast]
  have hcancel_r : 2 * Real.pi * (lam.im / (2 * Real.pi)) = lam.im := by
    field_simp [Real.pi_ne_zero]
  rw [hcancel_r, ← hlam]

private lemma mat2_ext {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma two_pi_mul_real_I_im (x : ℝ) :
    ((2 * Real.pi * (x : ℂ)) * Complex.I).im = 2 * Real.pi * x := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hcast : (2 * Real.pi * (x : ℂ)) * Complex.I =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    rw [h2]; push_cast; ring
  rw [hcast]
  simp

/-! ### Solution 1: Geometric Excess–Housekeeping EPR Decomposition (Eqs. [4]–[5]) -/

/-- Solution 1 (Eqs. [4]–[5] — Geometric Excess–Housekeeping Decomposition):
    For any probability weights `p ≥ 0` and symmetric positive semidefinite diffusion inverse `Dinv`
    (with symmetric `D` satisfying `D * Dinv = 1`):
    1. If `ν_ex = -D ∇U` and the housekeeping probability current `p ν_hk` satisfies the discrete
       integration-by-parts condition `∑_x p(x) (∇U(x))^⊤ ν_hk(x) = 0`, then `ν_ex` and `ν_hk`
       are orthogonal in the `Dinv`-weighted `L^2(p)` metric (`innerWeighted p Dinv ν_ex ν_hk = 0`).
    2. Whenever `innerWeighted p Dinv ν_ex ν_hk = 0`, the total EPR obeys the exact Pythagorean
       decomposition `σ_t = σ_t^hk + σ_t^ex`, second-law nonnegativity `0 ≤ σ_t^hk ≤ σ_t`,
       `0 ≤ σ_t^ex`, and steady-state equality `σ_t = σ_t^hk` when `ν_ex = 0`. -/
theorem solution_geometric_epr_decomposition {N d : ℕ}
    (p : Fin N → ℝ) (hp : ∀ x, 0 ≤ p x)
    (D Dinv : Matrix (Fin d) (Fin d) ℝ)
    (hDsym : D.transpose = D) (hDinvsym : Dinv.transpose = Dinv)
    (hDDinv : D * Dinv = 1)
    (hDpsd : ∀ w : Fin d → ℝ, 0 ≤ dotProduct w (Dinv.mulVec w))
    (ν_hk ν_ex gradU : Fin N → Fin d → ℝ) :
    ((∀ x, ν_ex x = -(D.mulVec (gradU x))) →
      (∑ x : Fin N, p x * dotProduct (gradU x) (ν_hk x) = 0) →
      innerWeighted p Dinv ν_ex ν_hk = 0) ∧
    (innerWeighted p Dinv ν_ex ν_hk = 0 →
      eprWeighted p Dinv (fun x => ν_hk x + ν_ex x) =
        eprWeighted p Dinv ν_hk + eprWeighted p Dinv ν_ex ∧
      0 ≤ eprWeighted p Dinv ν_hk ∧
      0 ≤ eprWeighted p Dinv ν_ex ∧
      eprWeighted p Dinv ν_hk ≤ eprWeighted p Dinv (fun x => ν_hk x + ν_ex x) ∧
      ((∀ x, ν_ex x = 0) →
        eprWeighted p Dinv (fun x => ν_hk x + ν_ex x) = eprWeighted p Dinv ν_hk)) := by
  constructor
  · intro hcons hdiv
    simp only [innerWeighted]
    have hpt : ∀ x : Fin N,
        dotProduct (ν_ex x) (Dinv.mulVec (ν_hk x)) = -dotProduct (gradU x) (ν_hk x) := by
      intro x
      rw [hcons x, neg_dotProduct]
      congr 1
      calc dotProduct (D.mulVec (gradU x)) (Dinv.mulVec (ν_hk x))
          = dotProduct (Dinv.mulVec (ν_hk x)) (D.mulVec (gradU x)) := dotProduct_comm _ _
        _ = dotProduct (gradU x) (D.mulVec (Dinv.mulVec (ν_hk x))) :=
            dotProduct_symm_mulVec D hDsym _ _
        _ = dotProduct (gradU x) ((D * Dinv).mulVec (ν_hk x)) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct (gradU x) (ν_hk x) := by rw [hDDinv, Matrix.one_mulVec]
    calc ∑ x : Fin N, p x * dotProduct (ν_ex x) (Dinv.mulVec (ν_hk x))
        = ∑ x : Fin N, p x * (-dotProduct (gradU x) (ν_hk x)) :=
          Finset.sum_congr rfl fun x _ => by rw [hpt x]
      _ = -(∑ x : Fin N, p x * dotProduct (gradU x) (ν_hk x)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [hdiv, neg_zero]
  · intro horth
    have hsym_ip : innerWeighted p Dinv ν_hk ν_ex = innerWeighted p Dinv ν_ex ν_hk := by
      simp only [innerWeighted]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_symm_mulVec Dinv hDinvsym]
    have hpyth : eprWeighted p Dinv (fun x => ν_hk x + ν_ex x) =
        eprWeighted p Dinv ν_hk + eprWeighted p Dinv ν_ex := by
      have hexp : eprWeighted p Dinv (fun x => ν_hk x + ν_ex x) =
          eprWeighted p Dinv ν_hk + innerWeighted p Dinv ν_hk ν_ex +
          innerWeighted p Dinv ν_ex ν_hk + eprWeighted p Dinv ν_ex := by
        simp only [eprWeighted, innerWeighted]
        have hpoint : ∀ x : Fin N,
            p x * dotProduct (ν_hk x + ν_ex x) (Dinv.mulVec (ν_hk x + ν_ex x)) =
              p x * dotProduct (ν_hk x) (Dinv.mulVec (ν_hk x)) +
              p x * dotProduct (ν_hk x) (Dinv.mulVec (ν_ex x)) +
              p x * dotProduct (ν_ex x) (Dinv.mulVec (ν_hk x)) +
              p x * dotProduct (ν_ex x) (Dinv.mulVec (ν_ex x)) := by
          intro x
          rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
          ring
        calc ∑ x : Fin N, p x * dotProduct (ν_hk x + ν_ex x) (Dinv.mulVec (ν_hk x + ν_ex x))
            = ∑ x : Fin N,
                (p x * dotProduct (ν_hk x) (Dinv.mulVec (ν_hk x)) +
                 p x * dotProduct (ν_hk x) (Dinv.mulVec (ν_ex x)) +
                 p x * dotProduct (ν_ex x) (Dinv.mulVec (ν_hk x)) +
                 p x * dotProduct (ν_ex x) (Dinv.mulVec (ν_ex x))) :=
              Finset.sum_congr rfl fun x _ => hpoint x
          _ = _ := by simp only [Finset.sum_add_distrib]
      rw [hexp, hsym_ip, horth]
      ring
    have hhk_nn : 0 ≤ eprWeighted p Dinv ν_hk := by
      unfold eprWeighted innerWeighted
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hDpsd (ν_hk x))
    have hex_nn : 0 ≤ eprWeighted p Dinv ν_ex := by
      unfold eprWeighted innerWeighted
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hDpsd (ν_ex x))
    refine ⟨hpyth, hhk_nn, hex_nn, by linarith, ?_⟩
    intro hzero
    have hex0 : eprWeighted p Dinv ν_ex = 0 := by
      simp only [eprWeighted, innerWeighted]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hzero x, zero_dotProduct, mul_zero]
    rw [hpyth, hex0, add_zero]

/-! ### Solution 2: Skew-Adjoint Koopman Generator Spectrum & Orthogonality (Eq. [6]) -/

/-- Solution 2 (Eq. [6] — Skew-Adjoint Koopman Generator Spectrum):
    If `K` is skew-adjoint with respect to `ipC p`:
    1. Every eigenvalue `λ` of a nonzero-norm eigenfunction (`ipC p φ φ ≠ 0`) is purely
       imaginary (`λ.re = 0`), hence satisfies `λ = 2π (koopmanSignedFreq λ) i`.
    2. Eigenfunctions `φ, ψ` with distinct eigenvalues `λ ≠ μ` (where `λ.re = 0`) are
       orthogonal in `L^2(p)`: `ipC p φ ψ = 0`. -/
theorem solution_skew_adjoint_koopman_spectrum {N : ℕ}
    (p : Fin N → ℝ) (K : (Fin N → ℂ) → (Fin N → ℂ))
    (hskew : IsSkewAdjoint p K) :
    (∀ (lam : ℂ) (φ : Fin N → ℂ),
      (∀ x, K φ x = lam * φ x) → ipC p φ φ ≠ 0 →
      lam.re = 0 ∧ lam = (2 * Real.pi * (koopmanSignedFreq lam : ℂ)) * Complex.I) ∧
    (∀ (lam μ : ℂ) (φ ψ : Fin N → ℂ),
      (∀ x, K φ x = lam * φ x) → (∀ x, K ψ x = μ * ψ x) →
      lam.re = 0 → lam ≠ μ → ipC p φ ψ = 0) := by
  have hip_right : ∀ (c : ℂ) (f g : Fin N → ℂ),
      ipC p f (fun x => c * g x) = c * ipC p f g := by
    intro c f g
    simp only [ipC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hip_left : ∀ (c : ℂ) (f g : Fin N → ℂ),
      ipC p (fun x => c * f x) g = starRingEnd ℂ c * ipC p f g := by
    intro c f g
    simp only [ipC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by
      rw [map_mul]
      ring
  constructor
  · intro lam φ hφ hne
    have h1 := hskew φ φ
    have hKφ : K φ = fun x => lam * φ x := funext hφ
    rw [hKφ, hip_right, hip_left] at h1
    have hsum : (lam + starRingEnd ℂ lam) * ipC p φ φ = 0 := by
      linear_combination h1
    have hzero : lam + starRingEnd ℂ lam = 0 := (mul_eq_zero.mp hsum).resolve_right hne
    have hre : lam.re = 0 := by
      have hre0 := congr_arg Complex.re hzero
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre0
      linarith
    exact ⟨hre, purely_imag_eq_two_pi_signed_I lam hre⟩
  · intro lam μ φ ψ hφ hψ hlam_re hne
    have h1 := hskew φ ψ
    have hKφ : K φ = fun x => lam * φ x := funext hφ
    have hKψ : K ψ = fun x => μ * ψ x := funext hψ
    rw [hKφ, hKψ, hip_right, hip_left] at h1
    have hconj : starRingEnd ℂ lam = -lam := by
      apply Complex.ext <;> simp [hlam_re]
    rw [hconj] at h1
    have hdiff : (μ - lam) * ipC p φ ψ = 0 := by linear_combination h1
    have hμne : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact (mul_eq_zero.mp hdiff).resolve_left hμne

/-! ### Solution 3: Main Koopman EPR Decomposition & Thermodynamic Bound (Eqs. [9]–[12]) -/

/-- Solution 3 (Eqs. [9]–[12] — Main Koopman Mode Decomposition & Frequency–Intensity Trade-Off):
    Given probability weights `p ≥ 0`, symmetric positive semidefinite `Dinv`, skew-adjoint
    Koopman generator `K`, and Koopman modes `(χ_k, φ_k, v_k)` (`k ∈ Fin r`) with signed real
    frequencies `χ : Fin r → ℝ` satisfying `K φ_k = (2π χ_k i) φ_k` and housekeeping local mean
    velocity `ν_hk(x) = ∑_k (2π χ_k i) φ_k(x) v_k`:
    1. **Degenerate Decomposition (corrected Eq. [11])**: For any finite set `freqs` covering
       `image χ`, `eprC p Dinv ν_hk = koopmanClusterEPR p Dinv (fun k => 2π χ_k i) φ v freqs`.
    2. **Non-Degenerate Main Result (Eq. [10])**: If `χ` is injective, then
       `eprC p Dinv ν_hk = ∑_k (2π)^2 χ_k^2 J_k` with every term nonnegative.
    3. **Frequency–Intensity Trade-Off Bound (Eq. [12])**: For any `k` with `χ k ≠ 0` and any
       excess EPR `σ_ex ≥ 0`, `J_k ≤ σ_hk / (2π χ_k)^2 ≤ (σ_hk + σ_ex) / (2π χ_k)^2`.
    4. **Factor-of-2 Real-Conjugate-Pair Tightening**: If `k' ≠ k` is a conjugate mode with
       `χ k' = -χ k` and equal intensity `J_{k'} = J_k` (`χ k ≠ 0`), then
       `J_k ≤ σ_hk / (2 (2π χ_k)^2)`. -/
theorem solution_koopman_epr_decomposition_and_bound {r N d : ℕ}
    (p : Fin N → ℝ) (hp : ∀ x, 0 ≤ p x)
    (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (hDsym : Dinv.transpose = Dinv)
    (hDpsd : ∀ w : Fin d → ℝ, 0 ≤ dotProduct w (Dinv.mulVec w))
    (K : (Fin N → ℂ) → (Fin N → ℂ)) (hskew : IsSkewAdjoint p K)
    (χ : Fin r → ℝ) (φ : Fin r → Fin N → ℂ) (v : Fin r → Fin d → ℂ)
    (heig : ∀ k x, K (φ k) x = ((2 * Real.pi * (χ k : ℂ)) * Complex.I) * φ k x) :
    let lam : Fin r → ℂ := fun k => (2 * Real.pi * (χ k : ℂ)) * Complex.I
    let ν_hk : Fin N → Fin d → ℂ := fun x a => ∑ k : Fin r, lam k * φ k x * v k a
    (∀ freqs : Finset ℝ, (∀ k : Fin r, χ k ∈ freqs) →
      eprC p Dinv ν_hk = koopmanClusterEPR p Dinv lam φ v freqs) ∧
    (Function.Injective χ →
      eprC p Dinv ν_hk =
        ∑ k : Fin r, koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) ∧
      (∀ k : Fin r, 0 ≤ koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k))) ∧
      (∀ (k : Fin r) (σ_ex : ℝ), χ k ≠ 0 → 0 ≤ σ_ex →
        modeIntensity p Dinv (φ k) (v k) ≤ eprC p Dinv ν_hk / (2 * Real.pi * χ k) ^ 2 ∧
        eprC p Dinv ν_hk / (2 * Real.pi * χ k) ^ 2 ≤
          (eprC p Dinv ν_hk + σ_ex) / (2 * Real.pi * χ k) ^ 2) ∧
      (∀ k k' : Fin r, k' ≠ k → χ k' = -χ k → χ k ≠ 0 →
        modeIntensity p Dinv (φ k') (v k') = modeIntensity p Dinv (φ k) (v k) →
        modeIntensity p Dinv (φ k) (v k) ≤ eprC p Dinv ν_hk / (2 * (2 * Real.pi * χ k) ^ 2))) := by
  dsimp only
  set lam : Fin r → ℂ := fun k => (2 * Real.pi * (χ k : ℂ)) * Complex.I
  set ν_hk : Fin N → Fin d → ℂ := fun x a => ∑ k : Fin r, lam k * φ k x * v k a
  have hlam_re : ∀ k, (lam k).re = 0 := by
    intro k
    simp [lam]
  have hlam_eq_iff : ∀ j k : Fin r, lam j = lam k ↔ χ j = χ k := by
    intro j k
    constructor
    · intro h
      have him := congr_arg Complex.im h
      simp only [lam, two_pi_mul_real_I_im] at him
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2pi him
    · intro h
      simp [lam, h]
  have horth_pairs : ∀ j k : Fin r, χ j ≠ χ k → ipC p (φ j) (φ k) = 0 := by
    intro j k hne
    have hlam_ne : lam j ≠ lam k := mt (hlam_eq_iff j k).mp hne
    exact (solution_skew_adjoint_koopman_spectrum p K hskew).2
      (lam j) (lam k) (φ j) (φ k) (heig j) (heig k) (hlam_re j) hlam_ne
  have hlam_conj_mul : ∀ ω : ℝ,
      starRingEnd ℂ ((2 * Real.pi * (ω : ℂ)) * Complex.I) * ((2 * Real.pi * (ω : ℂ)) * Complex.I) =
        (((2 * Real.pi) ^ 2 * ω ^ 2 : ℝ) : ℂ) := by
    intro ω
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination -((2 * (Real.pi : ℂ) * (ω : ℂ)) ^ 2) * hI2
  have hcluster_eval : ∀ ω : ℝ,
      let Cω := Finset.univ.filter (fun l : Fin r => lam l = (2 * Real.pi * (ω : ℂ)) * Complex.I)
      (2 * Real.pi) ^ 2 * ω ^ 2 * eprC p Dinv (fun x a => ∑ l ∈ Cω, φ l x * v l a) =
        (∑ j ∈ Cω, ∑ k ∈ Cω,
          starRingEnd ℂ (lam j) * lam k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)).re := by
    intro ω
    dsimp only
    set Cω := Finset.univ.filter (fun l : Fin r => lam l = (2 * Real.pi * (ω : ℂ)) * Complex.I)
    set ind : Fin r → ℂ := fun l => if l ∈ Cω then 1 else 0
    have hsum_eq : (fun x a => ∑ l ∈ Cω, φ l x * v l a) =
        (fun x a => ∑ l : Fin r, ind l * φ l x * v l a) := by
      ext x a
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Cω)]
      · refine Finset.sum_congr rfl fun l hl => ?_
        simp [ind, hl]
      · intro l _ hln
        simp [ind, hln]
    rw [hsum_eq, eprC_eq_sum_pairs]
    set S_tot : ℂ :=
      ∑ j : Fin r, ∑ k : Fin r,
        starRingEnd ℂ (ind j) * ind k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)
    have hreal_mul : (2 * Real.pi) ^ 2 * ω ^ 2 * S_tot.re =
        ((((2 * Real.pi) ^ 2 * ω ^ 2 : ℝ) : ℂ) * S_tot).re := by
      rw [Complex.re_ofReal_mul]
    rw [hreal_mul]
    congr 1
    simp only [S_tot]
    rw [Finset.mul_sum]
    have hfilter :
        ∑ j : Fin r,
          (((2 * Real.pi) ^ 2 * ω ^ 2 : ℝ) : ℂ) *
            ∑ k : Fin r, starRingEnd ℂ (ind j) * ind k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k) =
        ∑ j ∈ Cω, ∑ k ∈ Cω,
          (((2 * Real.pi) ^ 2 * ω ^ 2 : ℝ) : ℂ) * (ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Cω)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mul_sum]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ Cω)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [ind, hj, hk, if_true, map_one, one_mul]
        · intro k _ hkn
          simp [ind, hkn]
      · intro j _ hjn
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [ind, hjn]
    rw [hfilter]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    have hj_lam : lam j = (2 * Real.pi * (ω : ℂ)) * Complex.I := (Finset.mem_filter.mp hj).2
    have hk_lam : lam k = (2 * Real.pi * (ω : ℂ)) * Complex.I := (Finset.mem_filter.mp hk).2
    rw [hj_lam, hk_lam, ← hlam_conj_mul ω]
    ring
  have hdegen : ∀ freqs : Finset ℝ, (∀ k : Fin r, χ k ∈ freqs) →
      eprC p Dinv ν_hk = koopmanClusterEPR p Dinv lam φ v freqs := by
    intro freqs hcov
    rw [eprC_eq_sum_pairs]
    simp only [koopmanClusterEPR]
    calc (∑ j : Fin r, ∑ k : Fin r,
            starRingEnd ℂ (lam j) * lam k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)).re
        = (∑ ω ∈ freqs, ∑ j ∈ Finset.univ.filter (fun j : Fin r => χ j = ω),
            ∑ k : Fin r,
              starRingEnd ℂ (lam j) * lam k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)).re := by
          congr 1
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun j _ => hcov j) _
      _ = ∑ ω ∈ freqs, (∑ j ∈ Finset.univ.filter (fun j : Fin r => χ j = ω),
            ∑ k ∈ Finset.univ.filter (fun k : Fin r => χ k = ω),
              starRingEnd ℂ (lam j) * lam k * ipC p (φ j) (φ k) * quadC Dinv (v j) (v k)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjω : χ j = ω := (Finset.mem_filter.mp hj).2
          symm
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro k _ hkn
          have hne : χ j ≠ χ k := by
            intro heq
            exact hkn (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm.trans hjω⟩)
          rw [horth_pairs j k hne, mul_zero, zero_mul]
      _ = ∑ ω ∈ freqs, (2 * Real.pi) ^ 2 * ω ^ 2 *
            eprC p Dinv (fun x a =>
              ∑ l ∈ Finset.univ.filter (fun l : Fin r => lam l = (2 * Real.pi * (ω : ℂ)) * Complex.I),
                φ l x * v l a) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hcluster_eval ω]
          have hfilt_eq : Finset.univ.filter (fun l : Fin r => χ l = ω) =
              Finset.univ.filter (fun l : Fin r => lam l = (2 * Real.pi * (ω : ℂ)) * Complex.I) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; simp [lam, h]
            · intro h
              have him := congr_arg Complex.im h
              simp only [lam, two_pi_mul_real_I_im] at him
              have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
              exact mul_left_cancel₀ h2pi him
          rw [hfilt_eq]
  refine ⟨hdegen, ?_⟩
  intro hinj
  have hnondeg : eprC p Dinv ν_hk =
      ∑ k : Fin r, koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) := by
    rw [hdegen (Finset.univ.image χ) (fun k => Finset.mem_image_of_mem χ (Finset.mem_univ k))]
    simp only [koopmanClusterEPR, koopmanEPRContrib, modeIntensity]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsing : Finset.univ.filter (fun l : Fin r => lam l = (2 * Real.pi * (χ k : ℂ)) * Complex.I) =
        {k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (hlam_eq_iff l k).trans ⟨fun h => hinj h, fun h => by rw [h]⟩
    rw [hsing]
    simp only [Finset.sum_singleton]
  have hterm_nn : ∀ k : Fin r,
      0 ≤ koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) := by
    intro k
    simp only [koopmanEPRContrib, modeIntensity]
    have hJ : 0 ≤ eprC p Dinv (fun x a => φ k x * v k a) :=
      eprC_nonneg_of_psd p hp Dinv hDsym hDpsd _
    positivity
  refine ⟨hnondeg, hterm_nn, ?_, ?_⟩
  · intro k σ_ex hχne hσex
    have hle_sum : koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) ≤
        eprC p Dinv ν_hk := by
      rw [hnondeg]
      exact Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ k)
    have hdenom : 0 < (2 * Real.pi * χ k) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hne : 2 * Real.pi * χ k ≠ 0 := mul_ne_zero (by positivity) hχne
      exact sq_pos_of_ne_zero hne
    have hrew : koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) =
        (2 * Real.pi * χ k) ^ 2 * modeIntensity p Dinv (φ k) (v k) := by
      simp only [koopmanEPRContrib]
      ring
    rw [hrew] at hle_sum
    constructor
    · rw [le_div_iff₀ hdenom]
      linarith
    · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenom)
  · intro k k' hne hneg hχne hJeq
    have hpair_sub : ({k, k'} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair_le :
        ∑ j ∈ ({k, k'} : Finset (Fin r)),
          koopmanEPRContrib (χ j) (modeIntensity p Dinv (φ j) (v j)) ≤
        eprC p Dinv ν_hk := by
      rw [hnondeg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun j _ _ => hterm_nn j)
    rw [Finset.sum_pair (Ne.symm hne)] at hpair_le
    have hcontrib_eq :
        koopmanEPRContrib (χ k') (modeIntensity p Dinv (φ k') (v k')) =
        koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) := by
      simp only [koopmanEPRContrib, hneg, hJeq]
      ring
    rw [hcontrib_eq] at hpair_le
    have hdenom : 0 < 2 * (2 * Real.pi * χ k) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hne0 : 2 * Real.pi * χ k ≠ 0 := mul_ne_zero (by positivity) hχne
      have hsq : 0 < (2 * Real.pi * χ k) ^ 2 := sq_pos_of_ne_zero hne0
      linarith
    rw [le_div_iff₀ hdenom]
    have hrew : koopmanEPRContrib (χ k) (modeIntensity p Dinv (φ k) (v k)) =
        (2 * Real.pi * χ k) ^ 2 * modeIntensity p Dinv (φ k) (v k) := by
      simp only [koopmanEPRContrib]; ring
    rw [hrew] at hpair_le
    linarith

/-! ### Solution 4: Published Erratum Audit of Eq. [8] vs. Eqs. [7] & [11] (`PMC13291601`) -/

/-- Solution 4 (Published Erratum Audit of Eq. [8] vs. Eqs. [7] & [11]):
    In the published paper (`PMC13291601`), Eq. [8] prints `χ_k = |λ_k / (2π i)|` with
    absolute-value bars while Eq. [7] writes `exp(2π χ_k i Δs)` and Eq. [11] defines
    `C_{k'} = {l | λ_l = 2π χ_{k'} i}`.
    1. **Counterexample to Eq. [7] under Eq. [8]**: On the 2D real harmonic virtual dynamics
       (`λ_0 = +2π i ω`, `λ_1 = -2π i ω`, `ω > 0`, `x_0 = (1, 0)^⊤`), at quarter-period
       `Δs = 1/(4ω)`, true evolution is `(0, 1)^⊤ ∈ ℝ^2`, whereas the printed Eq. [7] RHS
       under Eq. [8] evaluates to `(i, 0)^⊤ ≠ (0, 1)^⊤` (strictly non-real).
    2. **Counterexample to Eq. [11] under Eq. [8] (50% dissipation loss)**: On a 2-state
       uniform space with orthogonal conjugate eigenfunctions `φ_0 = (1, 1)`, `φ_1 = (1, -1)`
       and modes `v_0 = (1/2, -i/2)`, `v_1 = (1/2, i/2)`, the true housekeeping EPR is
       `σ^{hk} = (2π)^2 ω^2 > 0`, whereas the literal Eq. [11] cluster sum under Eq. [8]
       drops the negative-frequency mode `λ_1 = -2π i ω` and yields exactly `(1/2) σ^{hk} < σ^{hk}`.
    3. **Universal Signed-Frequency Repair**: Replacing `koopmanAbsFreq` with signed
       `koopmanSignedFreq λ = Re(λ / (2π i))` restores Eq. [7] identically for EVERY purely
       imaginary spectrum and restores exact `σ^{hk}` in Eq. [11] on the witness. -/
theorem solution_erratum_eq8_modulus_counterexample_and_fix (ω : ℝ) (hω : 0 < ω) :
    let lam : Fin 2 → ℂ :=
      ![((2 * Real.pi * (ω : ℂ)) * Complex.I), -((2 * Real.pi * (ω : ℂ)) * Complex.I)]
    let φ0 : Fin 2 → ℂ := ![1, 1]
    let v : Fin 2 → Fin 2 → ℂ := ![![(1 / 2 : ℂ), -(Complex.I / 2)], ![(1 / 2 : ℂ), Complex.I / 2]]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let φ : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, -1]]
    let ν_hk : Fin 2 → Fin 2 → ℂ := fun x a => ∑ k : Fin 2, lam k * φ k x * v k a
    koopmanTrueEvolution lam φ0 v (1 / (4 * ω)) = ![0, 1] ∧
    koopmanPrintedRHS (fun k => koopmanAbsFreq (lam k)) φ0 v (1 / (4 * ω)) = ![Complex.I, 0] ∧
    koopmanPrintedRHS (fun k => koopmanAbsFreq (lam k)) φ0 v (1 / (4 * ω)) ≠
      koopmanTrueEvolution lam φ0 v (1 / (4 * ω)) ∧
    eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk = (2 * Real.pi) ^ 2 * ω ^ 2 ∧
    koopmanClusterEPR p (1 : Matrix (Fin 2) (Fin 2) ℝ) lam φ v
      (Finset.univ.image (fun k => koopmanAbsFreq (lam k))) =
      ((1 / 2 : ℝ) * eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk) ∧
    koopmanClusterEPR p (1 : Matrix (Fin 2) (Fin 2) ℝ) lam φ v
      (Finset.univ.image (fun k => koopmanAbsFreq (lam k))) <
      eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk ∧
    (∀ {r d : ℕ} (lam' : Fin r → ℂ) (φ' : Fin r → ℂ) (v' : Fin r → Fin d → ℂ) (Δs : ℝ),
      (∀ k, (lam' k).re = 0) →
      koopmanPrintedRHS (fun k => koopmanSignedFreq (lam' k)) φ' v' Δs =
        koopmanTrueEvolution lam' φ' v' Δs) ∧
    koopmanClusterEPR p (1 : Matrix (Fin 2) (Fin 2) ℝ) lam φ v
      (Finset.univ.image (fun k => koopmanSignedFreq (lam k))) =
      eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk := by
  dsimp only
  set lam : Fin 2 → ℂ :=
    ![((2 * Real.pi * (ω : ℂ)) * Complex.I), -((2 * Real.pi * (ω : ℂ)) * Complex.I)]
  set φ0 : Fin 2 → ℂ := ![1, 1]
  set v : Fin 2 → Fin 2 → ℂ := ![![(1 / 2 : ℂ), -(Complex.I / 2)], ![(1 / 2 : ℂ), Complex.I / 2]]
  set p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set φ : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, -1]]
  set ν_hk : Fin 2 → Fin 2 → ℂ := fun x a => ∑ k : Fin 2, lam k * φ k x * v k a
  have hωne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hω)
  have hlam0 : lam 0 = (2 * Real.pi * (ω : ℂ)) * Complex.I := rfl
  have hlam1 : lam 1 = -((2 * Real.pi * (ω : ℂ)) * Complex.I) := rfl
  have hdiv0 : lam 0 / (2 * Real.pi * Complex.I) = (ω : ℂ) := by
    rw [hlam0]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hdiv1 : lam 1 / (2 * Real.pi * Complex.I) = -(ω : ℂ) := by
    rw [hlam1]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have habs0 : koopmanAbsFreq (lam 0) = ω := by
    simp only [koopmanAbsFreq, hdiv0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
  have habs1 : koopmanAbsFreq (lam 1) = ω := by
    simp only [koopmanAbsFreq, hdiv1, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω]
  have hsgn0 : koopmanSignedFreq (lam 0) = ω := by
    simp [koopmanSignedFreq, hdiv0]
  have hsgn1 : koopmanSignedFreq (lam 1) = -ω := by
    simp [koopmanSignedFreq, hdiv1]
  have hexp_pos : Complex.exp ((2 * Real.pi * (ω : ℂ)) * Complex.I * ((1 / (4 * ω) : ℝ) : ℂ)) =
      Complex.I := by
    have harg : (2 * Real.pi * (ω : ℂ)) * Complex.I * ((1 / (4 * ω) : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hωne]
      ring
    rw [harg, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-((2 * Real.pi * (ω : ℂ)) * Complex.I) * ((1 / (4 * ω) : ℝ) : ℂ)) =
      -Complex.I := by
    have harg : -((2 * Real.pi * (ω : ℂ)) * Complex.I) * ((1 / (4 * ω) : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hωne]
      ring
    rw [harg, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hv00 : v 0 0 = 1 / 2 := rfl
  have hv01 : v 0 1 = -(Complex.I / 2) := rfl
  have hv10 : v 1 0 = 1 / 2 := rfl
  have hv11 : v 1 1 = Complex.I / 2 := rfl
  have hφ00 : φ0 0 = 1 := rfl
  have hφ01 : φ0 1 = 1 := rfl
  have htrue : koopmanTrueEvolution lam φ0 v (1 / (4 * ω)) = ![0, 1] := by
    ext a
    fin_cases a
    · change koopmanTrueEvolution lam φ0 v (1 / (4 * ω)) 0 = 0
      simp only [koopmanTrueEvolution, Fin.sum_univ_two, hlam0, hlam1, hφ00, hφ01, hv00, hv10]
      rw [hexp_pos, hexp_neg]
      ring
    · change koopmanTrueEvolution lam φ0 v (1 / (4 * ω)) 1 = 1
      simp only [koopmanTrueEvolution, Fin.sum_univ_two, hlam0, hlam1, hφ00, hφ01, hv01, hv11]
      rw [hexp_pos, hexp_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -hI2
  have hprinted : koopmanPrintedRHS (fun k => koopmanAbsFreq (lam k)) φ0 v (1 / (4 * ω)) =
      ![Complex.I, 0] := by
    ext a
    fin_cases a
    · change koopmanPrintedRHS (fun k => koopmanAbsFreq (lam k)) φ0 v (1 / (4 * ω)) 0 = Complex.I
      simp only [koopmanPrintedRHS, Fin.sum_univ_two, habs0, habs1, hφ00, hφ01, hv00, hv10]
      rw [hexp_pos]
      ring
    · change koopmanPrintedRHS (fun k => koopmanAbsFreq (lam k)) φ0 v (1 / (4 * ω)) 1 = 0
      simp only [koopmanPrintedRHS, Fin.sum_univ_two, habs0, habs1, hφ00, hφ01, hv01, hv11]
      rw [hexp_pos]
      ring
  have hne_evol : koopmanPrintedRHS (fun k => koopmanAbsFreq (lam k)) φ0 v (1 / (4 * ω)) ≠
      koopmanTrueEvolution lam φ0 v (1 / (4 * ω)) := by
    rw [hprinted, htrue]
    intro heq
    have h0 := congr_fun heq 0
    simp only [Matrix.cons_val_zero] at h0
    exact Complex.I_ne_zero h0
  have hip00 : ipC p (φ 0) (φ 0) = 1 := by
    simp [ipC, Fin.sum_univ_two, p, φ]; norm_num
  have hip11 : ipC p (φ 1) (φ 1) = 1 := by
    simp [ipC, Fin.sum_univ_two, p, φ]; norm_num
  have hip01 : ipC p (φ 0) (φ 1) = 0 := by
    simp [ipC, Fin.sum_univ_two, p, φ]
  have hip10 : ipC p (φ 1) (φ 0) = 0 := by
    simp [ipC, Fin.sum_univ_two, p, φ]
  have hI00C : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) = 1 := by simp
  have hI01C : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) = 0 := by simp
  have hI10C : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) = 0 := by simp
  have hI11C : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) = 1 := by simp
  have hq00 : quadC (1 : Matrix (Fin 2) (Fin 2) ℝ) (v 0) (v 0) = (1 / 2 : ℂ) := by
    simp only [quadC, Fin.sum_univ_two, hv00, hv01, hI00C, hI01C, hI10C, hI11C,
      map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 4 : ℂ) * hI2
  have hq11 : quadC (1 : Matrix (Fin 2) (Fin 2) ℝ) (v 1) (v 1) = (1 / 2 : ℂ) := by
    simp only [quadC, Fin.sum_univ_two, hv10, hv11, hI00C, hI01C, hI10C, hI11C,
      map_div₀, map_one, map_ofNat, Complex.conj_I]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 4 : ℂ) * hI2
  have htrue_epr : eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk = (2 * Real.pi) ^ 2 * ω ^ 2 := by
    rw [eprC_eq_sum_pairs p 1 lam φ v]
    simp only [Fin.sum_univ_two, hip00, hip11, hip01, hip10, hq00, hq11, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    have h0 : starRingEnd ℂ (lam 0) * lam 0 = (((2 * Real.pi) ^ 2 * ω ^ 2 : ℝ) : ℂ) := by
      rw [hlam0]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination -((2 * (Real.pi : ℂ) * (ω : ℂ)) ^ 2) * hI2
    have h1 : starRingEnd ℂ (lam 1) * lam 1 = (((2 * Real.pi) ^ 2 * ω ^ 2 : ℝ) : ℂ) := by
      rw [hlam1]
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination -((2 * (Real.pi : ℂ) * (ω : ℂ)) ^ 2) * hI2
    rw [h0, h1]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have hint0 : eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun x a => φ 0 x * v 0 a) = 1 / 2 := by
    have hrew : (fun x a => φ 0 x * v 0 a) =
        (fun x a => ∑ k : Fin 2, (![(1 : ℂ), 0] k) * φ k x * v k a) := by
      ext x a; simp [Fin.sum_univ_two]
    rw [hrew, eprC_eq_sum_pairs]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, zero_mul, mul_zero, add_zero, one_mul, hip00, hq00]
    norm_num
  have hint1 : eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun x a => φ 1 x * v 1 a) = 1 / 2 := by
    have hrew : (fun x a => φ 1 x * v 1 a) =
        (fun x a => ∑ k : Fin 2, (![(0 : ℂ), 1] k) * φ k x * v k a) := by
      ext x a; simp [Fin.sum_univ_two]
    rw [hrew, eprC_eq_sum_pairs]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, zero_mul, mul_zero, zero_add, one_mul, hip11, hq11]
    norm_num
  have himg_abs : Finset.univ.image (fun k : Fin 2 => koopmanAbsFreq (lam k)) = {ω} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact hk.symm.trans habs0
      · exact hk.symm.trans habs1
    · intro hz
      exact ⟨0, by rw [habs0, hz]⟩
  have hfilt_pos : Finset.univ.filter (fun l : Fin 2 => lam l = (2 * Real.pi * (ω : ℂ)) * Complex.I) =
      {0} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases l
    · change lam 0 = (2 * Real.pi * (ω : ℂ)) * Complex.I ↔ (0 : Fin 2) = 0
      simp [hlam0]
    · change lam 1 = (2 * Real.pi * (ω : ℂ)) * Complex.I ↔ (1 : Fin 2) = 0
      constructor
      · intro h
        rw [hlam1] at h
        have him := congr_arg Complex.im h
        rw [Complex.neg_im, two_pi_mul_real_I_im] at him
        have hpos : 0 < 2 * Real.pi * ω := by positivity
        linarith
      · intro h; exact absurd h (by decide)
  have hfilt_neg : Finset.univ.filter (fun l : Fin 2 => lam l = (2 * Real.pi * ((-ω : ℝ) : ℂ)) * Complex.I) =
      {1} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases l
    · change lam 0 = (2 * Real.pi * ((-ω : ℝ) : ℂ)) * Complex.I ↔ (0 : Fin 2) = 1
      constructor
      · intro h
        rw [hlam0] at h
        have him := congr_arg Complex.im h
        rw [two_pi_mul_real_I_im, two_pi_mul_real_I_im] at him
        have hpos : 0 < 2 * Real.pi * ω := by positivity
        linarith
      · intro h; exact absurd h (by decide)
    · change lam 1 = (2 * Real.pi * ((-ω : ℝ) : ℂ)) * Complex.I ↔ (1 : Fin 2) = 1
      rw [hlam1]
      constructor
      · intro _; rfl
      · intro _; push_cast; ring
  have hcluster_abs : koopmanClusterEPR p (1 : Matrix (Fin 2) (Fin 2) ℝ) lam φ v
      (Finset.univ.image (fun k => koopmanAbsFreq (lam k))) =
      (1 / 2 : ℝ) * eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk := by
    rw [himg_abs, koopmanClusterEPR, Finset.sum_singleton, hfilt_pos]
    simp only [Finset.sum_singleton, hint0, htrue_epr]
    ring
  have hcluster_lt : koopmanClusterEPR p (1 : Matrix (Fin 2) (Fin 2) ℝ) lam φ v
      (Finset.univ.image (fun k => koopmanAbsFreq (lam k))) <
      eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk := by
    rw [hcluster_abs, htrue_epr]
    have hpos : 0 < (2 * Real.pi) ^ 2 * ω ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    linarith
  have hfix_eq7 : ∀ {r d : ℕ} (lam' : Fin r → ℂ) (φ' : Fin r → ℂ) (v' : Fin r → Fin d → ℂ) (Δs : ℝ),
      (∀ k, (lam' k).re = 0) →
      koopmanPrintedRHS (fun k => koopmanSignedFreq (lam' k)) φ' v' Δs =
        koopmanTrueEvolution lam' φ' v' Δs := by
    intro r d lam' φ' v' Δs hre
    ext a
    simp only [koopmanPrintedRHS, koopmanTrueEvolution]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := purely_imag_eq_two_pi_signed_I (lam' k) (hre k)
    conv_rhs => rw [hk]
  have himg_sgn : Finset.univ.image (fun k : Fin 2 => koopmanSignedFreq (lam k)) = {ω, -ω} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · left; exact hk.symm.trans hsgn0
      · right; exact hk.symm.trans hsgn1
    · rintro (rfl | rfl)
      · exact ⟨0, hsgn0⟩
      · exact ⟨1, hsgn1⟩
  have hcluster_sgn : koopmanClusterEPR p (1 : Matrix (Fin 2) (Fin 2) ℝ) lam φ v
      (Finset.univ.image (fun k => koopmanSignedFreq (lam k))) =
      eprC p (1 : Matrix (Fin 2) (Fin 2) ℝ) ν_hk := by
    rw [himg_sgn, koopmanClusterEPR, Finset.sum_pair (by linarith : ω ≠ -ω),
      hfilt_pos, hfilt_neg]
    simp only [Finset.sum_singleton, hint0, hint1, htrue_epr]
    ring
  exact ⟨htrue, hprinted, hne_evol, htrue_epr, hcluster_abs, hcluster_lt, hfix_eq7, hcluster_sgn⟩

/-! ### Solution 5: FitzHugh–Nagumo Equilibria, Supercritical Hopf & Coherent-Resonance Bistability -/

/-- Solution 5 (Eq. [13], Figs. 3–6 — FitzHugh–Nagumo Bifurcation & Bistability Analysis):
    1. **General equilibrium & Jacobian**: For `b ≠ 0, τ > 0`, `(x_1, x_2)` is an equilibrium of
       Eq. [13] iff `x_2 = (x_1 + a) / b` and `I = fhnEquilCurrent a b x_1`, with Jacobian
       `tr(J) = 1 - x_1^2 - b/τ` and `det(J) = (1 - b + b x_1^2) / τ`.
    2. **Fig. 3–5 global uniqueness & Fig. 3 unstable origin** (`a = 0, b = 1/2`):
       `fhnEquilCurrent 0 (1/2)` is strictly increasing on `ℝ` (unique equilibrium for every `I`),
       and at `I = 0` the origin is unstable (`tr(J) > 0, det(J) > 0`) for all `τ > 1/2`.
    3. **Fig. 4–5 exact supercritical Hopf bifurcation** (`a = 0, b = 1/2, τ = 25/2`):
       At `x_1^H = 2√6/5`, `I_H = 66√6/125`, we have `tr(J_H) = 0`, `det(J_H) = (7/25)^2`,
       `fhnFirstLyapunov (1/2) (25/2) = -1/98 < 0` (supercritical), AND `I_H < 13/10 < 3/2`
       (quantitative precision audit of the paper's remark "around `I = 1.5`": at `I = 3/2`,
       the deterministic equilibrium already satisfies `x_1 > 1` and `tr(J) < 0`).
    4. **Deterministic stable-node regime for `I ≥ 2` (including `I = 2.4, 2.5` of Figs. 4C & 5C)**:
       Any equilibrium with `fhnEquilCurrent 0 (1/2) x_1 ≥ 2` satisfies `x_1 > 127/100`,
       `tr(J) < 0`, `det(J) > 0`, and `tr(J)^2 - 4 det(J) > 0` (two real negative eigenvalues,
       zero deterministic oscillation frequency).
    5. **Fig. 6 coherent-resonance bistability** (`a = 0, b = 2, I = 0, τ = 25/2`):
       Exact three equilibria `x_1 ∈ {0, ±√6/2}`: saddle at `(0, 0)` (`det(J) = -2/25 < 0`) and
       two symmetric stable foci at `(±√6/2, ±√6/4)` (`tr(J) = -33/50 < 0`, `det(J) = 4/25 > 0`,
       `disc(J) = -511/2500 < 0`). -/
theorem solution_fhn_equilibria_hopf_and_bistability :
    (∀ a b I tau x1 x2 : ℝ, b ≠ 0 → 0 < tau →
      (fhnDrift1 I x1 x2 = 0 ∧ fhnDrift2 a b tau x1 x2 = 0 ↔
        x2 = (x1 + a) / b ∧ I = fhnEquilCurrent a b x1)) ∧
    (∀ b tau x1 : ℝ,
      (fhnJac b tau x1).trace = 1 - x1 ^ 2 - b / tau ∧
      (fhnJac b tau x1).det = (1 - b + b * x1 ^ 2) / tau) ∧
    (∀ x y : ℝ, x < y → fhnEquilCurrent 0 (1 / 2) x < fhnEquilCurrent 0 (1 / 2) y) ∧
    (∀ tau : ℝ, 1 / 2 < tau →
      0 < (fhnJac (1 / 2) tau 0).trace ∧ 0 < (fhnJac (1 / 2) tau 0).det) ∧
    (let x1H := 2 * Real.sqrt 6 / 5
     let IH := 66 * Real.sqrt 6 / 125
     fhnEquilCurrent 0 (1 / 2) x1H = IH ∧
     (fhnJac (1 / 2) (25 / 2) x1H).trace = 0 ∧
     (fhnJac (1 / 2) (25 / 2) x1H).det = (7 / 25) ^ 2 ∧
     fhnFirstLyapunov (1 / 2) (25 / 2) = -(1 / 98) ∧
     IH < 13 / 10 ∧
     (∀ x1 : ℝ, fhnEquilCurrent 0 (1 / 2) x1 = 3 / 2 →
       1 < x1 ∧ (fhnJac (1 / 2) (25 / 2) x1).trace < 0)) ∧
    (∀ x1 : ℝ, 2 ≤ fhnEquilCurrent 0 (1 / 2) x1 →
      127 / 100 < x1 ∧
      (fhnJac (1 / 2) (25 / 2) x1).trace < 0 ∧
      0 < (fhnJac (1 / 2) (25 / 2) x1).det ∧
      0 < (fhnJac (1 / 2) (25 / 2) x1).trace ^ 2 - 4 * (fhnJac (1 / 2) (25 / 2) x1).det) ∧
    ((∀ x1 : ℝ, fhnEquilCurrent 0 2 x1 = 0 ↔
        x1 = 0 ∨ x1 = Real.sqrt 6 / 2 ∨ x1 = -(Real.sqrt 6 / 2)) ∧
     (fhnJac 2 (25 / 2) 0).det = -(2 / 25) ∧
     (∀ s : ℝ, s = Real.sqrt 6 / 2 ∨ s = -(Real.sqrt 6 / 2) →
       (fhnJac 2 (25 / 2) s).trace = -(33 / 50) ∧
       (fhnJac 2 (25 / 2) s).det = 4 / 25 ∧
       (fhnJac 2 (25 / 2) s).trace ^ 2 - 4 * (fhnJac 2 (25 / 2) s).det = -(511 / 2500))) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hmono : ∀ x y : ℝ, x < y → fhnEquilCurrent 0 (1 / 2) x < fhnEquilCurrent 0 (1 / 2) y := by
    intro x y hxy
    simp only [fhnEquilCurrent]
    have hdiff : (y ^ 3 / 3 + (1 / (1 / 2 : ℝ) - 1) * y + 0 / (1 / 2)) -
        (x ^ 3 / 3 + (1 / (1 / 2 : ℝ) - 1) * x + 0 / (1 / 2)) =
        (y - x) * ((y ^ 2 + x * y + x ^ 2) / 3 + 1) := by ring
    have hquad : 0 < (y ^ 2 + x * y + x ^ 2) / 3 + 1 := by
      have hsq : 0 ≤ (y + x / 2) ^ 2 + 3 / 4 * x ^ 2 := by positivity
      linarith
    have hpos : 0 < (y - x) * ((y ^ 2 + x * y + x ^ 2) / 3 + 1) :=
      mul_pos (sub_pos.mpr hxy) hquad
    linarith
  have hjac_tr : ∀ b tau x1 : ℝ, (fhnJac b tau x1).trace = 1 - x1 ^ 2 - b / tau := by
    intro b tau x1
    rw [Matrix.trace_fin_two]
    change (1 - x1 ^ 2) + -(b / tau) = 1 - x1 ^ 2 - b / tau
    ring
  have hjac_det : ∀ b tau x1 : ℝ, (fhnJac b tau x1).det = (1 - b + b * x1 ^ 2) / tau := by
    intro b tau x1
    simp only [fhnJac, Matrix.det_fin_two_of]
    ring
  refine ⟨?_, fun b tau x1 => ⟨hjac_tr b tau x1, hjac_det b tau x1⟩, hmono, ?_, ?_, ?_, ?_⟩
  · intro a b I tau x1 x2 hb htau
    have htaune : tau ≠ 0 := ne_of_gt htau
    simp only [fhnDrift1, fhnDrift2, fhnEquilCurrent]
    constructor
    · rintro ⟨h1, h2⟩
      have hx2 : x2 = (x1 + a) / b := by
        have hnum : x1 + a - b * x2 = 0 := (div_eq_zero_iff.mp h2).resolve_right htaune
        field_simp [hb]
        linarith
      refine ⟨hx2, ?_⟩
      rw [hx2] at h1
      field_simp [hb] at h1 ⊢
      linarith
    · rintro ⟨hx2, hI⟩
      rw [hx2, hI]
      constructor
      · field_simp [hb]; ring
      · field_simp [hb, htaune]; ring
  · intro tau htau
    have htau_pos : 0 < tau := by linarith
    rw [hjac_tr, hjac_det]
    constructor
    · have hlt : (1 / 2 : ℝ) / tau < 1 := (div_lt_one htau_pos).mpr htau
      linarith
    · have hrew : (1 - (1 / 2 : ℝ) + 1 / 2 * 0 ^ 2) / tau = (1 / 2) / tau := by ring
      rw [hrew]
      exact div_pos (by norm_num) htau_pos
  · dsimp only
    have hx1H_sq : (2 * Real.sqrt 6 / 5) ^ 2 = 24 / 25 := by
      calc (2 * Real.sqrt 6 / 5) ^ 2 = 4 * Real.sqrt 6 ^ 2 / 25 := by ring
        _ = 4 * 6 / 25 := by rw [hsq6]
        _ = 24 / 25 := by norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fhnEquilCurrent]
      calc (2 * Real.sqrt 6 / 5) ^ 3 / 3 + (1 / (1 / 2 : ℝ) - 1) * (2 * Real.sqrt 6 / 5) +
            0 / (1 / 2)
          = (2 * Real.sqrt 6 / 5) * ((2 * Real.sqrt 6 / 5) ^ 2 / 3 + 1) := by ring
        _ = (2 * Real.sqrt 6 / 5) * ((24 / 25) / 3 + 1) := by rw [hx1H_sq]
        _ = 66 * Real.sqrt 6 / 125 := by ring
    · rw [hjac_tr, hx1H_sq]; norm_num
    · rw [hjac_det, hx1H_sq]; norm_num
    · simp only [fhnFirstLyapunov]; norm_num
    · have hsq_lt : (66 * Real.sqrt 6 / 125) ^ 2 < (13 / 10 : ℝ) ^ 2 := by
        calc (66 * Real.sqrt 6 / 125) ^ 2 = 4356 * Real.sqrt 6 ^ 2 / 15625 := by ring
          _ = 4356 * 6 / 15625 := by rw [hsq6]
          _ < (13 / 10 : ℝ) ^ 2 := by norm_num
      nlinarith
    · intro x1 hx1
      have h1lt : 1 < x1 := by
        by_contra hle
        push Not at hle
        have hI1 : fhnEquilCurrent 0 (1 / 2) 1 = 4 / 3 := by
          simp only [fhnEquilCurrent]; norm_num
        have hleI : fhnEquilCurrent 0 (1 / 2) x1 ≤ fhnEquilCurrent 0 (1 / 2) 1 := by
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact le_of_lt (hmono x1 1 hlt)
          · exact le_rfl
        linarith
      refine ⟨h1lt, ?_⟩
      rw [hjac_tr]
      nlinarith
  · intro x1 hI2
    have hx1_gt : 127 / 100 < x1 := by
      by_contra hle
      push Not at hle
      have hval : fhnEquilCurrent 0 (1 / 2) (127 / 100) < 2 := by
        simp only [fhnEquilCurrent]; norm_num
      have hleI : fhnEquilCurrent 0 (1 / 2) x1 ≤ fhnEquilCurrent 0 (1 / 2) (127 / 100) := by
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact le_of_lt (hmono x1 (127 / 100) hlt)
        · exact le_rfl
      linarith
    have htr : (fhnJac (1 / 2) (25 / 2) x1).trace = 24 / 25 - x1 ^ 2 := by
      rw [hjac_tr]; ring
    have hdet : (fhnJac (1 / 2) (25 / 2) x1).det = (1 + x1 ^ 2) / 25 := by
      rw [hjac_det]; ring
    have hx1sq : (127 / 100 : ℝ) ^ 2 < x1 ^ 2 := by nlinarith
    refine ⟨hx1_gt, ?_, ?_, ?_⟩
    · rw [htr]; nlinarith
    · rw [hdet]; positivity
    · rw [htr, hdet]
      have hfac : (24 / 25 - x1 ^ 2) ^ 2 - 4 * ((1 + x1 ^ 2) / 25) =
          (x1 ^ 2 - 26 / 25) ^ 2 - 200 / 625 := by ring
      rw [hfac]
      have hdiff_gt : (127 / 100 : ℝ) ^ 2 - 26 / 25 < x1 ^ 2 - 26 / 25 := by linarith
      have hdiff_pos : 0 < (127 / 100 : ℝ) ^ 2 - 26 / 25 := by norm_num
      nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · intro x1
      simp only [fhnEquilCurrent]
      have hfac : x1 ^ 3 / 3 + (1 / (2 : ℝ) - 1) * x1 + 0 / 2 =
          (1 / 3 : ℝ) * x1 * (x1 - Real.sqrt 6 / 2) * (x1 + Real.sqrt 6 / 2) := by
        have h1 : (Real.sqrt 6 / 2) ^ 2 = 3 / 2 := by
          calc (Real.sqrt 6 / 2) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
            _ = 6 / 4 := by rw [hsq6]
            _ = 3 / 2 := by norm_num
        calc x1 ^ 3 / 3 + (1 / (2 : ℝ) - 1) * x1 + 0 / 2
            = (1 / 3 : ℝ) * x1 * (x1 ^ 2 - 3 / 2) := by ring
          _ = (1 / 3 : ℝ) * x1 * (x1 ^ 2 - (Real.sqrt 6 / 2) ^ 2) := by rw [h1]
          _ = (1 / 3 : ℝ) * x1 * (x1 - Real.sqrt 6 / 2) * (x1 + Real.sqrt 6 / 2) := by ring
      rw [hfac]
      constructor
      · intro h0
        rcases mul_eq_zero.mp h0 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · rcases mul_eq_zero.mp h1 with hc | hx
            · norm_num at hc
            · exact Or.inl hx
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (by linarith))
      · rintro (rfl | rfl | rfl) <;> ring
    · rw [hjac_det]; norm_num
    · intro s hs
      have hssq : s ^ 2 = 3 / 2 := by
        rcases hs with rfl | rfl
        · calc (Real.sqrt 6 / 2) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
            _ = 6 / 4 := by rw [hsq6]
            _ = 3 / 2 := by norm_num
        · calc (-(Real.sqrt 6 / 2)) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
            _ = 6 / 4 := by rw [hsq6]
            _ = 3 / 2 := by norm_num
      have htr : (fhnJac 2 (25 / 2) s).trace = -(33 / 50) := by
        rw [hjac_tr, hssq]; norm_num
      have hdet : (fhnJac 2 (25 / 2) s).det = 4 / 25 := by
        rw [hjac_det, hssq]; norm_num
      refine ⟨htr, hdet, ?_⟩
      rw [htr, hdet]
      norm_num

/-! ### Solution 6: Exact 2D Linear Langevin Covariance, Local Mean Velocity & Ref. 8 Recovery -/

/-- Solution 6 (Exact 2D Linear Langevin Limit & Recovery of Ref. 8):
    For any 2D linear Langevin system `dx_t = A x_t dt + √(2 T) dB_t` with Hurwitz-stable drift
    `A = !![a11, a12; a21, a22]` (`tr_A = a11 + a22 < 0`, `det_A = a11 a22 - a12 a21 > 0`) and
    noise strength `T > 0`, let `Σ = lin2DCov a11 a12 a21 a22 T` and `B = lin2DVelMat a11 a12 a21 a22`:
    1. `Σ` is symmetric positive definite (`Σ^⊤ = Σ`, `tr(Σ) > 0`, `det(Σ) > 0`) and solves the
       exact Lyapunov equation `A Σ + Σ A^⊤ = -2 T I_2`.
    2. `B` satisfies `B Σ = A Σ + T I_2` (so `B = A + T Σ^{-1}` is the exact steady-state local
       mean velocity matrix) and skew-adjointness `B Σ + Σ B^⊤ = 0` (preserving `N(0, Σ)`).
    3. `tr(B) = 0`, `det(B) = ω_LSA^2 = (a12 - a21)^2 det_A / (tr_A^2 + (a12 - a21)^2)`, and
       `B^2 = -ω_LSA^2 I_2`.
    4. Exact housekeeping EPR `σ^{hk} = (1/T) tr(B^⊤ B Σ) = (a12 - a21)^2 / (-tr_A)` (independent
       of `T`), recovering Eq. [10] identically via `ω_LSA^2 * (tr(Σ) / T) = σ^{hk}`.
    5. `0 < ω_LSA^2 ↔ a12 ≠ a21`: strictly positive steady-state probability circulation occurs
       iff detailed balance is broken, regardless of whether `A` has real or complex eigenvalues. -/
theorem solution_linear_2d_langevin_koopman_exact (a11 a12 a21 a22 T : ℝ)
    (htr : lin2DTrace a11 a22 < 0)
    (hdet : 0 < lin2DDet a11 a12 a21 a22)
    (hT : 0 < T) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a11, a12; a21, a22]
    let Sig := lin2DCov a11 a12 a21 a22 T
    let B := lin2DVelMat a11 a12 a21 a22
    let om2 := lin2DOmegaLSASq a11 a12 a21 a22
    let sigHK := lin2DHousekeepingEPR a11 a12 a21 a22
    A * Sig + Sig * A.transpose = -(2 * T) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Sig.transpose = Sig ∧
    0 < Sig.trace ∧
    0 < Sig.det ∧
    B * Sig = A * Sig + T • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    B * Sig + Sig * B.transpose = 0 ∧
    B.trace = 0 ∧
    B.det = om2 ∧
    B * B = -om2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (B.transpose * B * Sig).trace / T = sigHK ∧
    om2 * (Sig.trace / T) = sigHK ∧
    (0 < om2 ↔ a12 ≠ a21) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![a11, a12; a21, a22]
  set Sig := lin2DCov a11 a12 a21 a22 T
  set B := lin2DVelMat a11 a12 a21 a22
  set om2 := lin2DOmegaLSASq a11 a12 a21 a22
  set sigHK := lin2DHousekeepingEPR a11 a12 a21 a22
  have htr' : a11 + a22 < 0 := htr
  have hdet' : 0 < a11 * a22 - a12 * a21 := hdet
  have htr_ne : a11 + a22 ≠ 0 := ne_of_lt htr'
  have hdet_ne : a11 * a22 - a12 * a21 ≠ 0 := ne_of_gt hdet'
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hnorm_pos : 0 < (a11 + a22) ^ 2 + (a12 - a21) ^ 2 := by
    have h1 : 0 < (a11 + a22) ^ 2 := sq_pos_of_ne_zero htr_ne
    have h2 : 0 ≤ (a12 - a21) ^ 2 := sq_nonneg _
    linarith
  have hnorm_ne : (a11 + a22) ^ 2 + (a12 - a21) ^ 2 ≠ 0 := ne_of_gt hnorm_pos
  have hSig_tr : Sig.trace =
      T * ((a11 + a22) ^ 2 + (a12 - a21) ^ 2) / (-(a11 + a22) * (a11 * a22 - a12 * a21)) := by
    rw [Matrix.trace_fin_two]
    have h00 : Sig 0 0 = -T * ((a11 * a22 - a12 * a21) + a12 ^ 2 + a22 ^ 2) /
        ((a11 + a22) * (a11 * a22 - a12 * a21)) := rfl
    have h11 : Sig 1 1 = -T * ((a11 * a22 - a12 * a21) + a11 ^ 2 + a21 ^ 2) /
        ((a11 + a22) * (a11 * a22 - a12 * a21)) := rfl
    rw [h00, h11]
    field_simp [htr_ne, hdet_ne]
    ring
  have hSig_det : Sig.det =
      T ^ 2 * ((a11 + a22) ^ 2 + (a12 - a21) ^ 2) /
        ((a11 + a22) ^ 2 * (a11 * a22 - a12 * a21)) := by
    simp only [Sig, lin2DCov, lin2DTrace, lin2DDet, Matrix.det_fin_two_of]
    field_simp [htr_ne, hdet_ne]
    ring
  have hA00 : A 0 0 = a11 := rfl
  have hA01 : A 0 1 = a12 := rfl
  have hA10 : A 1 0 = a21 := rfl
  have hA11 : A 1 1 = a22 := rfl
  have hS00 : Sig 0 0 = -T * ((a11 * a22 - a12 * a21) + a12 ^ 2 + a22 ^ 2) /
      ((a11 + a22) * (a11 * a22 - a12 * a21)) := rfl
  have hS01 : Sig 0 1 = T * (a11 * a12 + a21 * a22) /
      ((a11 + a22) * (a11 * a22 - a12 * a21)) := rfl
  have hS10 : Sig 1 0 = T * (a11 * a12 + a21 * a22) /
      ((a11 + a22) * (a11 * a22 - a12 * a21)) := rfl
  have hS11 : Sig 1 1 = -T * ((a11 * a22 - a12 * a21) + a11 ^ 2 + a21 ^ 2) /
      ((a11 + a22) * (a11 * a22 - a12 * a21)) := rfl
  have hB00 : B 0 0 = (a12 - a21) * (a11 * a12 + a21 * a22) /
      ((a11 + a22) ^ 2 + (a12 - a21) ^ 2) := rfl
  have hB01 : B 0 1 = (a12 - a21) * ((a11 * a22 - a12 * a21) + a12 ^ 2 + a22 ^ 2) /
      ((a11 + a22) ^ 2 + (a12 - a21) ^ 2) := rfl
  have hB10 : B 1 0 = -(a12 - a21) * ((a11 * a22 - a12 * a21) + a11 ^ 2 + a21 ^ 2) /
      ((a11 + a22) ^ 2 + (a12 - a21) ^ 2) := rfl
  have hB11 : B 1 1 = -(a12 - a21) * (a11 * a12 + a21 * a22) /
      ((a11 + a22) ^ 2 + (a12 - a21) ^ 2) := rfl
  have hI00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have hI01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have hI10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have hI11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Lyapunov equation
    set d := (a11 + a22) * (a11 * a22 - a12 * a21)
    have hden : d ≠ 0 := mul_ne_zero htr_ne hdet_ne
    apply mat2_ext <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, hA00, hA01, hA10, hA11, hS00, hS01,
        hS10, hS11, hI00, hI01, hI10, hI11] <;>
      (field_simp [hden]; dsimp only [d]; ring)
  · -- Symmetry of Sigma
    apply mat2_ext <;>
      simp only [Matrix.transpose_apply, hS00, hS01, hS10, hS11]
  · -- tr(Sigma) > 0
    rw [hSig_tr]
    have hneg_tr : 0 < -(a11 + a22) := by linarith
    exact div_pos (mul_pos hT hnorm_pos) (mul_pos hneg_tr hdet')
  · -- det(Sigma) > 0
    rw [hSig_det]
    have htr2 : 0 < (a11 + a22) ^ 2 := sq_pos_of_ne_zero htr_ne
    exact div_pos (mul_pos (sq_pos_of_pos hT) hnorm_pos) (mul_pos htr2 hdet')
  · -- B * Sigma = A * Sigma + T * I
    apply mat2_ext <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, hA00, hA01, hA10, hA11, hS00, hS01, hS10, hS11,
        hB00, hB01, hB10, hB11, hI00, hI01, hI10, hI11] <;>
      (field_simp [htr_ne, hdet_ne, hnorm_ne]; ring)
  · -- B * Sigma + Sigma * B^T = 0
    apply mat2_ext <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_two, hS00, hS01, hS10, hS11, hB00, hB01, hB10, hB11] <;>
      (field_simp [htr_ne, hdet_ne, hnorm_ne]; ring)
  · -- tr(B) = 0
    rw [Matrix.trace_fin_two, hB00, hB11]
    ring
  · -- det(B) = om2
    simp only [B, om2, lin2DVelMat, lin2DOmegaLSASq, lin2DTrace, lin2DDet, lin2DAsym,
      Matrix.det_fin_two_of]
    field_simp [hnorm_ne]
    ring
  · -- B^2 = -om2 * I
    apply mat2_ext <;>
      simp only [om2, lin2DOmegaLSASq, lin2DTrace, lin2DDet, lin2DAsym, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, hB00, hB01, hB10,
        hB11, hI00, hI01, hI10, hI11] <;>
      (field_simp [hnorm_ne]; ring)
  · -- (1/T) tr(B^T B Sigma) = sigHK
    rw [Matrix.trace_fin_two]
    simp only [sigHK, lin2DHousekeepingEPR, lin2DTrace, lin2DAsym, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, hS00, hS01, hS10, hS11, hB00, hB01, hB10, hB11]
    field_simp [htr_ne, hdet_ne, hnorm_ne, hT_ne]
    ring
  · -- om2 * (tr(Sigma) / T) = sigHK
    rw [hSig_tr]
    simp only [om2, sigHK, lin2DOmegaLSASq, lin2DHousekeepingEPR, lin2DTrace, lin2DDet, lin2DAsym]
    field_simp [htr_ne, hdet_ne, hnorm_ne, hT_ne]
  · -- 0 < om2 ↔ a12 ≠ a21
    simp only [om2, lin2DOmegaLSASq, lin2DTrace, lin2DDet, lin2DAsym]
    constructor
    · intro hpos heq
      rw [heq, sub_self, zero_pow (by norm_num), zero_mul, zero_div] at hpos
      exact lt_irrefl 0 hpos
    · intro hne
      have hsq : 0 < (a12 - a21) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      exact div_pos (mul_pos hsq hdet') hnorm_pos

/-! ### Solution 7: Weak-Noise FHN Diffusion-Induced Circulation & Coherent-Resonance Exact Values -/

/-- Solution 7 (Weak-Noise Linearized FHN Circulation, Monotonicity & Coherent-Resonance Values):
    Specializing Solution 6 to the FitzHugh–Nagumo Jacobian `fhnJac b tau x1` at any stable fixed
    point (`τ > 0`, `tr(J) < 0`, `det(J) > 0`):
    1. `lin2DHousekeepingEPR = fhnLinearEPR b tau x1 > 0` and
       `lin2DOmegaLSASq = fhnLinearOmegaLSASq b tau x1 > 0` unconditionally (since `a12 - a21 =
       -(1 + 1/τ) ≠ 0`), proving strictly positive diffusion-induced circulation even in the
       deterministic stable-node regime (`I = 2.4, 2.5` of Figs. 4C & 5C).
    2. `fhnLinearEPR b tau` is strictly decreasing as `x1^2` increases along the stable branch
       (explaining monotonic decay of `σ^{hk}` past the Hopf bifurcation in Fig. 4B).
    3. At the Fig. 6 coherent-resonance stable foci (`b = 2, τ = 25/2, x1 = ±√6/2`), the exact
       weak-noise values are `σ^{hk}_{lin} = 486/275` and `ω_LSA^2 = 1296/11125`. -/
theorem solution_fhn_weak_noise_circulation :
    (∀ b tau x1 : ℝ, 0 < tau →
      1 - x1 ^ 2 - b / tau < 0 → 0 < (1 - b + b * x1 ^ 2) / tau →
      lin2DHousekeepingEPR (1 - x1 ^ 2) (-1) (1 / tau) (-(b / tau)) = fhnLinearEPR b tau x1 ∧
      lin2DOmegaLSASq (1 - x1 ^ 2) (-1) (1 / tau) (-(b / tau)) = fhnLinearOmegaLSASq b tau x1 ∧
      0 < fhnLinearEPR b tau x1 ∧
      0 < fhnLinearOmegaLSASq b tau x1) ∧
    (∀ b tau x1 y1 : ℝ, 0 < tau →
      0 < tau * x1 ^ 2 + b - tau → x1 ^ 2 < y1 ^ 2 →
      fhnLinearEPR b tau y1 < fhnLinearEPR b tau x1) ∧
    (∀ s : ℝ, s = Real.sqrt 6 / 2 ∨ s = -(Real.sqrt 6 / 2) →
      fhnLinearEPR 2 (25 / 2) s = 486 / 275 ∧
      fhnLinearOmegaLSASq 2 (25 / 2) s = 1296 / 11125) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro b tau x1 htau htr hdet
    have htaune : tau ≠ 0 := ne_of_gt htau
    have htr_tau : 0 < tau * x1 ^ 2 + b - tau := by
      have h1 : 0 < tau * (-(1 - x1 ^ 2 - b / tau)) := mul_pos htau (by linarith)
      have h2 : tau * (-(1 - x1 ^ 2 - b / tau)) = tau * x1 ^ 2 + b - tau := by
        field_simp [htaune]; ring
      linarith
    have hdet_tau : 0 < 1 - b + b * x1 ^ 2 := by
      have h1 := mul_pos htau hdet
      have h2 : tau * ((1 - b + b * x1 ^ 2) / tau) = 1 - b + b * x1 ^ 2 := by
        field_simp [htaune]
      linarith
    have htr_ne : -(1 - x1 ^ 2 + -(b / tau)) ≠ 0 := by linarith
    have hsum_pos : 0 < (tau * x1 ^ 2 + b - tau) ^ 2 + (tau + 1) ^ 2 := by positivity
    have hsum_ne : (tau * x1 ^ 2 + b - tau) ^ 2 + (tau + 1) ^ 2 ≠ 0 := ne_of_gt hsum_pos
    have hdenom_ne : (1 - x1 ^ 2 + -(b / tau)) ^ 2 + (-1 - 1 / tau) ^ 2 ≠ 0 := by
      have hpos : 0 < (-1 - 1 / tau) ^ 2 := by
        have hlt : -1 - 1 / tau < 0 := by
          have : 0 < 1 / tau := div_pos one_pos htau
          linarith
        exact sq_pos_of_neg hlt
      linarith [sq_nonneg (1 - x1 ^ 2 + -(b / tau))]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [lin2DHousekeepingEPR, lin2DAsym, lin2DTrace, fhnLinearEPR]
      rw [div_eq_div_iff htr_ne (mul_ne_zero htaune (ne_of_gt htr_tau))]
      field_simp [htaune]
      ring
    · simp only [lin2DOmegaLSASq, lin2DAsym, lin2DTrace, lin2DDet, fhnLinearOmegaLSASq]
      rw [div_eq_div_iff hdenom_ne (mul_ne_zero htaune hsum_ne)]
      field_simp [htaune]
      ring
    · simp only [fhnLinearEPR]
      have hnum : 0 < (tau + 1) ^ 2 := by positivity
      exact div_pos hnum (mul_pos htau htr_tau)
    · simp only [fhnLinearOmegaLSASq]
      have hnum : 0 < (tau + 1) ^ 2 * (1 - b + b * x1 ^ 2) :=
        mul_pos (by positivity) hdet_tau
      exact div_pos hnum (mul_pos htau hsum_pos)
  · intro b tau x1 y1 htau hxpos hlt
    simp only [fhnLinearEPR]
    have hnum : 0 < (tau + 1) ^ 2 := by positivity
    have hdx : 0 < tau * (tau * x1 ^ 2 + b - tau) := mul_pos htau hxpos
    have htau2 : 0 < tau ^ 2 := sq_pos_of_pos htau
    have hdy_gt : tau * (tau * x1 ^ 2 + b - tau) < tau * (tau * y1 ^ 2 + b - tau) := by
      have hdiff : tau * (tau * y1 ^ 2 + b - tau) - tau * (tau * x1 ^ 2 + b - tau) =
          tau ^ 2 * (y1 ^ 2 - x1 ^ 2) := by ring
      have hpos : 0 < tau ^ 2 * (y1 ^ 2 - x1 ^ 2) := mul_pos htau2 (sub_pos.mpr hlt)
      linarith
    exact div_lt_div_of_pos_left hnum hdx hdy_gt
  · intro s hs
    have hssq : s ^ 2 = 3 / 2 := by
      rcases hs with rfl | rfl
      · calc (Real.sqrt 6 / 2) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
          _ = 6 / 4 := by rw [hsq6]
          _ = 3 / 2 := by norm_num
      · calc (-(Real.sqrt 6 / 2)) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
          _ = 6 / 4 := by rw [hsq6]
          _ = 3 / 2 := by norm_num
    constructor
    · simp only [fhnLinearEPR, hssq]; norm_num
    · simp only [fhnLinearOmegaLSASq, hssq]; norm_num

/-! ### Solution 8: PiDMD Stationarity Unitarity & Empirical Ensemble Estimator (Eqs. [14]–[16]) -/

/-- Solution 8 (Materials & Methods, P[70] & Eqs. [14]–[16] — PiDMD Unitarity & Empirical EPR):
    1. **Stationarity under whitening**: If `c ≠ 0` and `c I = L (c I) L^*`, then `L L^* = I`.
    2. **Unit-modulus spectrum of unitary Koopman matrices**: If `L^* L = I` and `L v = μ • v`
       with nonzero vector `v` (`∑_i |v_i|^2 > 0`), then `|μ|^2 = 1` (ensuring purely imaginary
       Koopman generator eigenvalues `λ = (1/Δs) ln μ`).
    3. **Empirical ensemble estimator (Eqs. [14]–[16])**: For `N > 0` Monte Carlo trajectories
       with nonnegative modal intensities `J n k ≥ 0`, `ensembleEmpiricalEPR r χ J ≥ 0`, and
       every reindexed mode `(n, k)` with `χ n k ≠ 0` satisfies the empirical trade-off bound
       `J n k / N ≤ ensembleEmpiricalEPR r χ J / (2π χ_{n,k})^2`. -/
theorem solution_pidmd_unitarity_and_empirical_epr :
    (∀ {m : ℕ} (c : ℂ) (L : Matrix (Fin m) (Fin m) ℂ),
      c ≠ 0 →
      c • (1 : Matrix (Fin m) (Fin m) ℂ) = L * (c • (1 : Matrix (Fin m) (Fin m) ℂ)) * L.conjTranspose →
      L * L.conjTranspose = 1) ∧
    (∀ {m : ℕ} (L : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) (μ : ℂ),
      L.conjTranspose * L = 1 →
      L.mulVec v = μ • v →
      (0 : ℝ) < ∑ i : Fin m, Complex.normSq (v i) →
      Complex.normSq μ = 1) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (r : Fin N → ℕ)
      (χ J : (n : Fin N) → Fin (r n) → ℝ),
      (∀ n k, 0 ≤ J n k) →
      0 ≤ ensembleEmpiricalEPR r χ J ∧
      ∀ (n : Fin N) (k : Fin (r n)), χ n k ≠ 0 →
        J n k / (N : ℝ) ≤ ensembleEmpiricalEPR r χ J / (2 * Real.pi * χ n k) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m c L hc hstat
    have hmul : L * (c • (1 : Matrix (Fin m) (Fin m) ℂ)) * L.conjTranspose =
        c • (L * L.conjTranspose) := by
      simp
    rw [hmul] at hstat
    exact smul_right_injective (Matrix (Fin m) (Fin m) ℂ) hc hstat.symm
  · intro m L v μ hunit heig hvpos
    have hnorm_eq :
        ∑ i : Fin m, starRingEnd ℂ (L.mulVec v i) * (L.mulVec v i) =
        ∑ j : Fin m, starRingEnd ℂ (v j) * v j := by
      have hlhs : ∑ i : Fin m, starRingEnd ℂ (L.mulVec v i) * (L.mulVec v i) =
          dotProduct (star v) ((L.conjTranspose * L).mulVec v) := by
        rw [← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          Complex.star_def]
        calc ∑ i : Fin m, starRingEnd ℂ (∑ j : Fin m, L i j * v j) * (∑ k : Fin m, L i k * v k)
            = ∑ i : Fin m, ∑ j : Fin m,
                starRingEnd ℂ (v j) * starRingEnd ℂ (L i j) * (∑ k : Fin m, L i k * v k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]; ring
          _ = ∑ j : Fin m, ∑ i : Fin m,
                starRingEnd ℂ (v j) * (starRingEnd ℂ (L i j) * (∑ k : Fin m, L i k * v k)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j : Fin m,
                starRingEnd ℂ (v j) * ∑ i : Fin m,
                  starRingEnd ℂ (L i j) * ∑ k : Fin m, L i k * v k := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hlhs, hunit, Matrix.one_mulVec]
      simp [dotProduct, Pi.star_apply]
    rw [heig] at hnorm_eq
    have hpull : ∑ i : Fin m, starRingEnd ℂ ((μ • v) i) * (μ • v) i =
        (Complex.normSq μ : ℂ) * ∑ i : Fin m, (Complex.normSq (v i) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      have hμ : starRingEnd ℂ μ * μ = (Complex.normSq μ : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj μ
      have hvi : starRingEnd ℂ (v i) * v i = (Complex.normSq (v i) : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj (v i)
      calc starRingEnd ℂ μ * starRingEnd ℂ (v i) * (μ * v i)
          = (starRingEnd ℂ μ * μ) * (starRingEnd ℂ (v i) * v i) := by ring
        _ = (Complex.normSq μ : ℂ) * (Complex.normSq (v i) : ℂ) := by rw [hμ, hvi]
    have hrhs : ∑ j : Fin m, starRingEnd ℂ (v j) * v j =
        ∑ j : Fin m, (Complex.normSq (v j) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]; exact Complex.mul_conj (v j)
    rw [hpull, hrhs] at hnorm_eq
    have hre := congr_arg Complex.re hnorm_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    have hsum_ne : (∑ i : Fin m, Complex.normSq (v i)) ≠ 0 := ne_of_gt hvpos
    nlinarith
  · intro N hN r χ J hJnn
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm_nn : ∀ n k, 0 ≤ koopmanEPRContrib (χ n k) (J n k) := by
      intro n k
      simp only [koopmanEPRContrib]
      have hJ := hJnn n k
      positivity
    have htraj_nn : ∀ n : Fin N, 0 ≤ ∑ k : Fin (r n), koopmanEPRContrib (χ n k) (J n k) :=
      fun n => Finset.sum_nonneg fun k _ => hterm_nn n k
    refine ⟨?_, ?_⟩
    · simp only [ensembleEmpiricalEPR]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => htraj_nn n)
    · intro n k hχne
      have h1 : koopmanEPRContrib (χ n k) (J n k) ≤
          ∑ k' : Fin (r n), koopmanEPRContrib (χ n k') (J n k') :=
        Finset.single_le_sum (fun k' _ => hterm_nn n k') (Finset.mem_univ k)
      have h2 : ∑ k' : Fin (r n), koopmanEPRContrib (χ n k') (J n k') ≤
          ∑ n' : Fin N, ∑ k' : Fin (r n'), koopmanEPRContrib (χ n' k') (J n' k') :=
        Finset.single_le_sum (fun n' _ => htraj_nn n') (Finset.mem_univ n)
      have h3 : koopmanEPRContrib (χ n k) (J n k) / (N : ℝ) ≤ ensembleEmpiricalEPR r χ J := by
        simp only [ensembleEmpiricalEPR]
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_trans h1 h2) (le_of_lt hNpos)
      have hdenom : 0 < (2 * Real.pi * χ n k) ^ 2 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        exact sq_pos_of_ne_zero (mul_ne_zero (by positivity) hχne)
      rw [le_div_iff₀ hdenom]
      have hrew : J n k / (N : ℝ) * (2 * Real.pi * χ n k) ^ 2 =
          koopmanEPRContrib (χ n k) (J n k) / (N : ℝ) := by
        simp only [koopmanEPRContrib]
        ring
      linarith

end BioProblems.KoopmanHousekeepingFHN
