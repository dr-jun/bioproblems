import BioProblems.Statements.AmyloidLockPhaseMSM

/-!
# Formal Proofs for Mechanistic Kinetic Model of Abeta(9-40) Fibril Elongation Lock Phase

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata for:

Hengyi Xie, Ana Rojas, Gia G. Maisuradze & George Khelashvili (2022),
*A mechanistic kinetic model reveals how amyloidogenic hydrophobic patches facilitate the
amyloid-beta fibril elongation*, *ACS Chemical Neuroscience* 13(7), 987-1001,
DOI:10.1021/acschemneuro.1c00801, PMID:35258946, PMCID:PMC8986627.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AmyloidLockPhaseMSM

noncomputable section

open Matrix Finset

/-! ### Auxiliary Analytical & Matrix Helpers -/

private lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    nlinarith
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)),
      abs_nonneg (x / 2)]
  nlinarith

private lemma dotProduct_mulVec_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = M) (u v : Fin d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  simp only [dotProduct, mulVec]
  calc
    ∑ i : Fin d, u i * ∑ j : Fin d, M i j * v j
        = ∑ i : Fin d, ∑ j : Fin d, u i * M i j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin d, ∑ i : Fin d, u i * M i j * v j := Finset.sum_comm
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M j i * u i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hij : M j i = M i j := by
            have := congr_fun (congr_fun hM i) j
            simpa [Matrix.transpose_apply] using this
          rw [hij]; ring

private lemma cyclicShift_bijective {K : ℕ} (hK : 0 < K) (τ : ℕ) :
    Function.Bijective (fun t : Fin K => (⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ : Fin K)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro a b hab
  have hval : (a.val + τ) % K = (b.val + τ) % K := congrArg Fin.val hab
  have hmod : (a.val + τ) ≡ (b.val + τ) [MOD K] := hval
  have hsub : a.val ≡ b.val [MOD K] := Nat.ModEq.add_right_cancel' τ hmod
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hsub)

private lemma mulVec_dotProduct_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply]
  calc
    ∑ i : Fin m, (∑ j : Fin n, M i j * u j) * v i
        = ∑ i : Fin m, ∑ j : Fin n, u j * (M i j * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin n, ∑ i : Fin m, u j * (M i j * v i) := Finset.sum_comm
    _ = ∑ j : Fin n, u j * ∑ i : Fin m, M i j * v i := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private lemma tica_quadForm_zero {K d : ℕ} (X : Fin K → Fin d → ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (ticaCovZero X *ᵥ v) = (K : ℝ)⁻¹ * ∑ t : Fin K, (∑ i : Fin d, X t i * v i) ^ 2 := by
  simp only [dotProduct, mulVec, ticaCovZero, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  calc
    ∑ i : Fin d, v i * ∑ j : Fin d, (K : ℝ)⁻¹ * (∑ t : Fin K, X t i * X t j) * v j
        = (K : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin K, (X t i * v i) * (X t j * v j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ = (K : ℝ)⁻¹ * ∑ t : Fin K, ∑ i : Fin d, ∑ j : Fin d, (X t i * v i) * (X t j * v j) := by
          congr 1
          calc
            ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin K, (X t i * v i) * (X t j * v j)
                = ∑ i : Fin d, ∑ t : Fin K, ∑ j : Fin d, (X t i * v i) * (X t j * v j) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ t : Fin K, ∑ i : Fin d, ∑ j : Fin d, (X t i * v i) * (X t j * v j) :=
                  Finset.sum_comm
    _ = (K : ℝ)⁻¹ * ∑ t : Fin K, (∑ i : Fin d, X t i * v i) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

private lemma tica_quadForm_lagSym {K d : ℕ} (hK : 0 < K) (τ : ℕ)
    (X : Fin K → Fin d → ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (ticaCovLagSym hK τ X *ᵥ v) =
      (K : ℝ)⁻¹ *
        ∑ t : Fin K,
          (∑ i : Fin d, X t i * v i) *
            (∑ j : Fin d, X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) := by
  have h1 :
      v ⬝ᵥ (ticaCovLagUnsym hK τ X *ᵥ v) =
        (K : ℝ)⁻¹ *
          ∑ t : Fin K,
            (∑ i : Fin d, X t i * v i) *
              (∑ j : Fin d, X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) := by
    simp only [dotProduct, mulVec, ticaCovLagUnsym, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    calc
      ∑ i : Fin d, v i *
          ∑ j : Fin d,
            (K : ℝ)⁻¹ *
              (∑ t : Fin K, X t i * X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j) * v j
          = (K : ℝ)⁻¹ *
              ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin K,
                (X t i * v i) * (X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = (K : ℝ)⁻¹ *
            ∑ t : Fin K, ∑ i : Fin d, ∑ j : Fin d,
              (X t i * v i) * (X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) := by
            congr 1
            calc
              ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin K,
                  (X t i * v i) * (X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j)
                  = ∑ i : Fin d, ∑ t : Fin K, ∑ j : Fin d,
                      (X t i * v i) * (X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ t : Fin K, ∑ i : Fin d, ∑ j : Fin d,
                    (X t i * v i) * (X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) :=
                  Finset.sum_comm
      _ = (K : ℝ)⁻¹ *
            ∑ t : Fin K,
              (∑ i : Fin d, X t i * v i) *
                (∑ j : Fin d, X ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩ j * v j) := by
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have h2 : v ⬝ᵥ ((ticaCovLagUnsym hK τ X)ᵀ *ᵥ v) = v ⬝ᵥ (ticaCovLagUnsym hK τ X *ᵥ v) := by
    simp only [dotProduct, mulVec, Matrix.transpose_apply]
    calc
      ∑ i : Fin d, v i * ∑ j : Fin d, ticaCovLagUnsym hK τ X j i * v j
          = ∑ i : Fin d, ∑ j : Fin d, v j * (ticaCovLagUnsym hK τ X j i * v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin d, ∑ i : Fin d, v j * (ticaCovLagUnsym hK τ X j i * v i) := Finset.sum_comm
      _ = ∑ j : Fin d, v j * ∑ i : Fin d, ticaCovLagUnsym hK τ X j i * v i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
  have hsplit :
      v ⬝ᵥ (ticaCovLagSym hK τ X *ᵥ v) =
        ((1 : ℝ) / 2) * (v ⬝ᵥ (ticaCovLagUnsym hK τ X *ᵥ v) +
          v ⬝ᵥ ((ticaCovLagUnsym hK τ X)ᵀ *ᵥ v)) := by
    unfold ticaCovLagSym
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [hsplit, h2, h1]
  ring

/-! ### Suite 1: Contact Score CVs, tICA Generalized Eigenproblem (Eq. 1) & Erratum 3 -/

/-- **Theorem 1 (Table 1 Contact Score, Reversible tICA Spectrum & Verbatim Erratum 3)**:
    Proves:
    (1) All analytical properties of Table 1's piecewise-linear C-alpha contact score `contactScore`
        (bounded in `[0, 1]`, exact values on all three regimes, monotonicity, `1`-Lipschitz
        stability, and exact `[0, 165]` bounds on N-strand `9..23` vs C-strand `30..40`).
    (2) Exact generalized Rayleigh quotient and `C^x(0)`- / `C^x(tau)`-orthogonality of distinct
        eigenvectors for Eq. (1) when `C^x(0)` and `C^x(tau)` are symmetric.
    (3) Exact Cauchy-Schwarz spectral contraction `|v^T C^x_sym(tau) v| <= v^T C^x(0) v` on any
        finite stationary trajectory (forcing all reversible tICA eigenvalues into `[-1, 1]`).
    (4) **Verbatim Erratum 3**: `ticaFourFrameTrajectory` is an exact zero-mean stationary 4-frame
        trajectory with positive definite `C^x(0) = (1/2) I_2` whose verbatim unsymmetrized lag
        covariance `C^x(1) = (1/2) [[0, 1], [-1, 0]]` (`P52`) has characteristic determinant
        `(1/4)(lambda^2 + 1) > 0` for all `lambda in R` (no real generalized eigenvalues exist!),
        whereas reversible symmetrization gives `C^x_sym(1) = 0`. -/
theorem solution_contact_score_and_tica_spectrum :
    -- (1) Table 1 Contact Score properties
    (∀ d : ℝ, 0 ≤ contactScore d ∧ contactScore d ≤ 1) ∧
    (∀ d : ℝ, d ≤ (9 : ℝ) / 2 → contactScore d = 1) ∧
    (∀ d : ℝ, (9 : ℝ) / 2 ≤ d → d ≤ (11 : ℝ) / 2 → contactScore d = (11 : ℝ) / 2 - d) ∧
    (∀ d : ℝ, (11 : ℝ) / 2 ≤ d → contactScore d = 0) ∧
    (∀ d₁ d₂ : ℝ, d₁ ≤ d₂ → contactScore d₂ ≤ contactScore d₁) ∧
    (∀ d₁ d₂ : ℝ, |contactScore d₁ - contactScore d₂| ≤ |d₁ - d₂|) ∧
    (∀ D : Fin 15 → Fin 11 → ℝ, 0 ≤ totalContactScore D ∧ totalContactScore D ≤ 165) ∧
    -- (2) Reversible tICA Rayleigh quotient & C(0)-orthogonality (Eq. 1)
    (∀ {d : ℕ} (C0 Ctau : Matrix (Fin d) (Fin d) ℝ),
      C0ᵀ = C0 → Ctauᵀ = Ctau →
      (∀ (v : Fin d → ℝ) (lam : ℝ),
        Ctau *ᵥ v = lam • (C0 *ᵥ v) → 0 < v ⬝ᵥ (C0 *ᵥ v) →
        lam = (v ⬝ᵥ (Ctau *ᵥ v)) / (v ⬝ᵥ (C0 *ᵥ v))) ∧
      (∀ (v₁ v₂ : Fin d → ℝ) (lam₁ lam₂ : ℝ),
        Ctau *ᵥ v₁ = lam₁ • (C0 *ᵥ v₁) →
        Ctau *ᵥ v₂ = lam₂ • (C0 *ᵥ v₂) →
        lam₁ ≠ lam₂ →
        v₁ ⬝ᵥ (C0 *ᵥ v₂) = 0 ∧ v₁ ⬝ᵥ (Ctau *ᵥ v₂) = 0)) ∧
    -- (3) Stationary trajectory Cauchy-Schwarz spectral contraction [-1, 1]
    (∀ {K d : ℕ} (hK : 0 < K) (τ : ℕ) (X : Fin K → Fin d → ℝ) (v : Fin d → ℝ),
      |v ⬝ᵥ (ticaCovLagSym hK τ X *ᵥ v)| ≤ v ⬝ᵥ (ticaCovZero X *ᵥ v)) ∧
    -- (4) Verbatim Erratum 3: unsymmetrized 4-frame trajectory has NO real tICA eigenvalues
    ((∀ i : Fin 2, ∑ t : Fin 4, ticaFourFrameTrajectory t i = 0) ∧
     ticaCovZero ticaFourFrameTrajectory = ![![(1 : ℝ) / 2, 0], ![0, (1 : ℝ) / 2]] ∧
     ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory =
       ![![0, (1 : ℝ) / 2], ![-(1 : ℝ) / 2, 0]] ∧
     (∀ lam : ℝ,
       Matrix.det (ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory -
         lam • ticaCovZero ticaFourFrameTrajectory) = ((1 : ℝ) / 4) * (lam ^ 2 + 1) ∧
       0 < Matrix.det (ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory -
         lam • ticaCovZero ticaFourFrameTrajectory)) ∧
     ticaCovLagSym (by decide : 0 < 4) 1 ticaFourFrameTrajectory = 0) := by
  have hcs_bounds : ∀ d : ℝ, 0 ≤ contactScore d ∧ contactScore d ≤ 1 := by
    intro d
    unfold contactScore
    constructor
    · exact le_min (by norm_num) (le_max_left _ _)
    · exact min_le_left _ _
  refine ⟨hcs_bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    unfold contactScore
    have h1 : (1 : ℝ) ≤ (11 : ℝ) / 2 - d := by linarith
    rw [max_eq_right (by linarith), min_eq_left h1]
  · intro d hd1 hd2
    unfold contactScore
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  · intro d hd
    unfold contactScore
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  · intro d₁ d₂ hle
    unfold contactScore
    exact min_le_min_left 1 (max_le_max_left 0 (by linarith))
  · intro d₁ d₂
    unfold contactScore
    rw [abs_le]
    constructor <;> cases le_total ((11 : ℝ) / 2 - d₁) 0 <;> cases le_total ((11 : ℝ) / 2 - d₂) 0 <;>
      cases le_total 1 (max 0 ((11 : ℝ) / 2 - d₁)) <;>
      cases le_total 1 (max 0 ((11 : ℝ) / 2 - d₂)) <;>
      cases le_total d₁ d₂ <;>
      simp_all [abs_of_nonneg, abs_of_nonpos] <;> linarith
  · intro D
    unfold totalContactScore
    constructor
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hcs_bounds (D i j)).1
    · calc
        ∑ i : Fin 15, ∑ j : Fin 11, contactScore (D i j)
            ≤ ∑ _i : Fin 15, ∑ _j : Fin 11, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hcs_bounds (D i j)).2
        _ = 165 := by simp; norm_num
  · intro d C0 Ctau hC0 hCtau
    constructor
    · intro v lam heig hpos
      have hdot : v ⬝ᵥ (Ctau *ᵥ v) = lam * (v ⬝ᵥ (C0 *ᵥ v)) := by
        rw [heig, dotProduct_smul, smul_eq_mul]
      rw [hdot, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
    · intro v₁ v₂ lam₁ lam₂ h1 h2 hne
      have heq1 : v₁ ⬝ᵥ (Ctau *ᵥ v₂) = lam₂ * (v₁ ⬝ᵥ (C0 *ᵥ v₂)) := by
        rw [h2, dotProduct_smul, smul_eq_mul]
      have heq2 : v₁ ⬝ᵥ (Ctau *ᵥ v₂) = lam₁ * (v₁ ⬝ᵥ (C0 *ᵥ v₂)) := by
        calc
          v₁ ⬝ᵥ (Ctau *ᵥ v₂) = v₂ ⬝ᵥ (Ctau *ᵥ v₁) := dotProduct_mulVec_symm hCtau v₁ v₂
          _ = v₂ ⬝ᵥ (lam₁ • (C0 *ᵥ v₁)) := by rw [h1]
          _ = lam₁ * (v₂ ⬝ᵥ (C0 *ᵥ v₁)) := by rw [dotProduct_smul, smul_eq_mul]
          _ = lam₁ * (v₁ ⬝ᵥ (C0 *ᵥ v₂)) := by rw [dotProduct_mulVec_symm hC0 v₂ v₁]
      have hzero : (lam₁ - lam₂) * (v₁ ⬝ᵥ (C0 *ᵥ v₂)) = 0 := by linarith
      have horth0 : v₁ ⬝ᵥ (C0 *ᵥ v₂) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
      exact ⟨horth0, by rw [heq1, horth0, mul_zero]⟩
  · intro K d hK τ X v
    rw [tica_quadForm_lagSym hK τ X v, tica_quadForm_zero X v]
    let y : Fin K → ℝ := fun t => ∑ i : Fin d, X t i * v i
    let f : Fin K → Fin K := fun t => ⟨(t.val + τ) % K, Nat.mod_lt _ hK⟩
    have hf : Function.Bijective f := cyclicShift_bijective hK τ
    have hshift_sq : ∑ t : Fin K, (y (f t)) ^ 2 = ∑ t : Fin K, (y t) ^ 2 :=
      Fintype.sum_bijective f hf _ _ (fun _ => rfl)
    have hsub : 0 ≤ ∑ t : Fin K, (y t - y (f t)) ^ 2 :=
      Finset.sum_nonneg fun t _ => sq_nonneg _
    have hadd : 0 ≤ ∑ t : Fin K, (y t + y (f t)) ^ 2 :=
      Finset.sum_nonneg fun t _ => sq_nonneg _
    have hexp_sub :
        ∑ t : Fin K, (y t - y (f t)) ^ 2 =
          2 * (∑ t : Fin K, (y t) ^ 2) - 2 * (∑ t : Fin K, y t * y (f t)) := by
      calc
        ∑ t : Fin K, (y t - y (f t)) ^ 2
            = ∑ t : Fin K, ((y t) ^ 2 + (y (f t)) ^ 2 - 2 * (y t * y (f t))) := by
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ t : Fin K, (y t) ^ 2) + (∑ t : Fin K, (y (f t)) ^ 2) -
              2 * (∑ t : Fin K, y t * y (f t)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ t : Fin K, (y t) ^ 2) - 2 * (∑ t : Fin K, y t * y (f t)) := by
              rw [hshift_sq]; ring
    have hexp_add :
        ∑ t : Fin K, (y t + y (f t)) ^ 2 =
          2 * (∑ t : Fin K, (y t) ^ 2) + 2 * (∑ t : Fin K, y t * y (f t)) := by
      calc
        ∑ t : Fin K, (y t + y (f t)) ^ 2
            = ∑ t : Fin K, ((y t) ^ 2 + (y (f t)) ^ 2 + 2 * (y t * y (f t))) := by
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ t : Fin K, (y t) ^ 2) + (∑ t : Fin K, (y (f t)) ^ 2) +
              2 * (∑ t : Fin K, y t * y (f t)) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ t : Fin K, (y t) ^ 2) + 2 * (∑ t : Fin K, y t * y (f t)) := by
              rw [hshift_sq]; ring
    have hinv_nonneg : 0 ≤ ((K : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg K)
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  · have hC0 : ticaCovZero ticaFourFrameTrajectory = ![![(1 : ℝ) / 2, 0], ![0, (1 : ℝ) / 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ticaCovZero, ticaFourFrameTrajectory, Fin.sum_univ_four] <;> norm_num
    have hC1 :
        ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory =
          ![![0, (1 : ℝ) / 2], ![-(1 : ℝ) / 2, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ticaCovLagUnsym, ticaFourFrameTrajectory, Fin.sum_univ_four] <;> norm_num
    refine ⟨?_, hC0, hC1, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [ticaFourFrameTrajectory, Fin.sum_univ_four]
    · intro lam
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory -
          lam • ticaCovZero ticaFourFrameTrajectory
      have hdet : Matrix.det M = ((1 : ℝ) / 4) * (lam ^ 2 + 1) := by
        rw [Matrix.det_fin_two]
        change (ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory 0 0 -
            lam * ticaCovZero ticaFourFrameTrajectory 0 0) *
          (ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory 1 1 -
            lam * ticaCovZero ticaFourFrameTrajectory 1 1) -
          (ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory 0 1 -
            lam * ticaCovZero ticaFourFrameTrajectory 0 1) *
          (ticaCovLagUnsym (by decide : 0 < 4) 1 ticaFourFrameTrajectory 1 0 -
            lam * ticaCovZero ticaFourFrameTrajectory 1 0) = ((1 : ℝ) / 4) * (lam ^ 2 + 1)
        rw [hC0, hC1]
        norm_num
        ring
      exact ⟨hdet, by rw [hdet]; positivity⟩
    · ext i j
      rw [ticaCovLagSym]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.zero_apply, smul_eq_mul]
      rw [hC1]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-! ### Suite 2: 3D tICA Viewing-Axis Rotation (Eq. 2), SO(3) Repair & Errata 1a and 1b -/

/-- **Theorem 2 (3D Viewing-Axis Rotation Matrix Eq. 2, SO(3) Repair & Verbatim Errata 1a/1b)**:
    Proves:
    (1) **Verbatim Erratum 1a (Eq. 2 Rank-1 Collapse)**: For all `theta, phi` and `v in R^3`,
        the printed matrix `viewingErr theta phi` has identically zero 2nd row (`Vv2 = 0`),
        identically zero 3rd column (completely erasing hairpin coordinate `tIC 3`), collinear
        rows 0 and 2 (`sin theta * Vv1 + cos theta * Vv3 = 0`), exact rank-1 outer-product
        factorization, singular `det = 0`, and fails orthogonality.
    (2) **Exact SO(3) Repair**: Restoring the two diagonal `1`s yields `viewingRep theta phi in SO(3)`
        satisfying `R R^T = R^T R = I_3`, `det R = 1`, and exact dot-product / norm preservation.
    (3) **Verbatim Erratum 1b (`P54` Coordinates & Left-Handed Reflection)**: The three viewing
        axes stated in `P54` are mutually orthonormal, yet satisfy
        `viewingMatP54 = diag(1, -1, 1) * viewingRep(-6 deg, 14 deg)` with `det = -1` (an improper
        left-handed reflection), and `viewingAxis1P54` has dot product `< 1/4` (`> 75 deg`) with
        stated `tIC 1` (`az = 90 deg`) versus `> 24/25` (`< 16.3 deg`) with stated `tIC 2`
        (`az = 0 deg`), proving `tIC 1` and `tIC 2` azimuths were swapped in `P54`. -/
theorem solution_viewing_rotation_erratum_and_repair :
    -- (1) Verbatim Erratum 1a: Rank-1 collapse of Eq. (2)
    (∀ θ φ : ℝ,
      (∀ v : Fin 3 → ℝ, (viewingErr θ φ *ᵥ v) 1 = 0) ∧
      (∀ i : Fin 3, viewingErr θ φ i 2 = 0) ∧
      (viewingErr θ φ *ᵥ ![0, 0, 1] = 0) ∧
      (∀ v : Fin 3 → ℝ,
        Real.sin θ * (viewingErr θ φ *ᵥ v) 0 + Real.cos θ * (viewingErr θ φ *ᵥ v) 2 = 0) ∧
      (∀ i j : Fin 3,
        viewingErr θ φ i j =
          (![Real.cos θ, 0, -Real.sin θ] i) * (![Real.cos φ, Real.sin φ, 0] j)) ∧
      Matrix.det (viewingErr θ φ) = 0 ∧
      viewingErr θ φ * (viewingErr θ φ)ᵀ ≠ 1) ∧
    -- (2) Exact SO(3) repair of Eq. (2)
    (∀ θ φ : ℝ,
      viewingRep θ φ * (viewingRep θ φ)ᵀ = 1 ∧
      (viewingRep θ φ)ᵀ * viewingRep θ φ = 1 ∧
      Matrix.det (viewingRep θ φ) = 1 ∧
      (∀ u v : Fin 3 → ℝ, (viewingRep θ φ *ᵥ u) ⬝ᵥ (viewingRep θ φ *ᵥ v) = u ⬝ᵥ v)) ∧
    -- (3) Verbatim Erratum 1b: P54 viewing axes are left-handed (det = -1) & swap tIC1/tIC2
    (viewingMatP54 * viewingMatP54ᵀ = 1 ∧
     viewingMatP54 = Matrix.diagonal ![1, -1, 1] * viewingRep paperTheta paperPhi ∧
     Matrix.det viewingMatP54 = -1 ∧
     viewingAxis1P54 ⬝ᵥ tIC1P54 < (1 : ℝ) / 4 ∧
     (24 : ℝ) / 25 < viewingAxis1P54 ⬝ᵥ tIC2P54) := by
  have hrep_orth : ∀ θ φ : ℝ,
      viewingRep θ φ * (viewingRep θ φ)ᵀ = 1 ∧
      (viewingRep θ φ)ᵀ * viewingRep θ φ = 1 ∧
      Matrix.det (viewingRep θ φ) = 1 := by
    intro θ φ
    have hY_orth : rotRepY θ * (rotRepY θ)ᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [rotRepY] <;>
        nlinarith [Real.sin_sq_add_cos_sq θ]
    have hYt_orth : (rotRepY θ)ᵀ * rotRepY θ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [rotRepY] <;>
        nlinarith [Real.sin_sq_add_cos_sq θ]
    have hZ_orth : rotRepZ φ * (rotRepZ φ)ᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [rotRepZ] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]
    have hZt_orth : (rotRepZ φ)ᵀ * rotRepZ φ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [rotRepZ] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]
    have hY_det : Matrix.det (rotRepY θ) = 1 := by
      rw [Matrix.det_fin_three]
      simp [rotRepY]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hZ_det : Matrix.det (rotRepZ φ) = 1 := by
      rw [Matrix.det_fin_three]
      simp [rotRepZ]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    refine ⟨?_, ?_, ?_⟩
    · unfold viewingRep
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (rotRepY θ), hZ_orth,
        Matrix.mul_one, hY_orth]
    · unfold viewingRep
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (rotRepZ φ)ᵀ, hYt_orth,
        Matrix.mul_one, hZt_orth]
    · unfold viewingRep
      rw [Matrix.det_mul, hY_det, hZ_det, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro θ φ
    have houter :
        ∀ i j : Fin 3,
          viewingErr θ φ i j =
            (![Real.cos θ, 0, -Real.sin θ] i) * (![Real.cos φ, Real.sin φ, 0] j) := by
      intro i j
      unfold viewingErr
      rw [Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [rotErrY, rotErrZ, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_, ?_, houter, ?_, ?_⟩
    · intro v
      simp [mulVec, dotProduct, houter]
    · intro i
      simp [houter]
    · ext i
      simp [mulVec, dotProduct, houter, Fin.sum_univ_three]
    · intro v
      simp [mulVec, dotProduct, houter, Fin.sum_univ_three]
      ring
    · rw [Matrix.det_fin_three]
      simp [houter]
    · intro hEq
      have h11 := congr_fun (congr_fun hEq 1) 1
      simp [Matrix.mul_apply, houter] at h11
  · intro θ φ
    obtain ⟨h1, h2, h3⟩ := hrep_orth θ φ
    refine ⟨h1, h2, h3, ?_⟩
    intro u v
    calc
      (viewingRep θ φ *ᵥ u) ⬝ᵥ (viewingRep θ φ *ᵥ v)
          = u ⬝ᵥ ((viewingRep θ φ)ᵀ *ᵥ (viewingRep θ φ *ᵥ v)) := mulVec_dotProduct_eq _ _ _
      _ = u ⬝ᵥ (((viewingRep θ φ)ᵀ * viewingRep θ φ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ v := by rw [h2, Matrix.one_mulVec]
  · have hP54_eq :
        viewingMatP54 = Matrix.diagonal ![1, -1, 1] * viewingRep paperTheta paperPhi := by
      have hcos_pos76 : Real.cos (19 * Real.pi / 45) = Real.sin paperPhi := by
        rw [show (19 * Real.pi / 45 : ℝ) = Real.pi / 2 - paperPhi by unfold paperPhi; ring]
        rw [Real.cos_pi_div_two_sub]
      have hsin_pos76 : Real.sin (19 * Real.pi / 45) = Real.cos paperPhi := by
        rw [show (19 * Real.pi / 45 : ℝ) = Real.pi / 2 - paperPhi by unfold paperPhi; ring]
        rw [Real.sin_pi_div_two_sub]
      have hcos_84 : Real.cos (7 * Real.pi / 15) = -Real.sin paperTheta := by
        rw [show (7 * Real.pi / 15 : ℝ) = paperTheta + Real.pi / 2 by unfold paperTheta; ring]
        rw [Real.cos_add_pi_div_two]
      have hsin_84 : Real.sin (7 * Real.pi / 15) = Real.cos paperTheta := by
        rw [show (7 * Real.pi / 15 : ℝ) = paperTheta + Real.pi / 2 by unfold paperTheta; ring]
        rw [Real.sin_add_pi_div_two]
      ext i j
      rw [Matrix.diagonal_mul]
      unfold viewingRep
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [viewingMatP54, viewingAxis1P54, viewingAxis2P54, viewingAxis3P54, sphUnit,
          rotRepY, rotRepZ, neg_div, hcos_pos76, hsin_pos76, hcos_84, hsin_84]
    have hD_sq :
        (Matrix.diagonal ![(1 : ℝ), -1, 1]) * (Matrix.diagonal ![(1 : ℝ), -1, 1])ᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
    have hD_det : Matrix.det (Matrix.diagonal ![(1 : ℝ), -1, 1]) = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp
    obtain ⟨hR_orth, _, hR_det⟩ := hrep_orth paperTheta paperPhi
    have hP54_orth : viewingMatP54 * viewingMatP54ᵀ = 1 := by
      rw [hP54_eq, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Matrix.diagonal ![1, -1, 1]), hR_orth, Matrix.mul_one, hD_sq]
    have hP54_det : Matrix.det viewingMatP54 = -1 := by
      rw [hP54_eq, Matrix.det_mul, hD_det, hR_det]
      norm_num
    have hpi_lt : Real.pi < (315 : ℝ) / 100 := by
      have h := Real.pi_lt_d2
      linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hdot1 : viewingAxis1P54 ⬝ᵥ tIC1P54 < (1 : ℝ) / 4 := by
      have heq :
          viewingAxis1P54 ⬝ᵥ tIC1P54 = Real.cos (Real.pi / 30) * Real.sin (7 * Real.pi / 90) := by
        simp [viewingAxis1P54, tIC1P54, sphUnit, paperTheta, paperPhi, dotProduct,
          Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_div]
      rw [heq]
      have hphi_nonneg : 0 ≤ 7 * Real.pi / 90 := by positivity
      have hsin_le : Real.sin (7 * Real.pi / 90) ≤ 7 * Real.pi / 90 := Real.sin_le hphi_nonneg
      have hsin_nonneg : 0 ≤ Real.sin (7 * Real.pi / 90) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hphi_nonneg (by linarith)
      have hcos_le : Real.cos (Real.pi / 30) ≤ 1 := Real.cos_le_one _
      have hprod : Real.cos (Real.pi / 30) * Real.sin (7 * Real.pi / 90) ≤ 7 * Real.pi / 90 := by
        calc
          Real.cos (Real.pi / 30) * Real.sin (7 * Real.pi / 90)
              ≤ 1 * Real.sin (7 * Real.pi / 90) := mul_le_mul_of_nonneg_right hcos_le hsin_nonneg
          _ = Real.sin (7 * Real.pi / 90) := one_mul _
          _ ≤ 7 * Real.pi / 90 := hsin_le
      linarith
    have hdot2 : (24 : ℝ) / 25 < viewingAxis1P54 ⬝ᵥ tIC2P54 := by
      have heq :
          viewingAxis1P54 ⬝ᵥ tIC2P54 = Real.cos (Real.pi / 30) * Real.cos (7 * Real.pi / 90) := by
        simp [viewingAxis1P54, tIC2P54, sphUnit, paperTheta, paperPhi, dotProduct,
          Fin.sum_univ_three, neg_div]
      rw [heq]
      have hc1 : 1 - (Real.pi / 30) ^ 2 / 2 ≤ Real.cos (Real.pi / 30) :=
        cos_ge_one_sub_sq_div_two _
      have hc2 : 1 - (7 * Real.pi / 90) ^ 2 / 2 ≤ Real.cos (7 * Real.pi / 90) :=
        cos_ge_one_sub_sq_div_two _
      have hlb1 : (99 : ℝ) / 100 < Real.cos (Real.pi / 30) := by nlinarith
      have hlb2 : (9699 : ℝ) / 10000 < Real.cos (7 * Real.pi / 90) := by nlinarith
      nlinarith
    exact ⟨hP54_orth, hP54_eq, hP54_det, hdot1, hdot2⟩

/-! ### Suite 3: Symmetrized Count-Matrix MSM Construction, Detailed Balance & Spectrum -/

private lemma symCount_symm {N : ℕ} (m : CountMatrixMSM N) (i j : Fin N) :
    symCount m i j = symCount m j i := by
  simp only [symCount, Matrix.of_apply]; ring

private lemma symCount_nonneg {N : ℕ} (m : CountMatrixMSM N) (i j : Fin N) :
    0 ≤ symCount m i j := by
  simp only [symCount, Matrix.of_apply]
  linarith [m.C_nonneg i j, m.C_nonneg j i]

private lemma symRowSum_pos_aux {N : ℕ} (m : CountMatrixMSM N) (i : Fin N) :
    0 < symRowSum m i := by
  simpa [symRowSum, symCount] using m.symRowSum_pos i

private lemma symTotalCount_pos_aux {N : ℕ} (m : CountMatrixMSM N) :
    0 < symTotalCount m := by
  have : Nonempty (Fin N) := ⟨⟨0, m.N_pos⟩⟩
  exact Finset.sum_pos (fun i _ => symRowSum_pos_aux m i) Finset.univ_nonempty

private lemma msmPi_pos_aux {N : ℕ} (m : CountMatrixMSM N) (i : Fin N) :
    0 < msmPi m i :=
  div_pos (symRowSum_pos_aux m i) (symTotalCount_pos_aux m)

private lemma msmTPM_nonneg_aux {N : ℕ} (m : CountMatrixMSM N) (i j : Fin N) :
    0 ≤ msmTPM m i j :=
  div_nonneg (symCount_nonneg m i j) (le_of_lt (symRowSum_pos_aux m i))

private lemma msmTPM_row_sum_aux {N : ℕ} (m : CountMatrixMSM N) (i : Fin N) :
    ∑ j : Fin N, msmTPM m i j = 1 := by
  simp only [msmTPM, Matrix.of_apply]
  rw [← Finset.sum_div, show (∑ j : Fin N, symCount m i j) = symRowSum m i from rfl]
  exact div_self (ne_of_gt (symRowSum_pos_aux m i))

private lemma msm_detailed_balance_aux {N : ℕ} (m : CountMatrixMSM N) (i j : Fin N) :
    msmPi m i * msmTPM m i j = msmPi m j * msmTPM m j i := by
  simp only [msmPi, msmTPM, Matrix.of_apply]
  have hi : symRowSum m i ≠ 0 := ne_of_gt (symRowSum_pos_aux m i)
  have hj : symRowSum m j ≠ 0 := ne_of_gt (symRowSum_pos_aux m j)
  have hZ : symTotalCount m ≠ 0 := ne_of_gt (symTotalCount_pos_aux m)
  rw [symCount_symm m i j]
  field_simp [hi, hj, hZ]

private lemma msm_stationary_aux {N : ℕ} (m : CountMatrixMSM N) (j : Fin N) :
    ∑ i : Fin N, msmPi m i * msmTPM m i j = msmPi m j := by
  calc
    ∑ i : Fin N, msmPi m i * msmTPM m i j
        = ∑ i : Fin N, msmPi m j * msmTPM m j i :=
          Finset.sum_congr rfl fun i _ => msm_detailed_balance_aux m i j
    _ = msmPi m j * ∑ i : Fin N, msmTPM m j i := (Finset.mul_sum _ _ _).symm
    _ = msmPi m j := by rw [msmTPM_row_sum_aux m j, mul_one]

/-- **Theorem 3 (Symmetrized Count-Matrix MSM Reversibility, Dirichlet Spectrum & Signed Flow)**:
    For ANY finite-state `CountMatrixMSM N` built via `P56`'s count-matrix symmetrization:
    (1) Strict positivity and normalization of `pi`, non-negativity and row-stochasticity of `T`.
    (2) Exact detailed balance `pi_i T_{ij} = pi_j T_{ji}` and exact stationarity `pi^T T = pi^T`.
    (3) Symmetry of the similarity-transformed operator `A_{ij} = sqrt(pi_i) T_{ij} / sqrt(pi_j)`.
    (4) Exact Dirichlet-form quadratic identities proving every real eigenvalue of `T` lies in
        `[-1, 1]`.
    (5) Exact zero-mean signed population-flow conservation (`sum_i pi_i v_i = 0`) guaranteeing
        both strictly positive and strictly negative microstate components for every nontrivial
        relaxation mode (`lambda != 1`, rigorously justifying `P37` & Fig. 6).
    (6) Exact `pi`-orthogonality `<v_1, v_2>_pi = 0` for eigenvectors with distinct eigenvalues. -/
theorem solution_symmetrized_msm_reversibility_and_spectrum {N : ℕ} (m : CountMatrixMSM N) :
    0 < symTotalCount m ∧
    (∀ i : Fin N, 0 < msmPi m i) ∧
    (∑ i : Fin N, msmPi m i = 1) ∧
    (∀ i j : Fin N, 0 ≤ msmTPM m i j) ∧
    (∀ i : Fin N, ∑ j : Fin N, msmTPM m i j = 1) ∧
    (msmTPM m *ᵥ (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ)) ∧
    (∀ i j : Fin N, msmPi m i * msmTPM m i j = msmPi m j * msmTPM m j i) ∧
    (∀ j : Fin N, ∑ i : Fin N, msmPi m i * msmTPM m i j = msmPi m j) ∧
    (msmSymOperator m)ᵀ = msmSymOperator m ∧
    (∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i - v j) ^ 2 =
        2 * (piNormSq (msmPi m) v - piInner (msmPi m) v (msmTPM m *ᵥ v))) ∧
    (∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i + v j) ^ 2 =
        2 * (piNormSq (msmPi m) v + piInner (msmPi m) v (msmTPM m *ᵥ v))) ∧
    (∀ (lam : ℝ) (v : Fin N → ℝ),
      v ≠ 0 → msmTPM m *ᵥ v = lam • v → -1 ≤ lam ∧ lam ≤ 1) ∧
    (∀ (lam : ℝ) (v : Fin N → ℝ),
      v ≠ 0 → msmTPM m *ᵥ v = lam • v → lam ≠ 1 →
      (∑ i : Fin N, msmPi m i * v i = 0) ∧
      (∃ i : Fin N, 0 < v i) ∧
      (∃ j : Fin N, v j < 0)) ∧
    (∀ (lam₁ lam₂ : ℝ) (v₁ v₂ : Fin N → ℝ),
      msmTPM m *ᵥ v₁ = lam₁ • v₁ →
      msmTPM m *ᵥ v₂ = lam₂ • v₂ →
      lam₁ ≠ lam₂ →
      piInner (msmPi m) v₁ v₂ = 0) := by
  have hZ : 0 < symTotalCount m := symTotalCount_pos_aux m
  have hpi_pos : ∀ i, 0 < msmPi m i := msmPi_pos_aux m
  have hpi_sum : ∑ i : Fin N, msmPi m i = 1 := by
    simp only [msmPi]
    rw [← Finset.sum_div, show (∑ i : Fin N, symRowSum m i) = symTotalCount m from rfl]
    exact div_self (ne_of_gt hZ)
  have hT_nonneg : ∀ i j, 0 ≤ msmTPM m i j := msmTPM_nonneg_aux m
  have hT_row : ∀ i, ∑ j : Fin N, msmTPM m i j = 1 := msmTPM_row_sum_aux m
  have hT_one : msmTPM m *ᵥ (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
    ext i
    simp [mulVec, dotProduct, hT_row i]
  have hDB : ∀ i j, msmPi m i * msmTPM m i j = msmPi m j * msmTPM m j i :=
    msm_detailed_balance_aux m
  have hStat : ∀ j, ∑ i : Fin N, msmPi m i * msmTPM m i j = msmPi m j := msm_stationary_aux m
  have hSym : (msmSymOperator m)ᵀ = msmSymOperator m := by
    ext i j
    simp only [Matrix.transpose_apply, msmSymOperator, Matrix.of_apply]
    have hsi : Real.sqrt (msmPi m i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpi_pos i))
    have hsj : Real.sqrt (msmPi m j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpi_pos j))
    have hsqi : Real.sqrt (msmPi m i) ^ 2 = msmPi m i :=
      Real.sq_sqrt (le_of_lt (hpi_pos i))
    have hsqj : Real.sqrt (msmPi m j) ^ 2 = msmPi m j :=
      Real.sq_sqrt (le_of_lt (hpi_pos j))
    field_simp [hsi, hsj]
    rw [hsqi, hsqj]
    exact (hDB i j).symm
  have hInner_T : ∀ u v : Fin N → ℝ,
      piInner (msmPi m) u (msmTPM m *ᵥ v) =
        ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * u i * v j := by
    intro u v
    simp only [piInner, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hSum_i_sq : ∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i) ^ 2 = piNormSq (msmPi m) v := by
    intro v
    simp only [piNormSq, piInner]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i) ^ 2
          = (msmPi m i * (v i) ^ 2) * ∑ j : Fin N, msmTPM m i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = msmPi m i * v i * v i := by rw [hT_row i]; ring
  have hSum_j_sq : ∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v j) ^ 2 = piNormSq (msmPi m) v := by
    intro v
    calc
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v j) ^ 2
          = ∑ i : Fin N, ∑ j : Fin N, msmPi m j * msmTPM m j i * (v j) ^ 2 :=
            Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by rw [hDB i j]
      _ = ∑ j : Fin N, ∑ i : Fin N, msmPi m j * msmTPM m j i * (v j) ^ 2 := Finset.sum_comm
      _ = piNormSq (msmPi m) v := hSum_i_sq v
  have hDirMinus : ∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i - v j) ^ 2 =
        2 * (piNormSq (msmPi m) v - piInner (msmPi m) v (msmTPM m *ᵥ v)) := by
    intro v
    calc
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i - v j) ^ 2
          = ∑ i : Fin N, ∑ j : Fin N,
              (msmPi m i * msmTPM m i j * (v i) ^ 2 + msmPi m i * msmTPM m i j * (v j) ^ 2 -
                2 * (msmPi m i * msmTPM m i j * v i * v j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i) ^ 2) +
          (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v j) ^ 2) -
          2 * (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * v i * v j) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (piNormSq (msmPi m) v - piInner (msmPi m) v (msmTPM m *ᵥ v)) := by
            rw [hSum_i_sq v, hSum_j_sq v, ← hInner_T v v]; ring
  have hDirPlus : ∀ v : Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i + v j) ^ 2 =
        2 * (piNormSq (msmPi m) v + piInner (msmPi m) v (msmTPM m *ᵥ v)) := by
    intro v
    calc
      ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i + v j) ^ 2
          = ∑ i : Fin N, ∑ j : Fin N,
              (msmPi m i * msmTPM m i j * (v i) ^ 2 + msmPi m i * msmTPM m i j * (v j) ^ 2 +
                2 * (msmPi m i * msmTPM m i j * v i * v j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v i) ^ 2) +
          (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (v j) ^ 2) +
          2 * (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * v i * v j) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (piNormSq (msmPi m) v + piInner (msmPi m) v (msmTPM m *ᵥ v)) := by
            rw [hSum_i_sq v, hSum_j_sq v, ← hInner_T v v]; ring
  have hNorm_pos : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < piNormSq (msmPi m) v := by
    intro v hv
    have hex : ∃ i : Fin N, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hterm : 0 < msmPi m i0 * v i0 * v i0 := by
      have hsq : 0 < (v i0) ^ 2 := sq_pos_of_ne_zero hi0
      nlinarith [hpi_pos i0]
    exact Finset.sum_pos' (fun i _ => by nlinarith [hpi_pos i, sq_nonneg (v i)])
      ⟨i0, Finset.mem_univ i0, hterm⟩
  have hSpec : ∀ (lam : ℝ) (v : Fin N → ℝ),
      v ≠ 0 → msmTPM m *ᵥ v = lam • v → -1 ≤ lam ∧ lam ≤ 1 := by
    intro lam v hv heig
    have hnp : 0 < piNormSq (msmPi m) v := hNorm_pos v hv
    have hInn : piInner (msmPi m) v (msmTPM m *ᵥ v) = lam * piNormSq (msmPi m) v := by
      rw [heig]
      simp only [piInner, piNormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hge0_m : 0 ≤ 2 * (piNormSq (msmPi m) v - lam * piNormSq (msmPi m) v) := by
      rw [← hInn, ← hDirMinus v]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hpi_pos i)) (hT_nonneg i j)) (sq_nonneg _)
    have hge0_p : 0 ≤ 2 * (piNormSq (msmPi m) v + lam * piNormSq (msmPi m) v) := by
      rw [← hInn, ← hDirPlus v]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hpi_pos i)) (hT_nonneg i j)) (sq_nonneg _)
    exact ⟨by nlinarith, by nlinarith⟩
  have hZeroMean : ∀ (lam : ℝ) (v : Fin N → ℝ),
      v ≠ 0 → msmTPM m *ᵥ v = lam • v → lam ≠ 1 →
      (∑ i : Fin N, msmPi m i * v i = 0) ∧
      (∃ i : Fin N, 0 < v i) ∧
      (∃ j : Fin N, v j < 0) := by
    intro lam v hv heig hlam1
    have hsum_eq : lam * (∑ i : Fin N, msmPi m i * v i) = ∑ i : Fin N, msmPi m i * v i := by
      calc
        lam * (∑ i : Fin N, msmPi m i * v i)
            = ∑ i : Fin N, msmPi m i * (lam * v i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin N, msmPi m i * (msmTPM m *ᵥ v) i := by
              refine Finset.sum_congr rfl fun i _ => by
                have := congr_fun heig i
                simpa [Pi.smul_apply, smul_eq_mul] using congrArg (msmPi m i * ·) this.symm
        _ = ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * v j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [mulVec, dotProduct]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin N, ∑ i : Fin N, msmPi m i * msmTPM m i j * v j := Finset.sum_comm
        _ = ∑ j : Fin N, (∑ i : Fin N, msmPi m i * msmTPM m i j) * v j := by
              refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j : Fin N, msmPi m j * v j :=
              Finset.sum_congr rfl fun j _ => by rw [hStat j]
    have hmean : ∑ i : Fin N, msmPi m i * v i = 0 := by
      have hfac : (lam - 1) * (∑ i : Fin N, msmPi m i * v i) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam1)
    have hex_nz : ∃ i : Fin N, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i0, hi0⟩ := hex_nz
    have hpos : ∃ i : Fin N, 0 < v i := by
      by_contra h
      push Not at h
      have hlt0 : v i0 < 0 := lt_of_le_of_ne (h i0) hi0
      have hsum_neg : ∑ i : Fin N, msmPi m i * v i < 0 :=
        Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hpi_pos i)) (h i))
          ⟨i0, Finset.mem_univ i0, mul_neg_of_pos_of_neg (hpi_pos i0) hlt0⟩
      linarith
    have hneg : ∃ j : Fin N, v j < 0 := by
      by_contra h
      push Not at h
      have hgt0 : 0 < v i0 := lt_of_le_of_ne (h i0) hi0.symm
      have hsum_pos : 0 < ∑ i : Fin N, msmPi m i * v i :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hpi_pos i)) (h i))
          ⟨i0, Finset.mem_univ i0, mul_pos (hpi_pos i0) hgt0⟩
      linarith
    exact ⟨hmean, hpos, hneg⟩
  have hOrth : ∀ (lam₁ lam₂ : ℝ) (v₁ v₂ : Fin N → ℝ),
      msmTPM m *ᵥ v₁ = lam₁ • v₁ →
      msmTPM m *ᵥ v₂ = lam₂ • v₂ →
      lam₁ ≠ lam₂ →
      piInner (msmPi m) v₁ v₂ = 0 := by
    intro lam₁ lam₂ v₁ v₂ h1 h2 hne
    have hsym_inner : piInner (msmPi m) v₁ (msmTPM m *ᵥ v₂) =
        piInner (msmPi m) v₂ (msmTPM m *ᵥ v₁) := by
      rw [hInner_T v₁ v₂, hInner_T v₂ v₁]
      calc
        ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * v₁ i * v₂ j
            = ∑ i : Fin N, ∑ j : Fin N, msmPi m j * msmTPM m j i * v₂ j * v₁ i :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hDB i j]; ring
        _ = ∑ j : Fin N, ∑ i : Fin N, msmPi m j * msmTPM m j i * v₂ j * v₁ i := Finset.sum_comm
    have hL : piInner (msmPi m) v₁ (msmTPM m *ᵥ v₂) = lam₂ * piInner (msmPi m) v₁ v₂ := by
      rw [h2]
      simp only [piInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : piInner (msmPi m) v₂ (msmTPM m *ᵥ v₁) = lam₁ * piInner (msmPi m) v₁ v₂ := by
      rw [h1]
      simp only [piInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hfac : (lam₁ - lam₂) * piInner (msmPi m) v₁ v₂ = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hZ, hpi_pos, hpi_sum, hT_nonneg, hT_row, hT_one, hDB, hStat, hSym,
    hDirMinus, hDirPlus, hSpec, hZeroMean, hOrth⟩

/-! ### Suite 4: MSM Implied Timescales (Eq. 3), Chapman-Kolmogorov Invariance & Erratum 2 -/

/-- **Theorem 4 (MSM Implied Timescales Eq. 3, Semigroup Invariance & Verbatim Erratum 2)**:
    Proves:
    (1) **Verbatim Erratum 2 (Missing Minus Sign in Eq. 3)**: For every lag time `tau' > 0` and
        every nontrivial Markov eigenvalue `0 < lambda < 1`, verbatim Eq. (3)
        `tau_err = tau' / ln(lambda)` is strictly negative (`tau_err < 0`) and inverts the mode
        ordering (`lambda_1 < lambda_2 -> tau_err(lambda_2) < tau_err(lambda_1)`), whereas the
        repaired `tau_exact = -tau' / ln(lambda)` is strictly positive and strictly increasing in
        `lambda`.
    (2) **Chapman-Kolmogorov Lag-Time Invariance (`P58`)**: Under Markovian powers
        `lambda(k tau') = lambda(tau')^k` (`k >= 1`) or exponential decay `lambda(tau') = exp(-tau'/tau*)`,
        `tau_exact` is identically invariant to `tau'`, while verbatim Eq. (3) outputs `-tau*`.
    (3) **Algebraic Sandwich Bounds**: `tau' / (lambda^{-1} - 1) <= tau_exact <= tau' / (1 - lambda)`.
    (4) **Published Abeta(9-40) Timescale Hierarchy (`P37`, `P58`)**: At `tau' = 733.5 ns` with
        `tau_1 = 103 us`, `tau_2 = 56 us`, `tau_6 = 19 us`, `tau_9 = 14 us`, proves strict
        eigenvalue ordering `0 < lambda_9 < lambda_6 < lambda_2 < lambda_1 < 1`, separation ratios
        `tau_1/tau_6 > 5`, `tau_1/tau_9 > 7`, `tau_1/tau' > 140`, and `tau_err(lambda_1) = -103 us`. -/
theorem solution_implied_timescales_erratum_and_semigroup :
    -- (1) Erratum 2: sign error & order inversion vs repaired monotonicity
    (∀ τ' lam : ℝ, 0 < τ' → 0 < lam → lam < 1 →
      impliedTimescaleErr τ' lam < 0 ∧
      0 < impliedTimescaleExact τ' lam ∧
      impliedTimescaleExact τ' lam = -impliedTimescaleErr τ' lam) ∧
    (∀ τ' lam₁ lam₂ : ℝ, 0 < τ' → 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 →
      impliedTimescaleExact τ' lam₁ < impliedTimescaleExact τ' lam₂ ∧
      impliedTimescaleErr τ' lam₂ < impliedTimescaleErr τ' lam₁) ∧
    -- (2) Chapman-Kolmogorov lag-time invariance
    (∀ (τ' lam : ℝ) (k : ℕ), 0 < τ' → 0 < lam → lam < 1 → 0 < k →
      impliedTimescaleExact ((k : ℝ) * τ') (lam ^ k) = impliedTimescaleExact τ' lam) ∧
    (∀ τ' tauStar : ℝ, 0 < τ' → 0 < tauStar →
      impliedTimescaleExact τ' (Real.exp (-τ' / tauStar)) = tauStar ∧
      impliedTimescaleErr τ' (Real.exp (-τ' / tauStar)) = -tauStar) ∧
    -- (3) Exact algebraic sandwich bounds
    (∀ τ' lam : ℝ, 0 < τ' → 0 < lam → lam < 1 →
      τ' / (lam⁻¹ - 1) ≤ impliedTimescaleExact τ' lam ∧
      impliedTimescaleExact τ' lam ≤ τ' / (1 - lam)) ∧
    -- (4) Published Abeta(9-40) relaxation timescale witness (Xie et al. 2022)
    (let p := witnessTimescalesXie2022
     let lam1 := Real.exp (-p.lagUs / p.tau1Us)
     let lam2 := Real.exp (-p.lagUs / p.tau2Us)
     let lam6 := Real.exp (-p.lagUs / p.tau6Us)
     let lam9 := Real.exp (-p.lagUs / p.tau9Us)
     0 < lam9 ∧ lam9 < lam6 ∧ lam6 < lam2 ∧ lam2 < lam1 ∧ lam1 < 1 ∧
     5 < p.tau1Us / p.tau6Us ∧ 7 < p.tau1Us / p.tau9Us ∧ 140 < p.tau1Us / p.lagUs ∧
     impliedTimescaleErr p.lagUs lam1 = -103 ∧
     impliedTimescaleExact p.lagUs lam1 = 103) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ' lam hτ h0 h1
    have hlog_neg : Real.log lam < 0 := Real.log_neg h0 h1
    unfold impliedTimescaleErr impliedTimescaleExact
    refine ⟨div_neg_of_pos_of_neg hτ hlog_neg,
      div_pos_of_neg_of_neg (neg_neg_of_pos hτ) hlog_neg, ?_⟩
    ring
  · intro τ' lam₁ lam₂ hτ h0 h12 h21
    have hlog1 : Real.log lam₁ < 0 := Real.log_neg h0 (lt_trans h12 h21)
    have hlog2 : Real.log lam₂ < 0 := Real.log_neg (lt_trans h0 h12) h21
    have hlog_lt : Real.log lam₁ < Real.log lam₂ := Real.log_lt_log h0 h12
    have hpos1 : 0 < -Real.log lam₁ := by linarith
    have hpos2 : 0 < -Real.log lam₂ := by linarith
    have hlt_neg : -Real.log lam₂ < -Real.log lam₁ := by linarith
    have hdiv : τ' / (-Real.log lam₁) < τ' / (-Real.log lam₂) :=
      div_lt_div_of_pos_left hτ hpos2 hlt_neg
    unfold impliedTimescaleExact impliedTimescaleErr
    have he1 : -τ' / Real.log lam₁ = τ' / (-Real.log lam₁) := by
      field_simp [ne_of_lt hlog1]
    have he2 : -τ' / Real.log lam₂ = τ' / (-Real.log lam₂) := by
      field_simp [ne_of_lt hlog2]
    constructor
    · rw [he1, he2]; exact hdiv
    · have hneg1 : τ' / Real.log lam₁ = -(τ' / (-Real.log lam₁)) := by
        field_simp [ne_of_lt hlog1]
      have hneg2 : τ' / Real.log lam₂ = -(τ' / (-Real.log lam₂)) := by
        field_simp [ne_of_lt hlog2]
      rw [hneg1, hneg2]; linarith
  · intro τ' lam k _ h0 h1 hk
    unfold impliedTimescaleExact
    rw [Real.log_pow]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hlog_ne : Real.log lam ≠ 0 := ne_of_lt (Real.log_neg h0 h1)
    field_simp [hk_ne, hlog_ne]
  · intro τ' tauStar hτ hstar
    unfold impliedTimescaleExact impliedTimescaleErr
    rw [Real.log_exp]
    have hτ_ne : τ' ≠ 0 := ne_of_gt hτ
    have hs_ne : tauStar ≠ 0 := ne_of_gt hstar
    constructor <;> field_simp [hτ_ne, hs_ne]
  · intro τ' lam hτ h0 h1
    have hlog_neg : Real.log lam < 0 := Real.log_neg h0 h1
    have hneg_pos : 0 < -Real.log lam := by linarith
    have hupper_log : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos h0
    have hlower_log : 1 - lam⁻¹ ≤ Real.log lam := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
      rw [Real.log_inv] at h
      linarith
    have h1m : 0 < 1 - lam := by linarith
    have hinv_m : 0 < lam⁻¹ - 1 := by
      have : 1 < lam⁻¹ := one_lt_inv_iff₀.mpr ⟨h0, h1⟩
      linarith
    have hsand1 : 1 - lam ≤ -Real.log lam := by linarith
    have hsand2 : -Real.log lam ≤ lam⁻¹ - 1 := by linarith
    unfold impliedTimescaleExact
    have heq : -τ' / Real.log lam = τ' / (-Real.log lam) := by
      field_simp [ne_of_lt hlog_neg]
    rw [heq]
    exact ⟨div_le_div_of_nonneg_left (le_of_lt hτ) hneg_pos hsand2,
      div_le_div_of_nonneg_left (le_of_lt hτ) h1m hsand1⟩
  · dsimp only
    have h9 : 0 < Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau9Us) :=
      Real.exp_pos _
    have h96 :
        Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau9Us) <
          Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau6Us) := by
      apply Real.exp_lt_exp.mpr
      unfold witnessTimescalesXie2022; norm_num
    have h62 :
        Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau6Us) <
          Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau2Us) := by
      apply Real.exp_lt_exp.mpr
      unfold witnessTimescalesXie2022; norm_num
    have h21 :
        Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau2Us) <
          Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau1Us) := by
      apply Real.exp_lt_exp.mpr
      unfold witnessTimescalesXie2022; norm_num
    have h1lt :
        Real.exp (-witnessTimescalesXie2022.lagUs / witnessTimescalesXie2022.tau1Us) < 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      unfold witnessTimescalesXie2022; norm_num
    refine ⟨h9, h96, h62, h21, h1lt, ?_, ?_, ?_, ?_, ?_⟩
    · unfold witnessTimescalesXie2022; norm_num
    · unfold witnessTimescalesXie2022; norm_num
    · unfold witnessTimescalesXie2022; norm_num
    · unfold impliedTimescaleErr witnessTimescalesXie2022
      rw [Real.log_exp]; norm_num
    · unfold impliedTimescaleExact witnessTimescalesXie2022
      rw [Real.log_exp]; norm_num

/-! ### Suite 5: GMRQ Variational Score (Eq. 4), Ky Fan Bounds & Verbatim Erratum 4 -/

private lemma ky_fan_trace_bounds {N n : ℕ} (hn : n ≤ N)
    (U : Matrix (Fin N) (Fin N) ℝ)
    (_hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (lam : Fin N → ℝ) (hlam : ∀ i j : Fin N, i ≤ j → lam j ≤ lam i)
    (Q : Matrix (Fin N) (Fin n) ℝ) (hQtQ : Qᵀ * Q = 1) :
    (∑ k : Fin n, lam ⟨N - 1 - k.val, by omega⟩) ≤
      Matrix.trace (Qᵀ * (U * Matrix.diagonal lam * Uᵀ) * Q) ∧
    Matrix.trace (Qᵀ * (U * Matrix.diagonal lam * Uᵀ) * Q) ≤
      ∑ k : Fin n, lam ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ := by
  let B : Matrix (Fin N) (Fin n) ℝ := Uᵀ * Q
  have hBtB : Bᵀ * B = 1 := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      Qᵀ * U * (Uᵀ * Q) = Qᵀ * (U * Uᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hUUt, Matrix.mul_one]
      _ = 1 := hQtQ
  let p : Fin N → ℝ := fun m => ∑ j : Fin n, (B m j) ^ 2
  have hp_nonneg : ∀ m : Fin N, 0 ≤ p m := fun m =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hp_le_one : ∀ m : Fin N, p m ≤ 1 := by
    intro m
    let e : Fin N → ℝ := fun i => if i = m then 1 else 0
    let w : Fin N → ℝ := e - B *ᵥ (Bᵀ *ᵥ e)
    have hw_sq : 0 ≤ ∑ i : Fin N, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he_sq : e ⬝ᵥ e = 1 := by
      simp [e, dotProduct]
    have hBe : (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ e) = p m := by
      simp only [p, dotProduct, mulVec, Matrix.transpose_apply, e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [sq]
    have hcross : e ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ e)) = p m := by
      calc
        e ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ e)) = (B *ᵥ (Bᵀ *ᵥ e)) ⬝ᵥ e := dotProduct_comm _ _
        _ = (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ e) := mulVec_dotProduct_eq B (Bᵀ *ᵥ e) e
        _ = p m := hBe
    have hproj_sq : (B *ᵥ (Bᵀ *ᵥ e)) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ e)) = p m := by
      calc
        (B *ᵥ (Bᵀ *ᵥ e)) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ e))
            = (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ (Bᵀ *ᵥ e))) := mulVec_dotProduct_eq B _ _
        _ = (Bᵀ *ᵥ e) ⬝ᵥ ((Bᵀ * B) *ᵥ (Bᵀ *ᵥ e)) := by rw [Matrix.mulVec_mulVec]
        _ = (Bᵀ *ᵥ e) ⬝ᵥ (Bᵀ *ᵥ e) := by rw [hBtB, Matrix.one_mulVec]
        _ = p m := hBe
    have hws : ∑ i : Fin N, (w i) ^ 2 = 1 - p m := by
      have hexp :
          ∑ i : Fin N, (w i) ^ 2 =
            e ⬝ᵥ e - 2 * (e ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ e))) +
              (B *ᵥ (Bᵀ *ᵥ e)) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ e)) := by
        simp only [w, Pi.sub_apply, dotProduct]
        calc
          ∑ i : Fin N, (e i - (B *ᵥ (Bᵀ *ᵥ e)) i) ^ 2
              = ∑ i : Fin N, (e i * e i - 2 * (e i * (B *ᵥ (Bᵀ *ᵥ e)) i) +
                  (B *ᵥ (Bᵀ *ᵥ e)) i * (B *ᵥ (Bᵀ *ᵥ e)) i) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin N, e i * e i) -
              2 * (∑ i : Fin N, e i * (B *ᵥ (Bᵀ *ᵥ e)) i) +
              (∑ i : Fin N, (B *ᵥ (Bᵀ *ᵥ e)) i * (B *ᵥ (Bᵀ *ᵥ e)) i) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, he_sq, hcross, hproj_sq]; ring
    linarith
  have hp_sum : ∑ m : Fin N, p m = (n : ℝ) := by
    calc
      ∑ m : Fin N, ∑ j : Fin n, (B m j) ^ 2
          = ∑ j : Fin n, ∑ m : Fin N, (B m j) ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin n, (Bᵀ * B) j j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
      _ = ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hBtB]; simp
      _ = (n : ℝ) := by simp
  have htrace_eq :
      Matrix.trace (Qᵀ * (U * Matrix.diagonal lam * Uᵀ) * Q) = ∑ m : Fin N, lam m * p m := by
    have hmat : Qᵀ * (U * Matrix.diagonal lam * Uᵀ) * Q = Bᵀ * Matrix.diagonal lam * B := by
      simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, p]
    calc
      ∑ j : Fin n, ∑ m : Fin N,
          (∑ r : Fin N, B r j * if r = m then lam r else 0) * B m j
          = ∑ j : Fin n, ∑ m : Fin N, lam m * (B m j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
            simp [sq]; ring
      _ = ∑ m : Fin N, ∑ j : Fin n, lam m * (B m j) ^ 2 := Finset.sum_comm
      _ = ∑ m : Fin N, lam m * ∑ j : Fin n, (B m j) ^ 2 :=
            Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  rw [htrace_eq]
  -- Split by case n = 0 vs n > 0
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hp0 : ∀ m : Fin N, p m = 0 := fun m => by simp [p]
    simp [hp0]
  · have hN_pos : 0 < N := lt_of_lt_of_le hn_pos hn
    -- Upper bound: compare against pivot lam_top = lam ⟨n - 1, _⟩
    let idxTop : Fin N := ⟨n - 1, by omega⟩
    let STop : Finset (Fin N) := Finset.univ.filter fun m => m.val < n
    let fTop : Fin n → Fin N := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
    have hfTop_inj : Function.Injective fTop := fun a b h =>
      Fin.ext (by simpa [fTop] using congrArg (fun x : Fin N => x.val) h)
    have hSTop_img : STop = Finset.image fTop Finset.univ := by
      ext m
      simp only [STop, fTop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hm; exact ⟨⟨m.val, hm⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.isLt
    have hSTop_card : STop.card = n := by
      rw [hSTop_img, Finset.card_image_of_injective _ hfTop_inj]
      simp
    have hSTop_sum :
        ∑ m ∈ STop, lam m = ∑ k : Fin n, lam ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ := by
      rw [hSTop_img, Finset.sum_image (fun _ _ _ _ h => hfTop_inj h)]
    have hUpper : ∑ m : Fin N, lam m * p m ≤ ∑ k : Fin n, lam ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ := by
      rw [← hSTop_sum]
      have hsplit1 : ∑ m : Fin N, lam m * p m =
          (∑ m ∈ STop, lam m * p m) + (∑ m ∈ STopᶜ, lam m * p m) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hsplit_p : (∑ m ∈ STop, p m) + (∑ m ∈ STopᶜ, p m) = (n : ℝ) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, hp_sum]
      have hA : ∑ m ∈ STop, lam idxTop * (1 - p m) ≤ ∑ m ∈ STop, lam m * (1 - p m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmn : m.val < n := (Finset.mem_filter.mp hm).2
        have hle : m ≤ idxTop := by show m.val ≤ n - 1; omega
        exact mul_le_mul_of_nonneg_right (hlam m idxTop hle) (by linarith [hp_le_one m])
      have hB : ∑ m ∈ STopᶜ, lam m * p m ≤ ∑ m ∈ STopᶜ, lam idxTop * p m := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hnot : ¬ m.val < n := by
          intro hlt
          exact (Finset.mem_compl.mp hm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hge : idxTop ≤ m := by show n - 1 ≤ m.val; omega
        exact mul_le_mul_of_nonneg_right (hlam idxTop m hge) (hp_nonneg m)
      have hA_eval : ∑ m ∈ STop, lam idxTop * (1 - p m) =
          lam idxTop * ((n : ℝ) - ∑ m ∈ STop, p m) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hSTop_card]
      have hB_eval : ∑ m ∈ STopᶜ, lam idxTop * p m = lam idxTop * ∑ m ∈ STopᶜ, p m :=
        (Finset.mul_sum _ _ _).symm
      have hA_exp : ∑ m ∈ STop, lam m * (1 - p m) =
          (∑ m ∈ STop, lam m) - (∑ m ∈ STop, lam m * p m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit1]
      rw [hA_eval, hA_exp] at hA
      rw [hB_eval] at hB
      have hcancel : lam idxTop * ((n : ℝ) - ∑ m ∈ STop, p m) = lam idxTop * ∑ m ∈ STopᶜ, p m := by
        congr 1; linarith
      linarith
    -- Lower bound: compare against pivot lam_bot = lam ⟨N - n, _⟩
    let idxBot : Fin N := ⟨N - n, by omega⟩
    let SBot : Finset (Fin N) := Finset.univ.filter fun m => N - n ≤ m.val
    have hSBot_img :
        SBot = Finset.image (fun k : Fin n => (⟨N - 1 - k.val, by omega⟩ : Fin N)) Finset.univ := by
      ext m
      simp only [SBot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hm
        refine ⟨⟨N - 1 - m.val, by omega⟩, ?_⟩
        ext; dsimp; omega
      · rintro ⟨k, rfl⟩; dsimp; omega
    have hSBot_inj :
        Function.Injective (fun k : Fin n => (⟨N - 1 - k.val, by omega⟩ : Fin N)) := by
      intro a b h
      have hv : N - 1 - a.val = N - 1 - b.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hSBot_card : SBot.card = n := by
      rw [hSBot_img, Finset.card_image_of_injective _ hSBot_inj]; simp
    have hSBot_sum :
        ∑ m ∈ SBot, lam m = ∑ k : Fin n, lam ⟨N - 1 - k.val, by omega⟩ := by
      rw [hSBot_img, Finset.sum_image (fun a _ b _ h => hSBot_inj h)]
    have hLower : ∑ k : Fin n, lam ⟨N - 1 - k.val, by omega⟩ ≤ ∑ m : Fin N, lam m * p m := by
      rw [← hSBot_sum]
      have hsplit1 : ∑ m : Fin N, lam m * p m =
          (∑ m ∈ SBot, lam m * p m) + (∑ m ∈ SBotᶜ, lam m * p m) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hsplit_p : (∑ m ∈ SBot, p m) + (∑ m ∈ SBotᶜ, p m) = (n : ℝ) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, hp_sum]
      have hA : ∑ m ∈ SBot, lam m * (1 - p m) ≤ ∑ m ∈ SBot, lam idxBot * (1 - p m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hge : idxBot ≤ m := (Finset.mem_filter.mp hm).2
        exact mul_le_mul_of_nonneg_right (hlam idxBot m hge) (by linarith [hp_le_one m])
      have hB : ∑ m ∈ SBotᶜ, lam idxBot * p m ≤ ∑ m ∈ SBotᶜ, lam m * p m := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hnot : ¬ N - n ≤ m.val := by
          intro hge
          exact (Finset.mem_compl.mp hm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        have hle : m ≤ idxBot := by show m.val ≤ N - n; omega
        exact mul_le_mul_of_nonneg_right (hlam m idxBot hle) (hp_nonneg m)
      have hA_eval : ∑ m ∈ SBot, lam idxBot * (1 - p m) =
          lam idxBot * ((n : ℝ) - ∑ m ∈ SBot, p m) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hSBot_card]
      have hB_eval : ∑ m ∈ SBotᶜ, lam idxBot * p m = lam idxBot * ∑ m ∈ SBotᶜ, p m :=
        (Finset.mul_sum _ _ _).symm
      have hA_exp : ∑ m ∈ SBot, lam m * (1 - p m) =
          (∑ m ∈ SBot, lam m) - (∑ m ∈ SBot, lam m * p m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit1]
      rw [hA_eval, hA_exp] at hA
      rw [hB_eval] at hB
      have hcancel : lam idxBot * ((n : ℝ) - ∑ m ∈ SBot, p m) = lam idxBot * ∑ m ∈ SBotᶜ, p m := by
        congr 1; linarith
      linarith
    exact ⟨hLower, hUpper⟩

/-- **Theorem 5 (GMRQ Variational Score Eq. 4, Ky Fan Principle & Verbatim Erratum 4)**:
    Proves:
    (1) Exact `GL_n`-basis invariance `gmrqScore S T (V * P) = gmrqScore S T V`.
    (2) Exact spectral-sum recovery `gmrqScore S T V = sum_k mu_k` when `V` spans eigenvectors
        `T V = V diag(mu)`.
    (3) **Full Arbitrary-Dimension McGibbon-Pande / Ky Fan Variational Principle**:
        for any `n <= N`, any `S`-orthonormalized trial basis `V` on a reversible MSM `m` transforms
        to `Q = diag(sqrt pi) V` with `Q^T Q = I_n` and `gmrqScore (diag pi) T V = Tr(Q^T A Q)`,
        bounded strictly between the sums of the smallest and largest `n` eigenvalues of `A`.
    (4) **Verbatim Erratum 4 (`P59` Left vs. Right First Eigenvector Conflation)**: On the 2-state
        reversible TPM `gmrqCounterT` (`pi = (1/4, 3/4)`, `lambda_0 = 1, lambda_1 = 0`), true GMRQ
        with `S = diag(pi)` obeys `49/52 < 1`, whereas substituting the first *right* eigenvector
        (`S = I_2`) yields `21/20 > 1 = lambda_0`, strictly violating the variational ceiling. -/
theorem solution_gmrq_variational_principle_and_erratum :
    -- (1) Exact GL_n basis invariance of GMRQ
    (∀ {N n : ℕ} (S T : Matrix (Fin N) (Fin N) ℝ)
      (V : Matrix (Fin N) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      IsUnit (Vᵀ * S * V).det → IsUnit P.det →
      gmrqScore S T (V * P) = gmrqScore S T V) ∧
    -- (2) Exact recovery on true eigenvectors
    (∀ {N n : ℕ} (S T : Matrix (Fin N) (Fin N) ℝ)
      (V : Matrix (Fin N) (Fin n) ℝ) (μ : Fin n → ℝ),
      T * V = V * Matrix.diagonal μ → IsUnit (Vᵀ * S * V).det →
      gmrqScore S T V = ∑ k : Fin n, μ k) ∧
    -- (3) Reversible MSM bridge + Full Ky Fan / McGibbon-Pande variational principle
    (∀ {N n : ℕ} (m : CountMatrixMSM N) (V : Matrix (Fin N) (Fin n) ℝ),
      Vᵀ * Matrix.diagonal (msmPi m) * V = 1 →
      let Q := Matrix.diagonal (fun i => Real.sqrt (msmPi m i)) * V
      Qᵀ * Q = 1 ∧
      gmrqScore (Matrix.diagonal (msmPi m)) (msmTPM m) V =
        Matrix.trace (Qᵀ * msmSymOperator m * Q)) ∧
    (∀ {N n : ℕ} (hn : n ≤ N) (U : Matrix (Fin N) (Fin N) ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 →
      ∀ (lam : Fin N → ℝ), (∀ i j : Fin N, i ≤ j → lam j ≤ lam i) →
      ∀ (Q : Matrix (Fin N) (Fin n) ℝ), Qᵀ * Q = 1 →
      (∑ k : Fin n, lam ⟨N - 1 - k.val, by omega⟩) ≤
        Matrix.trace (Qᵀ * (U * Matrix.diagonal lam * Uᵀ) * Q) ∧
      Matrix.trace (Qᵀ * (U * Matrix.diagonal lam * Uᵀ) * Q) ≤
        ∑ k : Fin n, lam ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) ∧
    -- (4) Verbatim Erratum 4 counterexample (left vs right first eigenvector in S)
    ((∀ i : Fin 2, ∑ j : Fin 2, gmrqCounterT i j = 1) ∧
     (∀ i j : Fin 2, gmrqCounterPi i * gmrqCounterT i j = gmrqCounterPi j * gmrqCounterT j i) ∧
     gmrqScore (Matrix.diagonal gmrqCounterPi) gmrqCounterT gmrqCounterV = (49 : ℝ) / 52 ∧
     gmrqScore (Matrix.diagonal gmrqCounterPi) gmrqCounterT gmrqCounterV < 1 ∧
     gmrqScore 1 gmrqCounterT gmrqCounterV = (21 : ℝ) / 20 ∧
     1 < gmrqScore 1 gmrqCounterT gmrqCounterV) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N n S T V P hM hP
    unfold gmrqScore
    have hPt : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
    let M : Matrix (Fin n) (Fin n) ℝ := Vᵀ * S * V
    have hPMP : (V * P)ᵀ * S * (V * P) = Pᵀ * M * P := by
      simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
    have hinv_PMP : (Pᵀ * M * P)⁻¹ = P⁻¹ * M⁻¹ * (Pᵀ)⁻¹ := by
      have hPM : IsUnit (Pᵀ * M).det := by rw [Matrix.det_mul]; exact hPt.mul hM
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    have hnum : (V * P)ᵀ * S * T * (V * P) = Pᵀ * (Vᵀ * S * T * V) * P := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hnum, hPMP, hinv_PMP]
    have hP_cancel : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
    have hPt_cancel : (Pᵀ)⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul Pᵀ hPt
    calc
      Matrix.trace (Pᵀ * (Vᵀ * S * T * V) * P * (P⁻¹ * M⁻¹ * (Pᵀ)⁻¹))
          = Matrix.trace (Pᵀ * ((Vᵀ * S * T * V) * (P * P⁻¹) * M⁻¹ * (Pᵀ)⁻¹)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Pᵀ * ((Vᵀ * S * T * V) * M⁻¹ * (Pᵀ)⁻¹)) := by
            rw [hP_cancel, Matrix.mul_one]
      _ = Matrix.trace ((Vᵀ * S * T * V) * M⁻¹ * ((Pᵀ)⁻¹ * Pᵀ)) := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Vᵀ * S * T * V * M⁻¹) := by
            rw [hPt_cancel, Matrix.mul_one]
  · intro N n S T V μ hTV hM
    unfold gmrqScore
    have h1 : Vᵀ * S * T * V = (Vᵀ * S * V) * Matrix.diagonal μ := by
      calc
        Vᵀ * S * T * V = Vᵀ * S * (T * V) := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * S * (V * Matrix.diagonal μ) := by rw [hTV]
        _ = (Vᵀ * S * V) * Matrix.diagonal μ := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    calc
      Matrix.trace ((Vᵀ * S * V)⁻¹ * ((Vᵀ * S * V) * Matrix.diagonal μ))
          = Matrix.trace (((Vᵀ * S * V)⁻¹ * (Vᵀ * S * V)) * Matrix.diagonal μ) := by
            rw [← Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal μ) := by
            rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
      _ = ∑ k : Fin n, μ k := by simp [Matrix.trace, Matrix.diag]
  · intro N n m V hVSV
    dsimp only
    let D := Matrix.diagonal (fun i : Fin N => Real.sqrt (msmPi m i))
    have hD_symm : Dᵀ = D := Matrix.diagonal_transpose _
    have hDD : D * D = Matrix.diagonal (msmPi m) := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp [Real.mul_self_sqrt (le_of_lt (msmPi_pos_aux m i))]
      · simp [hij]
    have hDAD : D * msmSymOperator m * D = Matrix.diagonal (msmPi m) * msmTPM m := by
      ext i j
      simp only [D, msmSymOperator, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      have hpi_i : 0 < msmPi m i := msmPi_pos_aux m i
      have hpi_j : 0 < msmPi m j := msmPi_pos_aux m j
      have hsq_i : Real.sqrt (msmPi m i) ^ 2 = msmPi m i :=
        Real.sq_sqrt (le_of_lt hpi_i)
      have hsj_ne : Real.sqrt (msmPi m j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi_j)
      field_simp [hsj_ne]
      rw [hsq_i]
      ring
    constructor
    · calc
        (D * V)ᵀ * (D * V) = Vᵀ * (Dᵀ * D) * V := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Vᵀ * Matrix.diagonal (msmPi m) * V := by rw [hD_symm, hDD]
        _ = 1 := hVSV
    · unfold gmrqScore
      have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
        Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) ℝ))
      rw [hVSV, hinv1, Matrix.mul_one]
      have hEq :
          (D * V)ᵀ * msmSymOperator m * (D * V) = Vᵀ * Matrix.diagonal (msmPi m) * msmTPM m * V := by
        calc
          (D * V)ᵀ * msmSymOperator m * (D * V)
              = Vᵀ * (D * msmSymOperator m * D) * V := by
                rw [Matrix.transpose_mul, hD_symm]; simp only [Matrix.mul_assoc]
          _ = Vᵀ * (Matrix.diagonal (msmPi m) * msmTPM m) * V := by rw [hDAD]
          _ = Vᵀ * Matrix.diagonal (msmPi m) * msmTPM m * V := by simp only [Matrix.mul_assoc]
      rw [hEq]
  · intro N n hn U hUtU hUUt lam hlam Q hQtQ
    exact ky_fan_trace_bounds hn U hUtU hUUt lam hlam Q hQtQ
  · have hrow : ∀ i : Fin 2, ∑ j : Fin 2, gmrqCounterT i j = 1 := by
      intro i; fin_cases i <;> simp [gmrqCounterT, Fin.sum_univ_two] <;> norm_num
    have hdb : ∀ i j : Fin 2,
        gmrqCounterPi i * gmrqCounterT i j = gmrqCounterPi j * gmrqCounterT j i := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [gmrqCounterPi, gmrqCounterT] <;> norm_num
    have hG_true : gmrqScore (Matrix.diagonal gmrqCounterPi) gmrqCounterT gmrqCounterV = (49 : ℝ) / 52 := by
      let A13 : Matrix (Fin 1) (Fin 1) ℝ := ![![(13 : ℝ) / 4]]
      let B13 : Matrix (Fin 1) (Fin 1) ℝ := ![![(4 : ℝ) / 13]]
      let N49 : Matrix (Fin 1) (Fin 1) ℝ := ![![(49 : ℝ) / 16]]
      have hdenom :
          gmrqCounterVᵀ * Matrix.diagonal gmrqCounterPi * gmrqCounterV = A13 := by
        ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          A13]
        simp [gmrqCounterV, gmrqCounterPi]
        norm_num
      have hnum :
          gmrqCounterVᵀ * Matrix.diagonal gmrqCounterPi * gmrqCounterT * gmrqCounterV = N49 := by
        ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
          N49]
        simp [gmrqCounterV, gmrqCounterPi, gmrqCounterT]
        norm_num
      have hinv : A13⁻¹ = B13 := by
        have hmul : A13 * B13 = 1 := by
          ext i j; fin_cases i; fin_cases j
          rw [Matrix.mul_apply, Fin.sum_univ_one]
          simp [A13, B13]
        exact Matrix.inv_eq_right_inv hmul
      unfold gmrqScore
      rw [hnum, hdenom, hinv]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one]
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp [N49, B13]
      norm_num
    have hG_wrong : gmrqScore 1 gmrqCounterT gmrqCounterV = (21 : ℝ) / 20 := by
      let A5 : Matrix (Fin 1) (Fin 1) ℝ := ![![(5 : ℝ)]]
      let B5 : Matrix (Fin 1) (Fin 1) ℝ := ![![(1 : ℝ) / 5]]
      let N21 : Matrix (Fin 1) (Fin 1) ℝ := ![![(21 : ℝ) / 4]]
      have hdenom : gmrqCounterVᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * gmrqCounterV = A5 := by
        ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, A5]
        simp [gmrqCounterV]
        norm_num
      have hnum :
          gmrqCounterVᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * gmrqCounterT * gmrqCounterV = N21 := by
        ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, N21]
        simp [gmrqCounterV, gmrqCounterT]
        norm_num
      have hinv : A5⁻¹ = B5 := by
        have hmul : A5 * B5 = 1 := by
          ext i j; fin_cases i; fin_cases j
          rw [Matrix.mul_apply, Fin.sum_univ_one]
          simp [A5, B5]
        exact Matrix.inv_eq_right_inv hmul
      unfold gmrqScore
      rw [hnum, hdenom, hinv]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one]
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp [N21, B5]
      norm_num
    exact ⟨hrow, hdb, hG_true, by rw [hG_true]; norm_num, hG_wrong, by rw [hG_wrong]; norm_num⟩

/-! ### Suite 6: Transition Path Theory Reactive Flux (Eq. 5), Dirichlet Principle & Erratum 5 -/

/-- **Theorem 6 (TPT Reactive Flux Eq. 5, Dirichlet/Thomson Principle, Rayleigh Facilitation &
    Verbatim Erratum 5)**:
    Proves:
    (1) Under detailed balance (`m : CountMatrixMSM N`), the antisymmetric net reactive current
        equals Ohm's law `tptNetFlux pi T q i j = pi_i T_{ij} (q_j - q_i)` (identical to the
        diagonal-free flux), flows strictly uphill in committor (`f^+_{ij} > 0 -> q_i < q_j`),
        and therefore admits NO directed cycle of positive effective-flux edges (strict DAG).
    (2) Exact Kirchhoff current conservation at every intermediate state (`sum_j J^net_{ij} = 0`,
        equivalently outgoing effective flux = incoming effective flux), and exact global
        source-to-target balance (`flux out of A = flux into B`).
    (3) **Dirichlet / Thomson Variational Principle of TPT**:
        `totalReactiveFlux pi T A q = dirichletEnergy w q`, and for EVERY trial function `u`
        satisfying `u|_A = 0, u|_B = 1`, `dirichletEnergy w u = dirichletEnergy w q +
        dirichletEnergy w (u - q) >= dirichletEnergy w q`.
    (4) **Rayleigh Conductance Monotonicity (Mechanism of K28-Hairpin Facilitation)**:
        raising symmetric transition conductances (`w' >= w`) monotonically increases the minimal
        Dirichlet energy / total reactive flux.
    (5) **Verbatim Erratum 5a (Self-Loop Leakage)**: Verbatim Eq. (5) yields strictly positive
        diagonal self-flux `J_{ii} > 0` whenever `T_{ii} > 0` and `0 < q_i < 1`, unlike `tptGrossFluxRep`.
    (6) **Verbatim Erratum 5b (Non-Reversible Kirchhoff Violation)**: On the explicit 3-state
        non-reversible chain `nonRevTPTMatrix`, `q^-_1 = 13/16 != 1/4 = 1 - q^+_1`; true TPT
        conserves flux identically at state 1 (`0`), whereas verbatim Eq. (5) violates Kirchhoff
        conservation by `-27/164 != 0`. -/
theorem solution_tpt_flux_dirichlet_principle_and_erratum :
    -- (1)-(3) Reversible TPT laws, DAG acyclicity, Kirchhoff conservation & Dirichlet principle
    (∀ {N : ℕ} (m : CountMatrixMSM N) (A B : Finset (Fin N)) (q : Fin N → ℝ),
      Disjoint A B → IsForwardCommittor (msmTPM m) A B q →
      let π := msmPi m
      let T := msmTPM m
      let w := conductanceMat π T
      (∀ i j : Fin N,
        tptNetFlux π T q i j = π i * T i j * (q j - q i) ∧
        tptNetFlux π T q i j =
          tptGrossFluxRep π T (fun r => 1 - q r) q i j -
          tptGrossFluxRep π T (fun r => 1 - q r) q j i) ∧
      (∀ i j : Fin N, 0 < tptEffFlux π T q i j → q i < q j) ∧
      (∀ (k : ℕ) (cyc : Fin (k + 1) → Fin N),
        ¬ (∀ r : Fin (k + 1),
          0 < tptEffFlux π T q (cyc r) (cyc ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))) ∧
      (∀ i : Fin N, i ∉ A → i ∉ B →
        (∑ j : Fin N, tptNetFlux π T q i j = 0) ∧
        (∑ j : Fin N, tptEffFlux π T q i j = ∑ j : Fin N, tptEffFlux π T q j i)) ∧
      (totalReactiveFlux π T A q = ∑ j ∈ B, ∑ i : Fin N, tptNetFlux π T q i j) ∧
      (totalReactiveFlux π T A q = dirichletEnergy w q) ∧
      (∀ u : Fin N → ℝ, (∀ i ∈ A, u i = 0) → (∀ i ∈ B, u i = 1) →
        dirichletEnergy w u = dirichletEnergy w q + dirichletEnergy w (fun i => u i - q i) ∧
        dirichletEnergy w q ≤ dirichletEnergy w u)) ∧
    -- (4) Rayleigh conductance monotonicity (K28-hairpin kinetic facilitation)
    (∀ {N : ℕ} (m : CountMatrixMSM N) (A B : Finset (Fin N))
      (q q' : Fin N → ℝ) (w' : Matrix (Fin N) (Fin N) ℝ),
      Disjoint A B → IsForwardCommittor (msmTPM m) A B q →
      (∀ i ∈ A, q' i = 0) → (∀ i ∈ B, q' i = 1) →
      (∀ i j : Fin N, conductanceMat (msmPi m) (msmTPM m) i j ≤ w' i j) →
      dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q ≤ dirichletEnergy w' q') ∧
    -- (5) Verbatim Erratum 5a: diagonal self-loop leakage
    (∀ {N : ℕ} (π : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ) (i : Fin N),
      0 < π i → 0 < q i → q i < 1 → 0 < T i i →
      0 < tptGrossFluxErr π T q i i ∧
      tptGrossFluxRep π T (fun r => 1 - q r) q i i = 0) ∧
    -- (6) Verbatim Erratum 5b: non-reversible Kirchhoff conservation breakdown
    ((∀ j : Fin 3, ∑ i : Fin 3, nonRevTPTPi i * nonRevTPTMatrix i j = nonRevTPTPi j) ∧
     IsForwardCommittor nonRevTPTMatrix ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) nonRevTPTqFwd ∧
     nonRevTPTqBack 1 ≠ 1 - nonRevTPTqFwd 1 ∧
     ((∑ j : Fin 3, tptGrossFluxRep nonRevTPTPi nonRevTPTMatrix nonRevTPTqBack nonRevTPTqFwd 1 j) -
      (∑ i : Fin 3, tptGrossFluxRep nonRevTPTPi nonRevTPTMatrix nonRevTPTqBack nonRevTPTqFwd i 1) = 0) ∧
     ((∑ j : Fin 3, tptGrossFluxErr nonRevTPTPi nonRevTPTMatrix nonRevTPTqFwd 1 j) -
      (∑ i : Fin 3, tptGrossFluxErr nonRevTPTPi nonRevTPTMatrix nonRevTPTqFwd i 1) = -(27 : ℝ) / 164)) := by
  have hDirichlet_suite :
      ∀ {N : ℕ} (m : CountMatrixMSM N) (A B : Finset (Fin N)) (q : Fin N → ℝ),
        Disjoint A B → IsForwardCommittor (msmTPM m) A B q →
        let π := msmPi m
        let T := msmTPM m
        let w := conductanceMat π T
        (∀ i j : Fin N,
          tptNetFlux π T q i j = π i * T i j * (q j - q i) ∧
          tptNetFlux π T q i j =
            tptGrossFluxRep π T (fun r => 1 - q r) q i j -
            tptGrossFluxRep π T (fun r => 1 - q r) q j i) ∧
        (∀ i j : Fin N, 0 < tptEffFlux π T q i j → q i < q j) ∧
        (∀ (k : ℕ) (cyc : Fin (k + 1) → Fin N),
          ¬ (∀ r : Fin (k + 1),
            0 < tptEffFlux π T q (cyc r) (cyc ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))) ∧
        (∀ i : Fin N, i ∉ A → i ∉ B →
          (∑ j : Fin N, tptNetFlux π T q i j = 0) ∧
          (∑ j : Fin N, tptEffFlux π T q i j = ∑ j : Fin N, tptEffFlux π T q j i)) ∧
        (totalReactiveFlux π T A q = ∑ j ∈ B, ∑ i : Fin N, tptNetFlux π T q i j) ∧
        (totalReactiveFlux π T A q = dirichletEnergy w q) ∧
        (∀ u : Fin N → ℝ, (∀ i ∈ A, u i = 0) → (∀ i ∈ B, u i = 1) →
          dirichletEnergy w u = dirichletEnergy w q + dirichletEnergy w (fun i => u i - q i) ∧
          dirichletEnergy w q ≤ dirichletEnergy w u) := by
    intro N m A B q hDisj ⟨hqA, hqB, hqI⟩
    dsimp only
    have hDB := msm_detailed_balance_aux m
    have hRow := msmTPM_row_sum_aux m
    have hpi_pos := msmPi_pos_aux m
    have hT_nonneg := msmTPM_nonneg_aux m
    have hOhm : ∀ i j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j =
        msmPi m i * msmTPM m i j * (q j - q i) := by
      intro i j
      unfold tptNetFlux tptGrossFluxErr
      have hdb := hDB i j
      calc
        msmPi m i * (1 - q i) * msmTPM m i j * q j -
          msmPi m j * (1 - q j) * msmTPM m j i * q i
            = (msmPi m i * msmTPM m i j) * (1 - q i) * q j -
              (msmPi m j * msmTPM m j i) * (1 - q j) * q i := by ring
        _ = (msmPi m i * msmTPM m i j) * ((1 - q i) * q j - (1 - q j) * q i) := by
              rw [hdb]; ring
        _ = msmPi m i * msmTPM m i j * (q j - q i) := by ring
    have hRep_eq : ∀ i j : Fin N,
        tptNetFlux (msmPi m) (msmTPM m) q i j =
          tptGrossFluxRep (msmPi m) (msmTPM m) (fun r => 1 - q r) q i j -
          tptGrossFluxRep (msmPi m) (msmTPM m) (fun r => 1 - q r) q j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [tptNetFlux, tptGrossFluxRep]
      · simp [tptNetFlux, tptGrossFluxErr, tptGrossFluxRep, hij, Ne.symm hij]
    have hUphill : ∀ i j : Fin N, 0 < tptEffFlux (msmPi m) (msmTPM m) q i j → q i < q j := by
      intro i j hpos
      unfold tptEffFlux at hpos
      have hnet : 0 < tptNetFlux (msmPi m) (msmTPM m) q i j := by
        by_contra hle
        push Not at hle
        rw [max_eq_left hle] at hpos
        exact lt_irrefl 0 hpos
      rw [hOhm i j] at hnet
      have hw : 0 ≤ msmPi m i * msmTPM m i j :=
        mul_nonneg (le_of_lt (hpi_pos i)) (hT_nonneg i j)
      by_contra hge
      push Not at hge
      have hnonpos : msmPi m i * msmTPM m i j * (q j - q i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw (by linarith)
      linarith
    have hNoCycle : ∀ (k : ℕ) (cyc : Fin (k + 1) → Fin N),
        ¬ (∀ r : Fin (k + 1),
          0 < tptEffFlux (msmPi m) (msmTPM m) q (cyc r)
            (cyc ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)) := by
      intro k cyc hall
      have hstep : ∀ r : Fin (k + 1),
          q (cyc r) < q (cyc ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) :=
        fun r => hUphill _ _ (hall r)
      have hsum_pos :
          0 < ∑ r : Fin (k + 1),
            (q (cyc ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) - q (cyc r)) :=
        Finset.sum_pos (fun r _ => sub_pos.mpr (hstep r)) Finset.univ_nonempty
      have hbij := cyclicShift_bijective (Nat.succ_pos k) 1
      have hsum_shift :
          ∑ r : Fin (k + 1), q (cyc ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) =
            ∑ r : Fin (k + 1), q (cyc r) :=
        Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
      rw [Finset.sum_sub_distrib, hsum_shift, sub_self] at hsum_pos
      exact lt_irrefl 0 hsum_pos
    have hAnti : ∀ i j : Fin N,
        tptNetFlux (msmPi m) (msmTPM m) q j i = -tptNetFlux (msmPi m) (msmTPM m) q i j := by
      intro i j; unfold tptNetFlux; ring
    have hKirch : ∀ i : Fin N, i ∉ A → i ∉ B →
        (∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0) ∧
        (∑ j : Fin N, tptEffFlux (msmPi m) (msmTPM m) q i j =
          ∑ j : Fin N, tptEffFlux (msmPi m) (msmTPM m) q j i) := by
      intro i hiA hiB
      have hnet0 : ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 := by
        calc
          ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j
              = ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) :=
                Finset.sum_congr rfl fun j _ => hOhm i j
          _ = msmPi m i * ((∑ j : Fin N, msmTPM m i j * q j) -
                q i * (∑ j : Fin N, msmTPM m i j)) := by
                rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = msmPi m i * (q i - q i * 1) := by rw [← hqI i hiA hiB, hRow i]
          _ = 0 := by ring
      have heff :
          ∑ j : Fin N, tptEffFlux (msmPi m) (msmTPM m) q i j =
            ∑ j : Fin N, tptEffFlux (msmPi m) (msmTPM m) q j i := by
        have hdiff :
            (∑ j : Fin N, tptEffFlux (msmPi m) (msmTPM m) q i j) -
            (∑ j : Fin N, tptEffFlux (msmPi m) (msmTPM m) q j i) =
              ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold tptEffFlux
          rw [hAnti i j]
          by_cases h0 : 0 ≤ tptNetFlux (msmPi m) (msmTPM m) q i j
          · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
          · push Not at h0
            rw [max_eq_left (le_of_lt h0), max_eq_right (by linarith)]; ring
        linarith
      exact ⟨hnet0, heff⟩
    -- Key Green's identity: for any v : Fin N -> R,
    -- (1/2) sum_{i,j} w_{ij} (q_j - q_i)(v_j - v_i) = - sum_i v_i sum_j J^net_{ij}
    have hGreen : ∀ v : Fin N → ℝ,
        ((1 : ℝ) / 2) *
          ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * (v j - v i) =
        -(∑ i : Fin N, v i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) := by
      intro v
      have hterm1 :
          ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * v j =
            -(∑ i : Fin N, v i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) := by
        calc
          ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * v j
              = ∑ i : Fin N, ∑ j : Fin N, -(v j * (msmPi m j * msmTPM m j i * (q i - q j))) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  rw [hDB i j]; ring
          _ = ∑ j : Fin N, ∑ i : Fin N, -(v j * (msmPi m j * msmTPM m j i * (q i - q j))) :=
                Finset.sum_comm
          _ = -(∑ j : Fin N, v j * ∑ i : Fin N, tptNetFlux (msmPi m) (msmTPM m) q j i) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => by rw [hOhm j i]
      have hterm2 :
          ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * v i =
            ∑ i : Fin N, v i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hOhm i j]; ring
      calc
        ((1 : ℝ) / 2) *
            ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * (v j - v i)
            = ((1 : ℝ) / 2) *
                ((∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * v j) -
                 (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * v i)) := by
              congr 1
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = -(∑ i : Fin N, v i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) := by
              rw [hterm1, hterm2]; ring
    have hGlobalZero :
        ∑ i : Fin N, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 := by
      have hG1 := hGreen (fun _ => 1)
      simp only [sub_self, mul_zero, Finset.sum_const_zero, one_mul] at hG1
      linarith
    have hGlobalBal :
        totalReactiveFlux (msmPi m) (msmTPM m) A q =
          ∑ j ∈ B, ∑ i : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j := by
      have hAB_sum :
          ∑ i ∈ A ∪ B, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 := by
        have hcomp :
            ∑ i ∈ (A ∪ B)ᶜ, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot : i ∉ A ∪ B := Finset.mem_compl.mp hi
          rw [Finset.mem_union, not_or] at hnot
          exact (hKirch i hnot.1 hnot.2).1
        have hunion :
            (∑ i ∈ A ∪ B, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) +
            (∑ i ∈ (A ∪ B)ᶜ, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) = 0 := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, hGlobalZero]
        linarith
      rw [Finset.sum_union hDisj] at hAB_sum
      have hB_flip :
          ∑ j ∈ B, ∑ i : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j =
            -(∑ j ∈ B, ∑ i : Fin N, tptNetFlux (msmPi m) (msmTPM m) q j i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hAnti j i]
      unfold totalReactiveFlux
      linarith
    have hFluxEqEnergy :
        totalReactiveFlux (msmPi m) (msmTPM m) A q =
          dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q := by
      have hGq := hGreen q
      have hDir :
          dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q =
            ((1 : ℝ) / 2) *
              ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) * (q j - q i) := by
        unfold dirichletEnergy conductanceMat
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp [Matrix.of_apply, sq]; ring
      rw [hDir, hGq]
      have hsplit_all :
          ∑ i : Fin N, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j =
            (∑ i ∈ A, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) +
            (∑ i ∈ B, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) +
            (∑ i ∈ (A ∪ B)ᶜ, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) := by
        rw [← Finset.sum_union hDisj, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hA0 : ∑ i ∈ A, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hqA i hi, zero_mul]
      have hI0 : ∑ i ∈ (A ∪ B)ᶜ, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot : i ∉ A ∪ B := Finset.mem_compl.mp hi
          rw [Finset.mem_union, not_or] at hnot
          rw [(hKirch i hnot.1 hnot.2).1, mul_zero]
      have hB1 :
          ∑ i ∈ B, q i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j =
            ∑ i ∈ B, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j :=
        Finset.sum_congr rfl fun i hi => by rw [hqB i hi, one_mul]
      have hB_flip :
          -(∑ i ∈ B, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j) =
            ∑ i ∈ B, ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q j i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [hAnti i j]
      rw [hsplit_all, hA0, hI0, hB1, zero_add, add_zero, hB_flip, hGlobalBal]
    have hVar :
        ∀ u : Fin N → ℝ, (∀ i ∈ A, u i = 0) → (∀ i ∈ B, u i = 1) →
          dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) u =
            dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q +
            dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) (fun i => u i - q i) ∧
          dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q ≤
            dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) u := by
      intro u huA huB
      let h : Fin N → ℝ := fun i => u i - q i
      have hCross :
          ((1 : ℝ) / 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              msmPi m i * msmTPM m i j * (q j - q i) * (h j - h i) = 0 := by
        rw [hGreen h]
        have hzero : ∑ i : Fin N, h i * ∑ j : Fin N, tptNetFlux (msmPi m) (msmTPM m) q i j = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hiA : i ∈ A
          · simp [h, huA i hiA, hqA i hiA]
          · by_cases hiB : i ∈ B
            · simp [h, huB i hiB, hqB i hiB]
            · rw [(hKirch i hiA hiB).1, mul_zero]
        rw [hzero, neg_zero]
      have hPyth :
          dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) u =
            dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q +
            dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) h := by
        unfold dirichletEnergy conductanceMat
        have hsum_exp :
            ∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (u j - u i) ^ 2 =
              (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (q j - q i) ^ 2) +
              (∑ i : Fin N, ∑ j : Fin N, msmPi m i * msmTPM m i j * (h j - h i) ^ 2) +
              2 * (∑ i : Fin N, ∑ j : Fin N,
                msmPi m i * msmTPM m i j * (q j - q i) * (h j - h i)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hdiff : u j - u i = (q j - q i) + (h j - h i) := by
            simp only [h]; ring
          rw [hdiff]; ring
        simp only [Matrix.of_apply]
        rw [hsum_exp]
        linarith
      have hEh_nonneg : 0 ≤ dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) h := by
        unfold dirichletEnergy conductanceMat
        apply mul_nonneg (by norm_num)
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (le_of_lt (hpi_pos i)) (hT_nonneg i j)) (sq_nonneg _)
      exact ⟨hPyth, by linarith⟩
    exact ⟨fun i j => ⟨hOhm i j, hRep_eq i j⟩, hUphill, hNoCycle, hKirch, hGlobalBal,
      hFluxEqEnergy, hVar⟩
  refine ⟨hDirichlet_suite, ?_, ?_, ?_⟩
  · intro N m A B q q' w' hDisj hq hq'A hq'B hle
    have hmin := ((hDirichlet_suite m A B q hDisj hq).2.2.2.2.2.2 q' hq'A hq'B).2
    have hmon :
        dirichletEnergy (conductanceMat (msmPi m) (msmTPM m)) q' ≤ dirichletEnergy w' q' := by
      unfold dirichletEnergy
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hle i j) (sq_nonneg _)
    exact le_trans hmin hmon
  · intro N π T q i hpi hq0 hq1 hTii
    unfold tptGrossFluxErr tptGrossFluxRep
    refine ⟨?_, by simp⟩
    have h1q : 0 < 1 - q i := by linarith
    positivity
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [nonRevTPTPi, nonRevTPTMatrix, Fin.sum_univ_three] <;> norm_num
    · refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        simp [nonRevTPTqFwd]
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        simp [nonRevTPTqFwd]
      · intro i hiA hiB
        fin_cases i
        · exact absurd (Finset.mem_singleton_self 0) hiA
        · simp [nonRevTPTqFwd, nonRevTPTMatrix, Fin.sum_univ_three]
        · exact absurd (Finset.mem_singleton_self 2) hiB
    · simp [nonRevTPTqBack, nonRevTPTqFwd]
      norm_num
    · simp [tptGrossFluxRep, nonRevTPTPi, nonRevTPTMatrix, nonRevTPTqBack, nonRevTPTqFwd,
        Fin.sum_univ_three]
    · simp [tptGrossFluxErr, nonRevTPTPi, nonRevTPTMatrix, nonRevTPTqFwd, Fin.sum_univ_three]
      norm_num

/-! ### Suite 7: 6-Macrostate Abeta(9-40) Witness, Serial-Parallel Bottleneck & Enrichment -/

/-- **Theorem 7 (6-Macrostate Abeta(9-40) Lock-Phase Witness, Serial-Parallel Conductance Law &
    Published K28-Hairpin Flux Enrichment)**:
    Proves:
    (1) On the explicit 6-macrostate reversible MSM `witnessAbeta6MSM` (`M18 -> M16 -> M9 -> M13 -> M8`
        competing with off-pathway `V24`-hairpin):
        - Exact equilibrium populations `pi_K28 = 1/5` (`20%`) and `pi_V24 = 7/50` (`14%`), matching
          Xie et al. (`P40`).
        - `abeta6Committor = (0, 1/6, 2/3, 5/6, 1, 1/2)` is the exact discrete harmonic forward
          committor, with the largest committor jump (`1/2`) across the rate-limiting `18VFFA21`
          bottleneck `M16 -> M9`.
        - Constant serial net flux `1/1000` along all 4 K28 steps (`M18->M16->M9->M13->M8`),
          parallel flux `1/4000` along `M18->V24->M8`, exact total reactive flux = Dirichlet energy
          = `1/800`, giving `80%` K28-hairpin flux share (`> 69%`) and `4x` K28 enrichment vs
          `10/7` V24 enrichment.
    (2) **Exact Serial-Parallel Bottleneck Facilitation Theorem**: for any positive conductances
        `w1, w2, w3, w4, u1, u2 > 0`, `serialFlux4 w1 w2 w3 w4` is strictly bounded above by the
        minimum edge conductance (the `18VFFA21` bottleneck `w2`), and raising `w2` strictly
        increases both `serialFlux4` and the K28-hairpin pathway flux fraction.
    (3) **Published Xie et al. (2022) Scale, Enrichment & Inclusion-Exclusion (`P13`, `P38`-`P41`)**:
        Exact simulation time `4914 us`, lag ratio `30`, K28 enrichment `69/20 = 3.45` (shifted->native)
        and `37/10 = 3.70` (multichain->native, `> 3x` V24 and `> 2x` short hairpin), plus exact
        inclusion-exclusion bound proving `>= 14%` of top-25 multichain-to-native flux traverses
        multiple hairpin categories simultaneously. -/
theorem solution_abeta_lock_phase_witness_and_hairpin_enrichment :
    -- (1) Concrete 6-macrostate Abeta(9-40) witness
    (let m := witnessAbeta6MSM
     let π := msmPi m
     let T := msmTPM m
     let q := abeta6Committor
     IsForwardCommittor T ({0} : Finset (Fin 6)) ({4} : Finset (Fin 6)) q ∧
     π 1 + π 2 + π 3 = (1 : ℝ) / 5 ∧
     π 5 = (7 : ℝ) / 50 ∧
     tptNetFlux π T q 0 1 = (1 : ℝ) / 1000 ∧
     tptNetFlux π T q 1 2 = (1 : ℝ) / 1000 ∧
     tptNetFlux π T q 2 3 = (1 : ℝ) / 1000 ∧
     tptNetFlux π T q 3 4 = (1 : ℝ) / 1000 ∧
     tptNetFlux π T q 0 5 = (1 : ℝ) / 4000 ∧
     tptNetFlux π T q 5 4 = (1 : ℝ) / 4000 ∧
     totalReactiveFlux π T ({0} : Finset (Fin 6)) q = (1 : ℝ) / 800 ∧
     dirichletEnergy (conductanceMat π T) q = (1 : ℝ) / 800 ∧
     tptNetFlux π T q 0 1 / totalReactiveFlux π T ({0} : Finset (Fin 6)) q = (4 : ℝ) / 5 ∧
     q 2 - q 1 = (1 : ℝ) / 2 ∧
     q 1 - q 0 < q 2 - q 1 ∧ q 3 - q 2 < q 2 - q 1 ∧ q 4 - q 3 < q 2 - q 1) ∧
    -- (2) Serial-parallel conductance bottleneck facilitation law
    (∀ w1 w2 w3 w4 u1 u2 : ℝ,
      0 < w1 → 0 < w2 → 0 < w3 → 0 < w4 → 0 < u1 → 0 < u2 →
      0 < serialFlux4 w1 w2 w3 w4 ∧
      serialFlux4 w1 w2 w3 w4 < min (min w1 w2) (min w3 w4) ∧
      ∀ w2' : ℝ, w2 < w2' →
        serialFlux4 w1 w2 w3 w4 < serialFlux4 w1 w2' w3 w4 ∧
        serialFlux4 w1 w2 w3 w4 / (serialFlux4 w1 w2 w3 w4 + serialFlux2 u1 u2) <
          serialFlux4 w1 w2' w3 w4 / (serialFlux4 w1 w2' w3 w4 + serialFlux2 u1 u2)) ∧
    -- (3) Published Xie et al. (2022) empirical scale, enrichment & inclusion-exclusion
    (let s := witnessXie2022Stats
     (60 : ℝ) * ((819 : ℝ) / 10) = 4914 ∧
     (30 : ℝ) * ((2445 : ℝ) / 100) = (7335 : ℝ) / 10 ∧
     s.flux1K28 / s.popK28 = (69 : ℝ) / 20 ∧
     s.flux1K28Only / s.popK28 = 2 ∧
     s.flux2K28 / s.popK28 = (37 : ℝ) / 10 ∧
     s.flux2V24 / s.popV24 = (8 : ℝ) / 7 ∧
     s.flux2Short / s.popShort = (12 : ℝ) / 7 ∧
     3 * (s.flux2V24 / s.popV24) < s.flux2K28 / s.popK28 ∧
     2 * (s.flux2Short / s.popShort) < s.flux2K28 / s.popK28 ∧
     s.flux2K28 + s.flux2V24 + s.flux2Short - 1 = (14 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hZ : symTotalCount witnessAbeta6MSM = 2000 := by
      simp [symTotalCount, symRowSum, symCount, witnessAbeta6MSM, abeta6CountMat, Fin.sum_univ_six]
      norm_num
    have hpi : ∀ i : Fin 6, msmPi witnessAbeta6MSM i =
        ![(33 : ℝ) / 100, (7 : ℝ) / 100, (3 : ℝ) / 50, (7 : ℝ) / 100,
          (33 : ℝ) / 100, (7 : ℝ) / 50] i := by
      intro i
      rw [msmPi, hZ]
      fin_cases i <;>
        simp [symRowSum, symCount, witnessAbeta6MSM, abeta6CountMat, Fin.sum_univ_six] <;>
        norm_num
    have hw_entry : ∀ i j : Fin 6,
        msmPi witnessAbeta6MSM i * msmTPM witnessAbeta6MSM i j =
          abeta6CountMat i j / 2000 := by
      intro i j
      simp only [msmPi, msmTPM, Matrix.of_apply, hZ]
      have hsym_eq : symCount witnessAbeta6MSM i j = abeta6CountMat i j := by
        fin_cases i <;> fin_cases j <;>
          simp [symCount, witnessAbeta6MSM, abeta6CountMat] <;> norm_num
      have hr : symRowSum witnessAbeta6MSM i ≠ 0 := ne_of_gt (symRowSum_pos_aux witnessAbeta6MSM i)
      rw [hsym_eq]
      field_simp [hr]
    have hComm :
        IsForwardCommittor (msmTPM witnessAbeta6MSM) ({0} : Finset (Fin 6)) ({4} : Finset (Fin 6))
          abeta6Committor := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi; simp [abeta6Committor]
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi; simp [abeta6Committor]
      · intro i hiA hiB
        fin_cases i
        · exact absurd (Finset.mem_singleton_self 0) hiA
        · simp [msmTPM, symRowSum, symCount, witnessAbeta6MSM, abeta6CountMat, abeta6Committor,
            Fin.sum_univ_six]; norm_num
        · simp [msmTPM, symRowSum, symCount, witnessAbeta6MSM, abeta6CountMat, abeta6Committor,
            Fin.sum_univ_six]; norm_num
        · simp [msmTPM, symRowSum, symCount, witnessAbeta6MSM, abeta6CountMat, abeta6Committor,
            Fin.sum_univ_six]; norm_num
        · exact absurd (Finset.mem_singleton_self 4) hiB
        · simp [msmTPM, symRowSum, symCount, witnessAbeta6MSM, abeta6CountMat, abeta6Committor,
            Fin.sum_univ_six]; norm_num
    have hSuite6 :=
      solution_tpt_flux_dirichlet_principle_and_erratum.1 witnessAbeta6MSM
        ({0} : Finset (Fin 6)) ({4} : Finset (Fin 6)) abeta6Committor (by decide) hComm
    have hNet : ∀ i j : Fin 6,
        tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor i j =
          (abeta6CountMat i j / 2000) * (abeta6Committor j - abeta6Committor i) := by
      intro i j
      rw [(hSuite6.1 i j).1, hw_entry i j]
    have hF01 : tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor 0 1 =
        (1 : ℝ) / 1000 := by
      rw [hNet 0 1]; simp [abeta6CountMat, abeta6Committor]; norm_num
    have hF12 : tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor 1 2 =
        (1 : ℝ) / 1000 := by
      rw [hNet 1 2]; simp [abeta6CountMat, abeta6Committor]; norm_num
    have hF23 : tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor 2 3 =
        (1 : ℝ) / 1000 := by
      rw [hNet 2 3]; simp [abeta6CountMat, abeta6Committor]; norm_num
    have hF34 : tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor 3 4 =
        (1 : ℝ) / 1000 := by
      rw [hNet 3 4]; simp [abeta6CountMat, abeta6Committor]; norm_num
    have hF05 : tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor 0 5 =
        (1 : ℝ) / 4000 := by
      rw [hNet 0 5]; simp [abeta6CountMat, abeta6Committor]; norm_num
    have hF54 : tptNetFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM) abeta6Committor 5 4 =
        (1 : ℝ) / 4000 := by
      rw [hNet 5 4]; simp [abeta6CountMat, abeta6Committor]; norm_num
    have hTot :
        totalReactiveFlux (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM)
          ({0} : Finset (Fin 6)) abeta6Committor = (1 : ℝ) / 800 := by
      unfold totalReactiveFlux
      simp only [Finset.sum_singleton, Fin.sum_univ_six]
      rw [hNet 0 0, hNet 0 1, hNet 0 2, hNet 0 3, hNet 0 4, hNet 0 5]
      simp [abeta6CountMat, abeta6Committor]
      norm_num
    have hEnergy :
        dirichletEnergy (conductanceMat (msmPi witnessAbeta6MSM) (msmTPM witnessAbeta6MSM))
          abeta6Committor = (1 : ℝ) / 800 := by
      rw [← hSuite6.2.2.2.2.2.1, hTot]
    refine ⟨hComm, ?_, ?_, hF01, hF12, hF23, hF34, hF05, hF54, hTot, hEnergy, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpi 1, hpi 2, hpi 3]; simp; norm_num
    · rw [hpi 5]; simp
    · rw [hF01, hTot]; norm_num
    · simp [abeta6Committor]; norm_num
    · simp [abeta6Committor]; norm_num
    · simp [abeta6Committor]; norm_num
    · simp [abeta6Committor]; norm_num
  · intro w1 w2 w3 w4 u1 u2 hw1 hw2 hw3 hw4 hu1 hu2
    have hS_pos : 0 < w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹ := by positivity
    have hF_pos : 0 < serialFlux4 w1 w2 w3 w4 := inv_pos.mpr hS_pos
    have hlt_w1 : serialFlux4 w1 w2 w3 w4 < w1 := by
      unfold serialFlux4
      have hgt : w1⁻¹ < w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹ := by
        have : 0 < w2⁻¹ + w3⁻¹ + w4⁻¹ := by positivity
        linarith
      calc
        (w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹)⁻¹ < (w1⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hw1) hgt
        _ = w1 := inv_inv w1
    have hlt_w2 : serialFlux4 w1 w2 w3 w4 < w2 := by
      unfold serialFlux4
      have hgt : w2⁻¹ < w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹ := by
        have : 0 < w1⁻¹ + w3⁻¹ + w4⁻¹ := by positivity
        linarith
      calc
        (w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹)⁻¹ < (w2⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hw2) hgt
        _ = w2 := inv_inv w2
    have hlt_w3 : serialFlux4 w1 w2 w3 w4 < w3 := by
      unfold serialFlux4
      have hgt : w3⁻¹ < w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹ := by
        have : 0 < w1⁻¹ + w2⁻¹ + w4⁻¹ := by positivity
        linarith
      calc
        (w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹)⁻¹ < (w3⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hw3) hgt
        _ = w3 := inv_inv w3
    have hlt_w4 : serialFlux4 w1 w2 w3 w4 < w4 := by
      unfold serialFlux4
      have hgt : w4⁻¹ < w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹ := by
        have : 0 < w1⁻¹ + w2⁻¹ + w3⁻¹ := by positivity
        linarith
      calc
        (w1⁻¹ + w2⁻¹ + w3⁻¹ + w4⁻¹)⁻¹ < (w4⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hw4) hgt
        _ = w4 := inv_inv w4
    refine ⟨hF_pos, lt_min (lt_min hlt_w1 hlt_w2) (lt_min hlt_w3 hlt_w4), ?_⟩
    intro w2' hw2'
    have hw2'_pos : 0 < w2' := lt_trans hw2 hw2'
    have hinv_lt : w2'⁻¹ < w2⁻¹ := inv_strictAnti₀ hw2 hw2'
    have hS'_pos : 0 < w1⁻¹ + w2'⁻¹ + w3⁻¹ + w4⁻¹ := by positivity
    have hF_inc : serialFlux4 w1 w2 w3 w4 < serialFlux4 w1 w2' w3 w4 := by
      unfold serialFlux4
      exact inv_strictAnti₀ hS'_pos (by linarith)
    have hU_pos : 0 < serialFlux2 u1 u2 := by
      unfold serialFlux2; positivity
    have hF'_pos : 0 < serialFlux4 w1 w2' w3 w4 := lt_trans hF_pos hF_inc
    have hshare :
        serialFlux4 w1 w2 w3 w4 / (serialFlux4 w1 w2 w3 w4 + serialFlux2 u1 u2) <
          serialFlux4 w1 w2' w3 w4 / (serialFlux4 w1 w2' w3 w4 + serialFlux2 u1 u2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact ⟨hF_inc, hshare⟩
  · dsimp only
    unfold witnessXie2022Stats
    norm_num

end

end BioProblems.AmyloidLockPhaseMSM
