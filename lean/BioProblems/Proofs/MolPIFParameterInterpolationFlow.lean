import BioProblems.Statements.MolPIFParameterInterpolationFlow

/-!
# Formal Proofs for MolPIF: A Parameter Interpolation Flow Model for Molecule Generation

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
3 verbatim published errata (`Eq. 10` missing exponent `2` in `gamma^t`, `Eq. 9` terminal gap
`f(1) = 1 - gamma != 1`, `Eq. 4` Dirichlet zero-concentration pathology) for Jin et al. (2026,
*Bioinformatics* `btag323`, `PMC13242795.xml`).
-/

namespace BioProblems.MolPIFParameterInterpolationFlow

noncomputable section

open Finset

/-! ### Suite 1: Exponential Schedule Bounds, Monotonicity & Positive Variance (`Eqs. 5, 7, 9`) -/

theorem solution_exponential_schedule_bounds_and_monotonicity :
    (∀ gamma : ℝ, 0 < gamma → schedF gamma 0 = 0) ∧
    (∀ gamma t : ℝ, 0 < gamma → gamma < 1 → 0 ≤ t →
      0 ≤ schedF gamma t ∧ schedF gamma t < 1) ∧
    (∀ gamma t1 t2 : ℝ, 0 < gamma → gamma < 1 → t1 < t2 →
      schedF gamma t1 < schedF gamma t2) ∧
    (∀ gamma t eps0 : ℝ, 0 < gamma → 0 < eps0 →
      interpEps (schedF gamma t) eps0 = gamma ^ t * eps0 ∧
      0 < interpEps (schedF gamma t) eps0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gamma _
    unfold schedF; simp
  · intro gamma t hg0 hg1 ht
    unfold schedF
    have hp : 0 < gamma ^ t := Real.rpow_pos_of_pos hg0 t
    have hle : gamma ^ t ≤ 1 := Real.rpow_le_one (le_of_lt hg0) (le_of_lt hg1) ht
    constructor <;> linarith
  · intro gamma t1 t2 hg0 hg1 hlt
    unfold schedF
    have hdec : gamma ^ t2 < gamma ^ t1 := Real.rpow_lt_rpow_of_exponent_gt hg0 hg1 hlt
    linarith
  · intro gamma t eps0 hg0 he0
    unfold interpEps schedF
    have heq : (1 - (1 - gamma ^ t)) * eps0 = gamma ^ t * eps0 := by ring
    rw [heq]
    exact ⟨rfl, mul_pos (Real.rpow_pos_of_pos hg0 t) he0⟩

/-! ### Suite 2: Dirichlet Simplex Conservation & Strict Interior Positivity (`Eqs. 6, 8`) -/

theorem solution_dirichlet_simplex_conservation_and_interior_positivity :
    (∀ {K : ℕ} (f : ℝ) (onehot : Fin K → ℝ), 0 < K →
      (∑ i : Fin K, onehot i = 1) →
      ∑ i : Fin K, interpDir f onehot i = 1) ∧
    (∀ {K : ℕ} (f : ℝ) (onehot : Fin K → ℝ) (i : Fin K), 0 < K →
      0 ≤ f → f < 1 → 0 ≤ onehot i →
      0 < interpDir f onehot i) ∧
    (∀ {K : ℕ} (onehot : Fin K → ℝ) (i : Fin K),
      interpDir 0 onehot i = 1 / (K : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K f onehot hK hsum
    unfold interpDir
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hK)
    field_simp [hK0]; ring
  · intro K f onehot i hK hf0 hf1 ho
    unfold interpDir
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have h1 : 0 ≤ f * onehot i := mul_nonneg hf0 ho
    have h2 : 0 < (1 - f) * (1 / (K : ℝ)) := mul_pos (sub_pos.mpr hf1) (div_pos one_pos hKpos)
    linarith
  · intro K onehot i
    unfold interpDir; ring

/-! ### Suite 3: Dirichlet Target-Class Dominance & Contrast Gap (`Eqs. 6, 8`) -/

theorem solution_dirichlet_mean_and_concentration_sharpness :
    (∀ {K : ℕ} (f : ℝ) (onehot : Fin K → ℝ) (i0 j : Fin K),
      onehot i0 = 1 → onehot j = 0 →
      interpDir f onehot i0 - interpDir f onehot j = f) ∧
    (∀ {K : ℕ} (f : ℝ) (onehot : Fin K → ℝ) (i0 j : Fin K), 2 ≤ K →
      0 < f → onehot i0 = 1 → onehot j = 0 →
      interpDir f onehot j < 1 / (K : ℝ) ∧ 1 / (K : ℝ) < interpDir f onehot i0) := by
  refine ⟨?_, ?_⟩
  · intro K f onehot i0 j hi0 hj
    unfold interpDir
    rw [hi0, hj]; ring
  · intro K f onehot i0 j hK hf hi0 hj
    unfold interpDir
    rw [hi0, hj]
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
    have hinv_pos : 0 < 1 / (K : ℝ) := div_pos one_pos hKpos
    have hinv_lt1 : 1 / (K : ℝ) < 1 := (div_lt_one hKpos).mpr (by linarith)
    constructor <;> nlinarith

/-! ### Suite 4: Exact Isotropic Gaussian KL Divergence Derivation (`Eqs. 1, 5, 7, 9`) -/

theorem solution_exact_gaussian_kl_derivation :
    (∀ gamma t eps0 xHat xData : ℝ, 0 < gamma → 0 < eps0 →
      let f := schedF gamma t
      let eps_t := interpEps f eps0
      (interpMu f xHat - interpMu f xData) ^ 2 / (2 * eps_t ^ 2) =
        gaussKLWeightExact gamma t eps0 * (xHat - xData) ^ 2) ∧
    (∀ gamma t eps0 : ℝ, 0 < gamma →
      gaussKLWeightExact gamma t eps0 = (1 - gamma ^ t) ^ 2 / (2 * gamma ^ (2 * t) * eps0 ^ 2)) ∧
    (∀ gamma t eps0 : ℝ, 0 < gamma → gamma < 1 → 0 < t → 0 < eps0 →
      0 < gaussKLWeightExact gamma t eps0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro gamma t eps0 xHat xData hg0 he0
    dsimp only
    unfold interpMu interpEps schedF gaussKLWeightExact
    have h1 : 1 - (1 - gamma ^ t) = gamma ^ t := by ring
    rw [h1]
    have hden : 2 * (gamma ^ t * eps0) ^ 2 ≠ 0 := by
      have hp : 0 < gamma ^ t := Real.rpow_pos_of_pos hg0 t
      positivity
    field_simp [hden]
  · intro gamma t eps0 hg0
    unfold gaussKLWeightExact
    have hsq : (gamma ^ t) ^ 2 = gamma ^ (2 * t) := by
      rw [← Real.rpow_natCast (gamma ^ t) 2, ← Real.rpow_mul (le_of_lt hg0)]
      congr 1; ring
    have heq : (gamma ^ t * eps0) ^ 2 = gamma ^ (2 * t) * eps0 ^ 2 := by
      rw [mul_pow, hsq]
    rw [heq]; ring
  · intro gamma t eps0 hg0 hg1 ht he0
    unfold gaussKLWeightExact
    have hlt1 : gamma ^ t < 1 := Real.rpow_lt_one (le_of_lt hg0) hg1 ht
    have hpos : 0 < gamma ^ t := Real.rpow_pos_of_pos hg0 t
    have hnum : 0 < (1 - gamma ^ t) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt1)
    positivity

/-! ### Suite 5: Three Verbatim Published Errata (`Eqs. 10, 9, 4` in `PMC13242795.xml`) -/

theorem solution_verbatim_errata_eq9_eq10_and_eq4 :
    -- Erratum 1 (`Eq. 10`): printed weight equals `gamma^t * exactWeight < exactWeight` (missing factor-of-2 exponent)
    (∀ gamma t eps0 : ℝ, 0 < gamma → gamma < 1 → 0 < t → 0 < eps0 →
      gaussKLWeightPrinted gamma t eps0 = gamma ^ t * gaussKLWeightExact gamma t eps0 ∧
      gaussKLWeightPrinted gamma t eps0 < gaussKLWeightExact gamma t eps0) ∧
    -- Concrete Table 3 witness (`gamma = 0.01, t = 1, eps0 = 1`): 100x underestimation (`9801/200` vs `9801/2`)
    (gaussKLWeightExact (1 / 100) 1 1 = 100 * gaussKLWeightPrinted (1 / 100) 1 1) ∧
    -- Erratum 2 (`Eq. 9`): terminal schedule defect `f(1) = 1 - gamma < 1` leaves residual noise `gamma * eps_0 > 0`
    (∀ gamma eps0 : ℝ, 0 < gamma → 0 < eps0 →
      schedF gamma 1 = 1 - gamma ∧ schedF gamma 1 ≠ 1 ∧
      interpEps (schedF gamma 1) eps0 = gamma * eps0 ∧ 0 < interpEps (schedF gamma 1) eps0) ∧
    -- Erratum 3 (`Eq. 4`): at `f = 1`, non-target atom classes hit zero concentration (`alpha_j = 0`)
    (∀ {K : ℕ} (onehot : Fin K → ℝ) (j : Fin K), onehot j = 0 →
      interpDir 1 onehot j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gamma t eps0 hg0 hg1 ht he0
    have hgt : 0 < gamma ^ t := Real.rpow_pos_of_pos hg0 t
    have hlt1 : gamma ^ t < 1 := Real.rpow_lt_one (le_of_lt hg0) hg1 ht
    have hexact_pos := solution_exact_gaussian_kl_derivation.2.2 gamma t eps0 hg0 hg1 ht he0
    have hrel : gaussKLWeightPrinted gamma t eps0 = gamma ^ t * gaussKLWeightExact gamma t eps0 := by
      unfold gaussKLWeightPrinted gaussKLWeightExact
      have hgt0 : gamma ^ t ≠ 0 := ne_of_gt hgt
      have he0' : eps0 ≠ 0 := ne_of_gt he0
      field_simp [hgt0, he0']
    exact ⟨hrel, by rw [hrel]; nlinarith⟩
  · unfold gaussKLWeightExact gaussKLWeightPrinted; norm_num
  · intro gamma eps0 hg0 he0
    unfold schedF interpEps
    rw [Real.rpow_one]
    refine ⟨rfl, by linarith, by ring, by nlinarith⟩
  · intro K onehot j hj
    unfold interpDir
    rw [hj]; ring

end

end BioProblems.MolPIFParameterInterpolationFlow
