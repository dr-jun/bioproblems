import BioProblems.Statements.DelayedPrionNeurodegenerationHopf

/-!
# Verified Proofs: Delayed Stochastic & Deterministic Prion-Like Neurodegeneration & Audits

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.DelayedPrionNeurodegenerationHopf` for Boregowda et al. (2026),
*Journal of Mathematical Biology* 92(5):75 (`PMC13106245`).
-/

namespace BioProblems.Proofs.DelayedPrionNeurodegenerationHopf

open BioProblems.Statements.DelayedPrionNeurodegenerationHopf

private lemma quadDisc_pos (η ζ : ℝ) (hη : 0 < η) (hζ1 : ζ < 1) :
    0 < quadDisc η ζ := by
  unfold quadDisc
  have h1 : 0 ≤ (1 + η * ζ) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * η * (1 - ζ) := by nlinarith
  linarith

private lemma uPlus_pos (η ζ : ℝ) (hη : 0 < η) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    0 < uPlus η ζ := by
  unfold uPlus quadDisc
  have h1 : 0 < 1 + η * ζ := by positivity
  have hlt : (1 + η * ζ) ^ 2 < (1 + η * ζ) ^ 2 + 4 * η * (1 - ζ) := by nlinarith
  have hsq : 1 + η * ζ < Real.sqrt ((1 + η * ζ) ^ 2 + 4 * η * (1 - ζ)) := by
    have hs := Real.sqrt_lt_sqrt (sq_nonneg (1 + η * ζ)) hlt
    rwa [Real.sqrt_sq (le_of_lt h1)] at hs
  exact div_pos (by linarith) (by positivity)

private lemma uMinus_neg (η ζ : ℝ) (hη : 0 < η) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    uMinus η ζ < 0 := by
  unfold uMinus
  have h1 : 0 < 1 + η * ζ := by positivity
  have hsq : 0 < Real.sqrt (quadDisc η ζ) := Real.sqrt_pos.mpr (quadDisc_pos η ζ hη hζ1)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private lemma uPlus_quad_eq (η ζ : ℝ) (hη : 0 < η) (hζ1 : ζ < 1) :
    (1 + η * uPlus η ζ) * (uPlus η ζ + ζ) = 1 := by
  have hdisc := quadDisc_pos η ζ hη hζ1
  have hsq : Real.sqrt (quadDisc η ζ) ^ 2 = quadDisc η ζ := Real.sq_sqrt (le_of_lt hdisc)
  have hηne : η ≠ 0 := ne_of_gt hη
  unfold uPlus
  have hcalc : (1 + η * ((-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) / (2 * η))) *
      ((-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) / (2 * η) + ζ) - 1 =
      (Real.sqrt (quadDisc η ζ) ^ 2 - quadDisc η ζ) / (4 * η) := by
    unfold quadDisc
    field_simp [hηne]
    ring
  rw [hsq, sub_self, zero_div] at hcalc
  linarith

private lemma vieta_identities (η ζ : ℝ) (hη : 0 < η) (hζ1 : ζ < 1) :
    uPlus η ζ + uMinus η ζ = -(1 + η * ζ) / η ∧
    uPlus η ζ * uMinus η ζ = (ζ - 1) / η ∧
    uPlus η ζ - uMinus η ζ = Real.sqrt (quadDisc η ζ) / η ∧
    (∀ U : ℝ, 1 - (1 + η * U) * (U + ζ) = -η * (U - uPlus η ζ) * (U - uMinus η ζ)) := by
  have hdisc := quadDisc_pos η ζ hη hζ1
  have hsq : Real.sqrt (quadDisc η ζ) ^ 2 = quadDisc η ζ := Real.sq_sqrt (le_of_lt hdisc)
  have hηne : η ≠ 0 := ne_of_gt hη
  have hsum : uPlus η ζ + uMinus η ζ = -(1 + η * ζ) / η := by
    unfold uPlus uMinus; field_simp [hηne]; ring
  have hprod : uPlus η ζ * uMinus η ζ = (ζ - 1) / η := by
    unfold uPlus uMinus
    have hnum : (-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) *
        (-(1 + η * ζ) - Real.sqrt (quadDisc η ζ)) = 4 * η * (ζ - 1) := by
      have h1 : (-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) *
          (-(1 + η * ζ) - Real.sqrt (quadDisc η ζ)) =
          (1 + η * ζ) ^ 2 - Real.sqrt (quadDisc η ζ) ^ 2 := by ring
      rw [h1, hsq]
      unfold quadDisc; ring
    calc
      (-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) / (2 * η) *
        ((-(1 + η * ζ) - Real.sqrt (quadDisc η ζ)) / (2 * η))
        = ((-(1 + η * ζ) + Real.sqrt (quadDisc η ζ)) *
            (-(1 + η * ζ) - Real.sqrt (quadDisc η ζ))) / (4 * η ^ 2) := by ring
      _ = (4 * η * (ζ - 1)) / (4 * η ^ 2) := by rw [hnum]
      _ = (ζ - 1) / η := by field_simp [hηne]
  have hdiff : uPlus η ζ - uMinus η ζ = Real.sqrt (quadDisc η ζ) / η := by
    unfold uPlus uMinus; field_simp [hηne]; ring
  refine ⟨hsum, hprod, hdiff, ?_⟩
  intro U
  have h1 : -η * (U - uPlus η ζ) * (U - uMinus η ζ) =
      -η * U ^ 2 + η * (uPlus η ζ + uMinus η ζ) * U - η * (uPlus η ζ * uMinus η ζ) := by ring
  rw [h1, hsum, hprod]
  field_simp [hηne]
  ring

/-- Proof of Target 1: QSS reduction, unique endemic equilibrium, Lyapunov positivity & Itô
drift upper bound, and Theorem 5 extinction/persistence threshold. -/
theorem solution_endemic_equilibrium_lyapunov_and_extinction_threshold :
    TargetEndemicEquilibriumLyapunovAndExtinctionThreshold := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A Yc γ α β Y hA hYc hγ hα hβ hY
    have hden1 : 1 + Y / Yc ≠ 0 := by positivity
    have hden2 : γ * Y + α ≠ 0 := by positivity
    have hA_ne : A ≠ 0 := ne_of_gt hA
    have hYc_ne : Yc ≠ 0 := ne_of_gt hYc
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    constructor
    · field_simp [hden1, hden2]
      ring
    · unfold prionDrift prionDelayDrift
      have hden3 : (1 + A / β / Yc * (Y / (A / β))) * (Y / (A / β) + α * β / (γ * A)) ≠ 0 := by
        positivity
      field_simp [hden1, hden2, hden3, hA_ne, hYc_ne, hγ_ne, hβ_ne]
  · intro η ζ hη hζ1 U hU
    unfold prionDrift prionDelayDrift
    have hηU : 0 < η * U := mul_pos hη hU
    have hden : 1 < (1 + η * U) * (U + ζ) := by nlinarith
    have hden_pos : 0 < (1 + η * U) * (U + ζ) := by linarith
    have hlt : U / ((1 + η * U) * (U + ζ)) < U := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  · intro η ζ hη hζ0 hζ1
    have huP := uPlus_pos η ζ hη hζ0 hζ1
    have huM := uMinus_neg η ζ hη hζ0 hζ1
    have hquad := uPlus_quad_eq η ζ hη hζ1
    have hfact := (vieta_identities η ζ hη hζ1).2.2.2
    have hdrift_eq : ∀ U : ℝ, 0 < U →
        prionDrift η ζ U =
          -η * U * (U - uPlus η ζ) * (U - uMinus η ζ) / ((1 + η * U) * (U + ζ)) := by
      intro U hU
      have hden : (1 + η * U) * (U + ζ) ≠ 0 := by positivity
      unfold prionDrift prionDelayDrift
      have h1 : U / ((1 + η * U) * (U + ζ)) - U =
          U * (1 - (1 + η * U) * (U + ζ)) / ((1 + η * U) * (U + ζ)) := by
        field_simp [hden]
      rw [h1, hfact U]
      ring
    refine ⟨huP, hquad, ?_, ?_, ?_⟩
    · intro U hU
      rw [hdrift_eq U hU]
      have hden : 0 < (1 + η * U) * (U + ζ) := by positivity
      have hUm : 0 < U - uMinus η ζ := by linarith
      constructor
      · intro hz
        have hnum : -η * U * (U - uPlus η ζ) * (U - uMinus η ζ) = 0 :=
          (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt hden)
        have hfac_ne : -η * U ≠ 0 := by nlinarith
        have h1 : (U - uPlus η ζ) * (U - uMinus η ζ) = 0 := by
          have : (-η * U) * ((U - uPlus η ζ) * (U - uMinus η ζ)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hfac_ne
        have h2 : U - uPlus η ζ = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hUm)
        linarith
      · intro heq; rw [heq]; simp
    · intro U hU hlt
      rw [hdrift_eq U hU]
      have hden : 0 < (1 + η * U) * (U + ζ) := by positivity
      have hUm : 0 < U - uMinus η ζ := by linarith
      have hnum : 0 < -η * U * (U - uPlus η ζ) * (U - uMinus η ζ) := by
        have h1 : 0 < η * U * (uPlus η ζ - U) := mul_pos (mul_pos hη hU) (by linarith)
        have h2 : 0 < η * U * (uPlus η ζ - U) * (U - uMinus η ζ) := mul_pos h1 hUm
        linarith
      exact div_pos hnum hden
    · intro U hgt
      have hU : 0 < U := lt_trans huP hgt
      rw [hdrift_eq U hU]
      have hden : 0 < (1 + η * U) * (U + ζ) := by positivity
      have hUm : 0 < U - uMinus η ζ := by linarith
      have hnum : -η * U * (U - uPlus η ζ) * (U - uMinus η ζ) < 0 := by
        have h1 : 0 < η * U * (U - uPlus η ζ) := mul_pos (mul_pos hη hU) (by linarith)
        have h2 : 0 < η * U * (U - uPlus η ζ) * (U - uMinus η ζ) := mul_pos h1 hUm
        linarith
      exact div_neg_of_neg_of_pos hnum hden
  · intro η ζ σ U hη hζ hU
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold lyapunovLog
      have h := Real.log_le_sub_one_of_pos hU
      linarith
    · unfold lyapunovLog
      constructor
      · intro hz
        by_contra hne
        have h := Real.log_lt_sub_one_of_pos hU hne
        linarith
      · intro h1; rw [h1]; simp
    · unfold prionDrift prionDelayDrift
      have hUne : U ≠ 0 := ne_of_gt hU
      have hden_pos : 0 < (1 + η * U) * (U + ζ) := by positivity
      have h1 : (1 - 1 / U) * (U / ((1 + η * U) * (U + ζ)) - U) =
          (U - 1) / ((1 + η * U) * (U + ζ)) - U + 1 := by
        field_simp [hUne, ne_of_gt hden_pos]
        ring
      rw [h1]
      have hηU : 0 < η * U := mul_pos hη hU
      have hfrac : (U - 1) / ((1 + η * U) * (U + ζ)) < 1 := by
        rw [div_lt_one hden_pos]
        nlinarith
      linarith
    · have hηU : 0 < η * U := mul_pos hη hU
      have hden_gt : ζ < (1 + η * U) * (U + ζ) := by nlinarith
      have hdiv : 1 / ((1 + η * U) * (U + ζ)) < 1 / ζ :=
        one_div_lt_one_div_of_lt hζ hden_gt
      linarith
  · intro ζ σ hζ
    have hden : 0 < 1 + σ ^ 2 / 2 := by positivity
    constructor
    · constructor
      · intro h
        have h1 : 1 / ζ < 1 + σ ^ 2 / 2 := by linarith
        have h2 := (div_lt_iff₀ hζ).mp h1
        exact (div_lt_iff₀ hden).mpr (by linarith)
      · intro h
        have h1 := (div_lt_iff₀ hden).mp h
        have h2 : 1 / ζ < 1 + σ ^ 2 / 2 := (div_lt_iff₀ hζ).mpr (by linarith)
        linarith
    · constructor
      · intro h
        have h1 : 1 + σ ^ 2 / 2 < 1 / ζ := by linarith
        have h2 := (lt_div_iff₀ hζ).mp h1
        exact (lt_div_iff₀ hden).mpr (by linarith)
      · intro h
        have h1 := (lt_div_iff₀ hden).mp h
        have h2 : 1 + σ ^ 2 / 2 < 1 / ζ := (lt_div_iff₀ hζ).mpr (by linarith)
        linarith

/-- Proof of Target 2: Exact `HasDerivAt` linearization `(B, C)`, Lemma 9 factorization and
threshold `ζ ≷ 1 / η`, and Theorem 10 Hopf critical delay `τ*`. -/
theorem solution_lemma9_and_theorem10_hopf_bifurcation :
    TargetLemma9AndTheorem10HopfBifurcation := by
  constructor
  · intro η ζ hη hζ0 hζ1
    set u := uPlus η ζ with hu_def
    have hu_pos : 0 < u := uPlus_pos η ζ hη hζ0 hζ1
    have hquad : (1 + η * u) * (u + ζ) = 1 := uPlus_quad_eq η ζ hη hζ1
    have h1ηu_pos : 0 < 1 + η * u := by positivity
    have huζ_pos : 0 < u + ζ := by positivity
    have h1ηu_ne : 1 + η * u ≠ 0 := ne_of_gt h1ηu_pos
    have huζ_ne : u + ζ ≠ 0 := ne_of_gt huζ_pos
    have hB_simp : coeffB η ζ = -(u * (1 + η * u)) := by
      unfold coeffB
      change ζ / ((1 + η * u) * (ζ + u) ^ 2) - 1 = -(u * (1 + η * u))
      have hζu_ne : ζ + u ≠ 0 := by linarith
      have hq' : (1 + η * u) * (ζ + u) = 1 := by linarith
      have h1 : ζ / ((1 + η * u) * (ζ + u) ^ 2) = ζ / (ζ + u) := by
        have : (1 + η * u) * (ζ + u) ^ 2 = ((1 + η * u) * (ζ + u)) * (ζ + u) := by ring
        rw [this, hq', one_mul]
      rw [h1]
      have h2 : ζ / (ζ + u) - 1 = -u / (ζ + u) := by
        field_simp [hζu_ne]; ring
      rw [h2]
      field_simp [hζu_ne]
      linarith
    have hC_simp : coeffC η ζ = -(η * u * (ζ + u)) := by
      unfold coeffC
      change -(u * η) / ((1 + η * u) ^ 2 * (u + ζ)) = -(η * u * (ζ + u))
      have h1 : (1 + η * u) ^ 2 * (u + ζ) = (1 + η * u) * ((1 + η * u) * (u + ζ)) := by ring
      rw [h1, hquad, mul_one]
      field_simp [h1ηu_ne]
      nlinarith
    have hB_neg : coeffB η ζ < 0 := by rw [hB_simp]; nlinarith
    have hC_neg : coeffC η ζ < 0 := by rw [hC_simp]; nlinarith
    have hC2_sub_B2 : (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 =
        u ^ 2 * (η * ζ - 1) * (η * (ζ + u) + (1 + η * u)) := by
      rw [hB_simp, hC_simp]; ring
    have hpos_fac : 0 < u ^ 2 * (η * (ζ + u) + (1 + η * u)) := by positivity
    refine ⟨?_, ?_, hB_simp, hB_neg, hC_simp, hC_neg, hC2_sub_B2, ?_, ?_⟩
    · -- HasDerivAt (fun x => prionDelayDrift η ζ x u) (coeffB η ζ) u
      unfold prionDelayDrift coeffB
      change HasDerivAt (fun x : ℝ => x / ((1 + η * u) * (x + ζ)) - x)
        (ζ / ((1 + η * u) * (ζ + u) ^ 2) - 1) u
      have hden : HasDerivAt (fun x : ℝ => (1 + η * u) * (x + ζ)) ((1 + η * u) * 1) u :=
        ((hasDerivAt_id u).add_const ζ).const_mul (1 + η * u)
      simp only [mul_one] at hden
      have hq := (hasDerivAt_id u).div hden (mul_ne_zero h1ηu_ne huζ_ne)
      have hsub := hq.sub (hasDerivAt_id u)
      have hζu_ne : ζ + u ≠ 0 := by linarith
      refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp)).congr_deriv ?_
      dsimp only [id]
      field_simp [h1ηu_ne, huζ_ne, hζu_ne]
      ring
    · -- HasDerivAt (fun y => prionDelayDrift η ζ u y) (coeffC η ζ) u
      unfold prionDelayDrift coeffC
      change HasDerivAt (fun y : ℝ => u / ((1 + η * y) * (u + ζ)) - u)
        (-(u * η) / ((1 + η * u) ^ 2 * (u + ζ))) u
      have hin : HasDerivAt (fun y : ℝ => (1 + η * y) * (u + ζ)) ((0 + η * 1) * (u + ζ)) u :=
        ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul η)).mul_const (u + ζ)
      simp only [zero_add, mul_one] at hin
      have hinv := (hin.inv (mul_ne_zero h1ηu_ne huζ_ne)).const_mul u
      have hsub := hinv.sub_const u
      refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp [div_eq_mul_inv])).congr_deriv ?_
      field_simp [h1ηu_ne, huζ_ne]
    · -- C^2 ≤ B^2 ↔ ζ ≤ 1 / η
      constructor
      · intro hle
        have hdiff : (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 ≤ 0 := by linarith
        rw [hC2_sub_B2] at hdiff
        have hηζ : η * ζ - 1 ≤ 0 := by nlinarith
        exact (le_div_iff₀ hη).mpr (by linarith)
      · intro hζle
        have hηζ : η * ζ - 1 ≤ 0 := by
          have := (le_div_iff₀ hη).mp hζle; linarith
        have hdiff : (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 ≤ 0 := by
          rw [hC2_sub_B2]; nlinarith
        linarith
    · -- B^2 < C^2 ↔ 1 / η < ζ
      constructor
      · intro hlt
        have hdiff : 0 < (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 := by linarith
        rw [hC2_sub_B2] at hdiff
        have hηζ : 0 < η * ζ - 1 := by nlinarith
        exact (div_lt_iff₀ hη).mpr (by linarith)
      · intro hζgt
        have hηζ : 0 < η * ζ - 1 := by
          have := (div_lt_iff₀ hη).mp hζgt; linarith
        have hdiff : 0 < (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 := by
          rw [hC2_sub_B2]; nlinarith
        linarith
  · -- Theorem 10: Hopf frequency ω and critical delay τ*
    intro η ζ hη hζgt hζ1
    have hζ0 : 0 < ζ := lt_trans (div_pos one_pos hη) hζgt
    have hpart1 := by
      -- Re-derive B < 0, C < 0, B^2 < C^2 cleanly
      set u := uPlus η ζ
      have hu_pos : 0 < u := uPlus_pos η ζ hη hζ0 hζ1
      have hquad : (1 + η * u) * (u + ζ) = 1 := uPlus_quad_eq η ζ hη hζ1
      have h1ηu_ne : 1 + η * u ≠ 0 := by positivity
      have hζu_ne : ζ + u ≠ 0 := by positivity
      have hB : coeffB η ζ = -(u * (1 + η * u)) := by
        unfold coeffB
        change ζ / ((1 + η * u) * (ζ + u) ^ 2) - 1 = -(u * (1 + η * u))
        have hq' : (1 + η * u) * (ζ + u) = 1 := by linarith
        have h1 : ζ / ((1 + η * u) * (ζ + u) ^ 2) = ζ / (ζ + u) := by
          have : (1 + η * u) * (ζ + u) ^ 2 = ((1 + η * u) * (ζ + u)) * (ζ + u) := by ring
          rw [this, hq', one_mul]
        rw [h1]
        have h2 : ζ / (ζ + u) - 1 = -u / (ζ + u) := by field_simp [hζu_ne]; ring
        rw [h2]; field_simp [hζu_ne]; linarith
      have hC : coeffC η ζ = -(η * u * (ζ + u)) := by
        unfold coeffC
        change -(u * η) / ((1 + η * u) ^ 2 * (u + ζ)) = -(η * u * (ζ + u))
        have h1 : (1 + η * u) ^ 2 * (u + ζ) = (1 + η * u) * ((1 + η * u) * (u + ζ)) := by ring
        rw [h1, hquad, mul_one]; field_simp [h1ηu_ne]; nlinarith
      have hBneg : coeffB η ζ < 0 := by rw [hB]; exact neg_lt_zero.mpr (by positivity)
      have hCneg : coeffC η ζ < 0 := by rw [hC]; exact neg_lt_zero.mpr (by positivity)
      have hηζ : 0 < η * ζ - 1 := by
        have := (div_lt_iff₀ hη).mp hζgt; linarith
      have hC2gt : (coeffB η ζ) ^ 2 < (coeffC η ζ) ^ 2 := by
        have hdiff : (coeffC η ζ) ^ 2 - (coeffB η ζ) ^ 2 =
            u ^ 2 * (η * ζ - 1) * (η * (ζ + u) + (1 + η * u)) := by rw [hB, hC]; ring
        have hpos : 0 < u ^ 2 * (η * (ζ + u) + (1 + η * u)) := by positivity
        nlinarith
      exact (⟨hBneg, hCneg, hC2gt⟩ : coeffB η ζ < 0 ∧ coeffC η ζ < 0 ∧ (coeffB η ζ) ^ 2 < (coeffC η ζ) ^ 2)
    rcases hpart1 with ⟨hBneg, hCneg, hC2gt⟩
    set B := coeffB η ζ
    set C := coeffC η ζ
    set ω := hopfOmega η ζ
    set τs := hopfTauStar η ζ
    have hC2_sub_B2 : 0 < C ^ 2 - B ^ 2 := by linarith
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hC2_sub_B2
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    have hC_ne : C ≠ 0 := ne_of_lt hCneg
    have hB_ne : B ≠ 0 := ne_of_lt hBneg
    have hratio_neg : -B / C < 0 := div_neg_of_pos_of_neg (by linarith) hCneg
    have hratio_gt_neg1 : -1 < -B / C := by
      have hC_lt_B : C < B := by nlinarith
      rw [lt_div_iff_of_neg hCneg]
      linarith
    have hωτ_eq : ω * τs = Real.arccos (-B / C) := by
      change ω * (Real.arccos (-B / C) / ω) = Real.arccos (-B / C)
      exact mul_div_cancel₀ _ hω_ne
    have hωτ_gt : Real.pi / 2 < ω * τs := by
      rw [hωτ_eq]
      have h := Real.arccos_lt_arccos (le_of_lt hratio_gt_neg1) hratio_neg
      simpa [Real.arccos_zero] using h
    have hωτ_lt : ω * τs < Real.pi := by
      rw [hωτ_eq]
      have h := Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ -1) hratio_gt_neg1 (by linarith)
      simpa [Real.arccos_neg_one] using h
    have hτ_pos : 0 < τs := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hprod : 0 < ω * τs := by linarith
      nlinarith
    have hcos_eq : Real.cos (ω * τs) = -B / C := by
      rw [hωτ_eq]
      exact Real.cos_arccos (le_of_lt hratio_gt_neg1) (by linarith)
    have hsin_eq : Real.sin (ω * τs) = ω / (-C) := by
      rw [hωτ_eq, Real.sin_arccos]
      have h1 : 1 - (-B / C) ^ 2 = (C ^ 2 - B ^ 2) / (-C) ^ 2 := by
        field_simp [hC_ne]
      rw [h1, Real.sqrt_div (le_of_lt hC2_sub_B2), Real.sqrt_sq (by linarith : 0 ≤ -C)]
      rfl
    have hEqB : B = -C * Real.cos (ω * τs) := by
      rw [hcos_eq]; field_simp [hC_ne]
    have hEqω : ω = -C * Real.sin (ω * τs) := by
      rw [hsin_eq]; field_simp [hC_ne]
    have hEqTan : Real.tan (ω * τs) = ω / B := by
      rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
      field_simp [hC_ne, hB_ne]
    exact ⟨hω_pos, hτ_pos, hωτ_gt, hωτ_lt, hEqB, hEqω, hEqTan⟩

/-- Proof of Target 3: Exact correction of Appendix D partial-fraction antiderivative,
proof of published `paperC1`/`paperC2` sign & factor errors, and symmetric connectome
graph-Laplacian conservation, dissipation, and Section 4.4 audit. -/
theorem solution_appendix_d_partial_fraction_correction_and_connectome_audit :
    TargetAppendixDPartialFractionCorrectionAndConnectomeAudit := by
  refine ⟨?_, ?_, ?_⟩
  · intro η ζ hη hζ0 hζ1
    have huP := uPlus_pos η ζ hη hζ0 hζ1
    have huM := uMinus_neg η ζ hη hζ0 hζ1
    have hquad := uPlus_quad_eq η ζ hη hζ1
    rcases vieta_identities η ζ hη hζ1 with ⟨hsum, hprod, hdiff_eq, hfact⟩
    have hηne : η ≠ 0 := ne_of_gt hη
    have h1ζ_pos : 0 < 1 - ζ := by linarith
    have h1ζ_ne : 1 - ζ ≠ 0 := ne_of_gt h1ζ_pos
    have huP_ne : uPlus η ζ ≠ 0 := ne_of_gt huP
    have huM_ne : uMinus η ζ ≠ 0 := ne_of_lt huM
    have hgap_pos : 0 < uPlus η ζ - uMinus η ζ := by linarith
    have hgap_ne : uPlus η ζ - uMinus η ζ ≠ 0 := ne_of_gt hgap_pos
    have hc1_pos : 0 < trueC1 ζ := div_pos hζ0 h1ζ_pos
    have hc2_neg : trueC2 η ζ < 0 := by
      unfold trueC2
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hc3_neg : trueC3 η ζ < 0 := by
      unfold trueC3
      have hden : η * uMinus η ζ * (uPlus η ζ - uMinus η ζ) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hη huM) hgap_pos
      exact div_neg_of_pos_of_neg one_pos hden
    have hζ1_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hζ1)
    have hc_sum : trueC1 ζ + trueC2 η ζ + trueC3 η ζ = -1 := by
      unfold trueC1 trueC2 trueC3
      have hcomb : -1 / (η * uPlus η ζ * (uPlus η ζ - uMinus η ζ)) +
          1 / (η * uMinus η ζ * (uPlus η ζ - uMinus η ζ)) =
          1 / (η * (uPlus η ζ * uMinus η ζ)) := by
        field_simp [hηne, huP_ne, huM_ne, hgap_ne]
        ring
      rw [add_assoc, hcomb, hprod]
      have hηprod : η * ((ζ - 1) / η) = ζ - 1 := mul_div_cancel₀ _ hηne
      rw [hηprod]
      field_simp [h1ζ_ne, hζ1_ne]
      ring
    have hpc1 : paperC1 η ζ = -(η * trueC1 ζ) := by
      unfold paperC1 trueC1
      rw [hprod]
      field_simp [hηne, h1ζ_ne, hζ1_ne]
      ring
    have hpc2 : paperC2 η ζ = -(η * trueC2 η ζ) := by
      unfold paperC2 trueC2
      rw [hquad]
      field_simp [hηne, huP_ne, hgap_ne]
    refine ⟨huM, hc1_pos, hc2_neg, hc3_neg, hc_sum, hpc1, by rw [hpc1]; nlinarith,
      hpc2, by rw [hpc2]; nlinarith, ?_⟩
    intro U hU hUneP
    have hUne : U ≠ 0 := ne_of_gt hU
    have hsubP_ne : U - uPlus η ζ ≠ 0 := sub_ne_zero.mpr hUneP
    have hsubM_pos : 0 < U - uMinus η ζ := by linarith
    have hsubM_ne : U - uMinus η ζ ≠ 0 := ne_of_gt hsubM_pos
    unfold exactImplicitF
    have hd1 : HasDerivAt (fun x : ℝ => trueC1 ζ * Real.log x) (trueC1 ζ * U⁻¹) U := by
      exact (Real.hasDerivAt_log hUne).const_mul (trueC1 ζ)
    have hd2 : HasDerivAt (fun x : ℝ => trueC2 η ζ * Real.log |x - uPlus η ζ|)
        (trueC2 η ζ * (U - uPlus η ζ)⁻¹) U := by
      have hin : HasDerivAt (fun x : ℝ => x - uPlus η ζ) 1 U := by
        simpa using (hasDerivAt_id U).sub_const (uPlus η ζ)
      have hlog : HasDerivAt (fun x : ℝ => Real.log (x - uPlus η ζ)) ((U - uPlus η ζ)⁻¹) U := by
        have hc := (Real.hasDerivAt_log hsubP_ne).comp U hin
        exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
          (by ring)
      have hlogabs : HasDerivAt (fun x : ℝ => Real.log |x - uPlus η ζ|) ((U - uPlus η ζ)⁻¹) U :=
        hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => Real.log_abs (x - uPlus η ζ))
      exact hlogabs.const_mul (trueC2 η ζ)
    have hd3 : HasDerivAt (fun x : ℝ => trueC3 η ζ * Real.log (x - uMinus η ζ))
        (trueC3 η ζ * (U - uMinus η ζ)⁻¹) U := by
      have hin : HasDerivAt (fun x : ℝ => x - uMinus η ζ) 1 U := by
        simpa using (hasDerivAt_id U).sub_const (uMinus η ζ)
      have hlog := (Real.hasDerivAt_log hsubM_ne).comp U hin
      simpa using hlog.const_mul (trueC3 η ζ)
    have htot := (hd1.add hd2).add hd3
    -- Algebraic partial-fraction identity: C1/U + C2/(U-U+) + C3/(U-U-) = 1 / prionDrift η ζ U
    have hpf : trueC1 ζ * U⁻¹ + trueC2 η ζ * (U - uPlus η ζ)⁻¹ +
        trueC3 η ζ * (U - uMinus η ζ)⁻¹ = 1 / prionDrift η ζ U := by
      unfold prionDrift prionDelayDrift
      have hden_pos : 0 < (1 + η * U) * (U + ζ) := by positivity
      have hden_ne : (1 + η * U) * (U + ζ) ≠ 0 := ne_of_gt hden_pos
      have hdrift_f : U / ((1 + η * U) * (U + ζ)) - U =
          -η * U * (U - uPlus η ζ) * (U - uMinus η ζ) / ((1 + η * U) * (U + ζ)) := by
        have h1 : U / ((1 + η * U) * (U + ζ)) - U =
            U * (1 - (1 + η * U) * (U + ζ)) / ((1 + η * U) * (U + ζ)) := by
          field_simp [hden_ne]
        rw [h1, hfact U]; ring
      rw [hdrift_f, one_div_div]
      unfold trueC1 trueC2 trueC3
      have hLHS_num :
          ζ / (1 - ζ) * U⁻¹ + (-1) / (η * uPlus η ζ * (uPlus η ζ - uMinus η ζ)) * (U - uPlus η ζ)⁻¹ +
          1 / (η * uMinus η ζ * (uPlus η ζ - uMinus η ζ)) * (U - uMinus η ζ)⁻¹ =
          ((1 + η * U) * (U + ζ)) / (-η * U * (U - uPlus η ζ) * (U - uMinus η ζ)) := by
        have hprod_eq : η * uPlus η ζ * uMinus η ζ = ζ - 1 := by
          rw [mul_assoc, hprod]; exact mul_div_cancel₀ _ hηne
        have hsum_eq : η * (uPlus η ζ + uMinus η ζ) = -(1 + η * ζ) := by
          rw [hsum]; exact mul_div_cancel₀ _ hηne
        -- Clear all denominators and verify polynomial identity using Vieta relations
        field_simp [h1ζ_ne, hUne, hηne, huP_ne, huM_ne, hgap_ne, hsubP_ne, hsubM_ne]
        -- Goal is a polynomial identity in η, ζ, U, uPlus, uMinus
        have hP1 : ζ - 1 = η * uPlus η ζ * uMinus η ζ := hprod_eq.symm
        have hS1 : -(1 + η * ζ) = η * (uPlus η ζ + uMinus η ζ) := hsum_eq.symm
        have hPoly : (1 + U * η) * (U + ζ) =
            η * U ^ 2 - η * (uPlus η ζ + uMinus η ζ) * U + ζ := by
          linear_combination -U * hS1
        rw [mul_assoc _ (1 + U * η) (U + ζ), hPoly]
        generalize uPlus η ζ = a at hprod_eq ⊢
        generalize uMinus η ζ = b at hprod_eq ⊢
        have hζ_vieta : ζ = 1 + η * a * b := by linarith
        rw [hζ_vieta]
        ring
      exact hLHS_num
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv hpf
  · -- Symmetric graph-Laplacian conservation & Dirichlet dissipation
    intro N w U hw_nn hw_sym
    constructor
    · have hswap : (∑ i : Fin N, ∑ j : Fin N, w i j * U j) =
          ∑ i : Fin N, ∑ j : Fin N, w i j * U i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hw_sym j i]
      have hsplit : (∑ i : Fin N, ∑ j : Fin N, w i j * (U j - U i)) =
          (∑ i : Fin N, ∑ j : Fin N, w i j * U j) -
          (∑ i : Fin N, ∑ j : Fin N, w i j * U i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    · have hswap : (∑ i : Fin N, ∑ j : Fin N, w i j * U i * (U j - U i)) =
          ∑ i : Fin N, ∑ j : Fin N, w i j * U j * (U i - U j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hw_sym j i]
      have hsq_sum : (∑ i : Fin N, ∑ j : Fin N, w i j * U i * (U j - U i)) +
          (∑ i : Fin N, ∑ j : Fin N, w i j * U j * (U i - U j)) =
          -(∑ i : Fin N, ∑ j : Fin N, w i j * (U i - U j) ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, w i j * (U i - U j) ^ 2 := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        exact mul_nonneg (hw_nn i j) (sq_nonneg _)
      have hrew : (∑ i : Fin N, U i * ∑ j : Fin N, w i j * (U j - U i)) =
          ∑ i : Fin N, ∑ j : Fin N, w i j * U i * (U j - U i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
  · norm_num

end BioProblems.Proofs.DelayedPrionNeurodegenerationHopf
