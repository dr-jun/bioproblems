import BioProblems.Statements.TESElectricFieldBiophysics

/-!
# Verified Proofs for Transcranial Electrical Stimulation (TES) Electric Field Biophysics

Machine-checked Lean 4 proofs for Liu, Vöröslakos, Kronberg, Henin, Krause,
Huang, Opitz, Mehta, Pack, Krekelberg, Berényi, Parra, Melloni, Devinsky &
Buzsáki (2018), *Nature Communications* 9:5092 (`PMC6269428`):
1. Quasistatic ohmic volume conduction, Joule power density, and scalp–skull
   shunting (`solution_ohmic_volume_conduction`).
2. Directional passive-cable transmembrane polarization in angular and 3D
   Hilbert-space form (`solution_directional_polarization`).
3. Passive RC neuronal membrane low-pass AC frequency attenuation
   (`solution_rc_membrane_low_pass`).
-/

namespace BioProblems.Proofs.TESElectricFieldBiophysics

open BioProblems.Statements.TESElectricFieldBiophysics

theorem solution_ohmic_volume_conduction : TargetOhmicVolumeConduction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ c E1 E2
    unfold ohmicCurrentDensity
    exact ⟨smul_add σ E1 E2, smul_comm σ c E1⟩
  · intro σ E
    unfold joulePowerDensity ohmicCurrentDensity
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  · intro σ E hσ
    unfold joulePowerDensity ohmicCurrentDensity
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg hσ (sq_nonneg ‖E‖)
  · intro σ E hσ
    unfold joulePowerDensity ohmicCurrentDensity
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    constructor
    · intro h0
      have hsq : ‖E‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hσ)
      have hnorm : ‖E‖ = 0 := sq_eq_zero_iff.mp hsq
      exact norm_eq_zero.mp hnorm
    · intro hE
      rw [hE, norm_zero]
      ring
  · intro σ c E
    unfold joulePowerDensity ohmicCurrentDensity
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    ring
  · intro σ E hσ
    unfold joulePowerDensity ohmicCurrentDensity
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos hσ, mul_pow]
    have hσne : σ ≠ 0 := ne_of_gt hσ
    field_simp [hσne]
  · intro ρScalp ρSkull hSc hSk
    unfold shuntFraction
    have hsum : 0 < ρScalp + ρSkull := by linarith
    have hScNe : ρScalp ≠ 0 := ne_of_gt hSc
    have hSkNe : ρSkull ≠ 0 := ne_of_gt hSk
    have hsumNe : ρScalp + ρSkull ≠ 0 := ne_of_gt hsum
    refine ⟨?_, div_pos hSk hsum, (div_lt_one hsum).mpr (by linarith), ?_⟩
    · field_simp [hScNe, hSkNe, hsumNe]
      ring
    · intro hratio
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hsum]
      linarith

theorem solution_directional_polarization : TargetDirectionalPolarization := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam E θ hlam
    unfold directionalPolarization
    rw [abs_mul, abs_mul, abs_of_nonneg hlam]
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hnonneg : 0 ≤ lam * |E| := mul_nonneg hlam (abs_nonneg E)
    calc lam * |E| * |Real.cos θ|
        ≤ lam * |E| * 1 := mul_le_mul_of_nonneg_left hcos hnonneg
      _ = lam * |E| := mul_one _
  · intro lam E
    unfold directionalPolarization
    refine ⟨by simp, by simp, by simp⟩
  · intro lam E θ
    unfold directionalPolarization
    rw [Real.cos_add_pi]
    ring
  · intro lam E θ
    unfold directionalPolarization
    have h := (Real.hasDerivAt_cos θ).const_mul (lam * E)
    simpa [mul_neg, neg_mul] using h
  · intro lam E u hlam hu
    unfold vectorPolarization
    rw [abs_mul, abs_of_nonneg hlam]
    have hcs : |inner ℝ E u| ≤ ‖E‖ * ‖u‖ := abs_real_inner_le_norm E u
    rw [hu, mul_one] at hcs
    exact mul_le_mul_of_nonneg_left hcs hlam
  · intro lam E _ hE
    have hnormPos : 0 < ‖E‖ := norm_pos_iff.mpr hE
    have hnormNe : ‖E‖ ≠ 0 := ne_of_gt hnormPos
    refine ⟨(‖E‖⁻¹) • E, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormPos),
          inv_mul_cancel₀ hnormNe]
    · unfold vectorPolarization
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnormNe]
  · intro lam E u
    unfold vectorPolarization
    rw [inner_neg_left]
    ring

theorem solution_rc_membrane_low_pass : TargetRCMembraneLowPass := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ΔV0 τ
    unfold acPolarizationAmp
    norm_num
  · intro ΔV0 ω τ
    unfold acPolarizationAmp
    have hsq : ((-ω) * τ) ^ 2 = (ω * τ) ^ 2 := by ring
    rw [hsq]
  · intro ΔV0 ω τ hV
    unfold acPolarizationAmp
    have hge1 : (1 : ℝ) ≤ 1 + (ω * τ) ^ 2 := by nlinarith [sq_nonneg (ω * τ)]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + (ω * τ) ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (ω * τ) ^ 2) := Real.sqrt_le_sqrt hge1
    have hsqrt_pos : 0 < Real.sqrt (1 + (ω * τ) ^ 2) := by linarith
    refine ⟨div_pos hV hsqrt_pos, ?_⟩
    exact div_le_self (le_of_lt hV) hsqrt_ge1
  · intro ΔV0 τ hτ
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hpiNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h1 : (1 : ℝ) + ((1 / τ) * τ) ^ 2 = 2 := by
      field_simp [hτne]
      norm_num
    have h2 : 2 * Real.pi * (1 / (2 * Real.pi * τ)) = 1 / τ := by
      field_simp [hτne, hpiNe]
    refine ⟨?_, ?_, ?_⟩
    · unfold acPolarizationAmp
      rw [h1]
    · unfold acPolarizationAmp
      rw [h1, div_pow, Real.sq_sqrt (by norm_num)]
    · rw [h2]
      unfold acPolarizationAmp
      rw [h1]
  · intro ΔV0 ω1 ω2 τ hV hτ hω1 hlt
    unfold acPolarizationAmp
    have hprod1 : 0 ≤ ω1 * τ := mul_nonneg hω1 (le_of_lt hτ)
    have hprod_lt : ω1 * τ < ω2 * τ := mul_lt_mul_of_pos_right hlt hτ
    have hsq_lt : (ω1 * τ) ^ 2 < (ω2 * τ) ^ 2 := by nlinarith
    have hrad1_pos : 0 < 1 + (ω1 * τ) ^ 2 := by nlinarith [sq_nonneg (ω1 * τ)]
    have hrad_lt : 1 + (ω1 * τ) ^ 2 < 1 + (ω2 * τ) ^ 2 := by linarith
    have hsqrt1_pos : 0 < Real.sqrt (1 + (ω1 * τ) ^ 2) := Real.sqrt_pos.mpr hrad1_pos
    have hsqrt_lt : Real.sqrt (1 + (ω1 * τ) ^ 2) < Real.sqrt (1 + (ω2 * τ) ^ 2) :=
      Real.sqrt_lt_sqrt (le_of_lt hrad1_pos) hrad_lt
    exact div_lt_div_of_pos_left hV hsqrt1_pos hsqrt_lt
  · intro ΔV0 ω τ
    unfold acPolarizationAmp
    have hrad_pos : 0 < 1 + (ω * τ) ^ 2 := by nlinarith [sq_nonneg (ω * τ)]
    have hrad_ne : 1 + (ω * τ) ^ 2 ≠ 0 := ne_of_gt hrad_pos
    have hsqrt_pos : 0 < Real.sqrt (1 + (ω * τ) ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt_ne : Real.sqrt (1 + (ω * τ) ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hmul : HasDerivAt (fun w : ℝ => w * τ) (1 * τ) ω :=
      (hasDerivAt_id ω).mul_const τ
    have hsq : HasDerivAt (fun w : ℝ => (w * τ) ^ 2) (2 * (ω * τ) ^ 1 * (1 * τ)) ω :=
      hmul.pow 2
    have hrad : HasDerivAt (fun w : ℝ => 1 + (w * τ) ^ 2) (2 * (ω * τ) ^ 1 * (1 * τ)) ω :=
      hsq.const_add 1
    have hsqrt : HasDerivAt (fun w : ℝ => Real.sqrt (1 + (w * τ) ^ 2))
        ((2 * (ω * τ) ^ 1 * (1 * τ)) / (2 * Real.sqrt (1 + (ω * τ) ^ 2))) ω :=
      hrad.sqrt hrad_ne
    have hdiv := (hasDerivAt_const ω ΔV0).div hsqrt hsqrt_ne
    have hderiv_eq :
        (0 * Real.sqrt (1 + (ω * τ) ^ 2) -
          ΔV0 * (2 * (ω * τ) ^ 1 * (1 * τ) / (2 * Real.sqrt (1 + (ω * τ) ^ 2)))) /
          Real.sqrt (1 + (ω * τ) ^ 2) ^ 2 =
        -(ΔV0 * τ ^ 2 * ω) / Real.sqrt (1 + (ω * τ) ^ 2) ^ 3 := by
      field_simp [hsqrt_ne]
      ring
    rwa [hderiv_eq] at hdiv
  · intro ΔV0 ω τ hV hω hτ
    unfold acPolarizationAmp
    have hprod_pos : 0 < ω * τ := mul_pos hω hτ
    have hsq_lt : (ω * τ) ^ 2 < 1 + (ω * τ) ^ 2 := by linarith
    have hlt_sqrt : ω * τ < Real.sqrt (1 + (ω * τ) ^ 2) := by
      calc ω * τ = Real.sqrt ((ω * τ) ^ 2) := (Real.sqrt_sq (le_of_lt hprod_pos)).symm
        _ < Real.sqrt (1 + (ω * τ) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    exact div_lt_div_of_pos_left hV hprod_pos hlt_sqrt
  · intro ΔV0 ω τ
    unfold acPolarizationAmp
    have hrad_pos : 0 < 1 + (ω * τ) ^ 2 := by nlinarith [sq_nonneg (ω * τ)]
    have hrad_ne : 1 + (ω * τ) ^ 2 ≠ 0 := ne_of_gt hrad_pos
    rw [div_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
    field_simp [hrad_ne]

end BioProblems.Proofs.TESElectricFieldBiophysics
