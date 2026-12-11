import BioProblems.Statements.OrganoidMicrofluidicShear

/-!
# Verified Proofs for Vascularized Organoid-on-Chip Microfluidic Fluid Dynamics

Machine-checked Lean 4 proofs for Quintard et al. (2024),
*A microfluidic platform integrating functional vascularized organoids-on-chip*,
*Nature Communications* 15 (`PMC10873332`, DOI `10.1038/s41467-024-45710-4`):
1. Continuity equation `Q = A * vbar`, inverse-area scaling, area derivative, and exact
   cross-sectional Hagen-Poiseuille velocity-profile integration (`solution_continuity_inverse_area_scaling`).
2. Hagen-Poiseuille wall shear rate `gamma_dot_w = 4 * vbar / R = 4 * Q / (pi * R^3)`, quartic
   hydraulic resistance `R_hyd = 8 * mu * L / (pi * R^4)`, radial elasticities, and `25-2000 s^-1`
   physiological regime containment (`solution_hagen_poiseuille_shear_and_resistance`).
3. Parallel two-path hydrodynamic trap flow-splitting `Q_A / Q_B = R_B / R_A`, trapping criterion,
   occupancy-diversion sensitivity, Helmholtz-Thomson minimum viscous dissipation, and quartic
   capillary-to-arteriole flow partitioning (`solution_parallel_trap_flow_splitting`).
-/

namespace BioProblems.Proofs.OrganoidMicrofluidicShear

open BioProblems.Statements.OrganoidMicrofluidicShear

theorem solution_continuity_inverse_area_scaling : TargetContinuityInverseAreaScaling := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q A hA
    unfold meanVelocity
    field_simp [ne_of_gt hA]
  · intro Q A1 A2 hQ hA1 hA2
    refine ⟨?_, ?_⟩
    · unfold meanVelocity
      field_simp [ne_of_gt hQ, ne_of_gt hA1, ne_of_gt hA2]
    · unfold meanVelocity
      constructor
      · intro hlt
        exact div_lt_div_of_pos_left hQ hA1 hlt
      · intro hlt
        by_contra hle
        have hge : A2 ≤ A1 := le_of_not_gt hle
        have hdiv : Q / A1 ≤ Q / A2 := div_le_div_of_nonneg_left (le_of_lt hQ) hA2 hge
        linarith
  · intro Q A hQ hA
    refine ⟨?_, ?_, ?_⟩
    · unfold meanVelocity
      have hdiv : HasDerivAt (fun a : ℝ => Q / a) ((0 * A - Q * 1) / A ^ 2) A :=
        (hasDerivAt_const A Q).div (hasDerivAt_id A) (ne_of_gt hA)
      convert hdiv using 1
      ring
    · have hpos : 0 < Q / A ^ 2 := div_pos hQ (pow_pos hA 2)
      linarith
    · unfold meanVelocity
      field_simp [ne_of_gt hA]
  · intro Q R1 R2 hQ hR1 hR2
    unfold meanVelocity circleArea
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi, ne_of_gt hQ, ne_of_gt hR1, ne_of_gt hR2]
  · intro dP mu L R _hdP hmu hL hR
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hR0 : R ≠ 0 := ne_of_gt hR
    refine ⟨?_, ?_⟩
    · let F : ℝ → ℝ := fun r => (Real.pi * dP / (2 * mu * L)) * (R ^ 2 * r ^ 2 / 2 - r ^ 4 / 4)
      have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt F (2 * Real.pi * r * poiseuilleProfile dP mu L R r) r := by
        intro r _
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
        have h4 : HasDerivAt (fun x : ℝ => x ^ 4) ((4 : ℕ) * r ^ (4 - 1)) r := hasDerivAt_pow 4 r
        have hterm1 : HasDerivAt (fun x : ℝ => R ^ 2 * x ^ 2 / 2)
            (R ^ 2 * ((2 : ℕ) * r ^ (2 - 1)) / 2) r := (h2.const_mul (R ^ 2)).div_const 2
        have hterm2 : HasDerivAt (fun x : ℝ => x ^ 4 / 4)
            (((4 : ℕ) * r ^ (4 - 1)) / 4) r := h4.div_const 4
        have hsub : HasDerivAt (fun x : ℝ => R ^ 2 * x ^ 2 / 2 - x ^ 4 / 4)
            (R ^ 2 * ((2 : ℕ) * r ^ (2 - 1)) / 2 - ((4 : ℕ) * r ^ (4 - 1)) / 4) r :=
          hterm1.sub hterm2
        have hmul := hsub.const_mul (Real.pi * dP / (2 * mu * L))
        have hderiv :
            (Real.pi * dP / (2 * mu * L)) *
              (R ^ 2 * (((2 : ℕ) : ℝ) * r ^ (2 - 1)) / 2 - (((4 : ℕ) : ℝ) * r ^ (4 - 1)) / 4) =
              2 * Real.pi * r * poiseuilleProfile dP mu L R r := by
          unfold poiseuilleProfile
          norm_num
          field_simp [hmu0, hL0]
          ring
        rw [← hderiv]
        exact hmul
      have hint : IntervalIntegrable
          (fun r : ℝ => 2 * Real.pi * r * poiseuilleProfile dP mu L R r)
          MeasureTheory.volume 0 R := by
        apply Continuous.intervalIntegrable
        unfold poiseuilleProfile
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      dsimp only [F]
      unfold hydraulicResistance
      field_simp [hpi, hmu0, hL0, hR0]
      ring
    · unfold poiseuilleProfile meanVelocity hydraulicResistance circleArea
      field_simp [hpi, hmu0, hL0, hR0]
      ring

theorem solution_hagen_poiseuille_shear_and_resistance :
    TargetHagenPoiseuilleShearAndResistance := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dP mu L R _hdP hmu hL hR
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hR0 : R ≠ 0 := ne_of_gt hR
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold wallShearFromVelocity wallShearFromFlow meanVelocity circleArea hydraulicResistance
      field_simp [hpi, hmu0, hL0, hR0]
    · unfold poiseuilleProfile
      have h2 : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℕ) * R ^ (2 - 1)) R := hasDerivAt_pow 2 R
      have hsub : HasDerivAt (fun r : ℝ => R ^ 2 - r ^ 2) (0 - (2 : ℕ) * R ^ (2 - 1)) R :=
        (hasDerivAt_const R (R ^ 2)).sub h2
      have hprof := hsub.const_mul (dP / (4 * mu * L))
      have hderiv :
          dP / (4 * mu * L) * (0 - ((2 : ℕ) : ℝ) * R ^ (2 - 1)) =
            -wallShearFromFlow (dP / hydraulicResistance mu L R) R := by
        unfold wallShearFromFlow hydraulicResistance
        norm_num
        field_simp [hpi, hmu0, hL0, hR0]
        ring
      rw [← hderiv]
      exact hprof
    · unfold wallShearStress wallShearFromFlow hydraulicResistance
      field_simp [hpi, hmu0, hL0, hR0]
      ring
  · intro Q R R1 R2 hQ hR hR1 hR2
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have hQ0 : Q ≠ 0 := ne_of_gt hQ
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hR10 : R1 ≠ 0 := ne_of_gt hR1
    have hR20 : R2 ≠ 0 := ne_of_gt hR2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold wallShearFromFlow
      field_simp [hpi, hQ0, hR10, hR20]
    · unfold wallShearFromFlow
      have h3 : HasDerivAt (fun r : ℝ => r ^ 3) ((3 : ℕ) * R ^ (3 - 1)) R := hasDerivAt_pow 3 R
      have hden : HasDerivAt (fun r : ℝ => Real.pi * r ^ 3)
          (Real.pi * ((3 : ℕ) * R ^ (3 - 1))) R := h3.const_mul Real.pi
      have hne : Real.pi * R ^ 3 ≠ 0 := mul_ne_zero hpi (pow_ne_zero 3 hR0)
      have hdiv := (hasDerivAt_const R (4 * Q)).div hden hne
      have hderiv :
          (0 * (Real.pi * R ^ 3) - 4 * Q * (Real.pi * (((3 : ℕ) : ℝ) * R ^ (3 - 1)))) /
              (Real.pi * R ^ 3) ^ 2 =
            -(12 * Q / (Real.pi * R ^ 4)) := by
        norm_num
        field_simp [hpi, hR0]
        ring
      rw [← hderiv]
      exact hdiv
    · unfold wallShearFromFlow
      field_simp [hpi, hR0]
      ring
    · intro hlt
      unfold wallShearFromFlow
      have hnum : 0 < 4 * Q := by positivity
      have hden1 : 0 < Real.pi * R1 ^ 3 := mul_pos Real.pi_pos (pow_pos hR1 3)
      have hpow : R1 ^ 3 < R2 ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hR1) (by norm_num)
      have hden_lt : Real.pi * R1 ^ 3 < Real.pi * R2 ^ 3 :=
        mul_lt_mul_of_pos_left hpow Real.pi_pos
      exact div_lt_div_of_pos_left hnum hden1 hden_lt
  · intro mu L R R1 R2 hmu hL hR hR1 hR2
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hR10 : R1 ≠ 0 := ne_of_gt hR1
    have hR20 : R2 ≠ 0 := ne_of_gt hR2
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold hydraulicResistance
      field_simp [hpi, hmu0, hL0, hR10, hR20]
    · unfold hydraulicResistance
      have h4 : HasDerivAt (fun r : ℝ => r ^ 4) ((4 : ℕ) * R ^ (4 - 1)) R := hasDerivAt_pow 4 R
      have hden : HasDerivAt (fun r : ℝ => Real.pi * r ^ 4)
          (Real.pi * ((4 : ℕ) * R ^ (4 - 1))) R := h4.const_mul Real.pi
      have hne : Real.pi * R ^ 4 ≠ 0 := mul_ne_zero hpi (pow_ne_zero 4 hR0)
      have hdiv := (hasDerivAt_const R (8 * mu * L)).div hden hne
      have hderiv :
          (0 * (Real.pi * R ^ 4) - 8 * mu * L * (Real.pi * (((4 : ℕ) : ℝ) * R ^ (4 - 1)))) /
              (Real.pi * R ^ 4) ^ 2 =
            -(32 * mu * L / (Real.pi * R ^ 5)) := by
        norm_num
        field_simp [hpi, hR0]
        ring
      rw [← hderiv]
      exact hdiv
    · unfold hydraulicResistance
      field_simp [hpi, hR0]
      ring
    · intro hlt
      unfold hydraulicResistance
      have hnum : 0 < 8 * mu * L := by positivity
      have hden1 : 0 < Real.pi * R1 ^ 4 := mul_pos Real.pi_pos (pow_pos hR1 4)
      have hpow : R1 ^ 4 < R2 ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt hR1) (by norm_num)
      have hden_lt : Real.pi * R1 ^ 4 < Real.pi * R2 ^ 4 :=
        mul_lt_mul_of_pos_left hpow Real.pi_pos
      exact div_lt_div_of_pos_left hnum hden1 hden_lt
  · intro vbar hlo hhi
    unfold wallShearFromVelocity
    refine ⟨by linarith, by linarith, by linarith⟩

theorem solution_parallel_trap_flow_splitting : TargetParallelTrapFlowSplitting := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro RA RB Qtot QA QB hRA hRB hQtot hsum hdp
    have hsumR : 0 < RA + RB := add_pos hRA hRB
    have hsumR0 : RA + RB ≠ 0 := ne_of_gt hsumR
    have hRA0 : RA ≠ 0 := ne_of_gt hRA
    have hRB0 : RB ≠ 0 := ne_of_gt hRB
    have hQtot0 : Qtot ≠ 0 := ne_of_gt hQtot
    have hQA : QA = parallelFlowA RA RB Qtot := by
      unfold parallelFlowA
      have hmul : (RA + RB) * QA = RB * Qtot := by nlinarith
      field_simp [hsumR0]
      linarith
    have hQB : QB = parallelFlowB RA RB Qtot := by
      unfold parallelFlowB
      have hmul : (RA + RB) * QB = RA * Qtot := by nlinarith
      field_simp [hsumR0]
      linarith
    refine ⟨hQA, hQB, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hQA]
      unfold parallelFlowA
      positivity
    · rw [hQB]
      unfold parallelFlowB
      positivity
    · rw [hQA, hQB]
      unfold parallelFlowA parallelFlowB
      field_simp [hRA0, hRB0, hQtot0, hsumR0]
    · rw [hQA]
      unfold parallelFlowA parallelEqResistance
      field_simp [hsumR0]
    · unfold parallelEqResistance
      field_simp [hRA0, hRB0, hsumR0]
      ring
    · rw [lt_min_iff]
      unfold parallelEqResistance
      constructor
      · rw [div_lt_iff₀ hsumR]
        nlinarith
      · rw [div_lt_iff₀ hsumR]
        nlinarith
  · intro RA RB Qtot hRA hRB hQtot
    have hsumR : 0 < RA + RB := add_pos hRA hRB
    have hsumR0 : RA + RB ≠ 0 := ne_of_gt hsumR
    refine ⟨?_, ?_, ?_⟩
    · unfold parallelFlowA parallelFlowB
      constructor
      · intro hlt
        apply mul_lt_mul_of_pos_right _ hQtot
        exact div_lt_div_of_pos_right hlt hsumR
      · intro hlt
        have hdiv : RA / (RA + RB) < RB / (RA + RB) :=
          lt_of_mul_lt_mul_right hlt (le_of_lt hQtot)
        exact (div_lt_div_iff_of_pos_right hsumR).mp hdiv
    · unfold parallelFlowA
      have hadd : HasDerivAt (fun rA : ℝ => rA + RB) 1 RA := (hasDerivAt_id RA).add_const RB
      have hdiv := (hasDerivAt_const RA RB).div hadd hsumR0
      have hmul := hdiv.mul_const Qtot
      have hderiv :
          (0 * (RA + RB) - RB * 1) / (RA + RB) ^ 2 * Qtot =
            -(RB * Qtot / (RA + RB) ^ 2) := by
        ring
      rw [← hderiv]
      exact hmul
    · intro RA2 hlt
      unfold parallelFlowA
      apply mul_lt_mul_of_pos_right _ hQtot
      exact div_lt_div_of_pos_left hRB hsumR (by linarith)
  · intro RA RB Qtot qA qB hRA hRB _hQtot hsum
    have hsumR : 0 < RA + RB := add_pos hRA hRB
    have hsumR0 : RA + RB ≠ 0 := ne_of_gt hsumR
    have hqB : qB = Qtot - qA := by linarith
    have hid : viscousPower RA RB qA qB =
        parallelEqResistance RA RB * Qtot ^ 2 +
          (RA + RB) * (qA - parallelFlowA RA RB Qtot) ^ 2 := by
      rw [hqB]
      unfold viscousPower parallelEqResistance parallelFlowA
      field_simp [hsumR0]
      ring
    have hmin_val : viscousPower RA RB (parallelFlowA RA RB Qtot) (parallelFlowB RA RB Qtot) =
        parallelEqResistance RA RB * Qtot ^ 2 := by
      unfold viscousPower parallelFlowA parallelFlowB parallelEqResistance
      field_simp [hsumR0]
      ring
    refine ⟨hid, ?_, ?_⟩
    · rw [hid, hmin_val]
      have hsq : 0 ≤ (RA + RB) * (qA - parallelFlowA RA RB Qtot) ^ 2 := by positivity
      linarith
    · rw [hid, hmin_val]
      constructor
      · intro heq
        have hzero : (RA + RB) * (qA - parallelFlowA RA RB Qtot) ^ 2 = 0 := by linarith
        have hsq0 : (qA - parallelFlowA RA RB Qtot) ^ 2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hsumR0
        have hqA_eq : qA = parallelFlowA RA RB Qtot := by
          have := sq_eq_zero_iff.mp hsq0
          linarith
        refine ⟨hqA_eq, ?_⟩
        rw [hqB, hqA_eq]
        unfold parallelFlowA parallelFlowB
        field_simp [hsumR0]
        ring
      · rintro ⟨hqA_eq, _⟩
        rw [hqA_eq]
        ring
  · intro mu L RvA RvB Qtot hmu hL hRvA hRvB hQtot
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hRvA0 : RvA ≠ 0 := ne_of_gt hRvA
    have hRvB0 : RvB ≠ 0 := ne_of_gt hRvB
    have hQtot0 : Qtot ≠ 0 := ne_of_gt hQtot
    have hRApos : 0 < hydraulicResistance mu L RvA := by
      unfold hydraulicResistance
      exact div_pos (by positivity) (mul_pos Real.pi_pos (pow_pos hRvA 4))
    have hRBpos : 0 < hydraulicResistance mu L RvB := by
      unfold hydraulicResistance
      exact div_pos (by positivity) (mul_pos Real.pi_pos (pow_pos hRvB 4))
    have hsum_ne : hydraulicResistance mu L RvA + hydraulicResistance mu L RvB ≠ 0 :=
      ne_of_gt (add_pos hRApos hRBpos)
    unfold parallelFlowA parallelFlowB
    have hratio :
        (hydraulicResistance mu L RvB /
            (hydraulicResistance mu L RvA + hydraulicResistance mu L RvB) * Qtot) /
          (hydraulicResistance mu L RvA /
            (hydraulicResistance mu L RvA + hydraulicResistance mu L RvB) * Qtot) =
          hydraulicResistance mu L RvB / hydraulicResistance mu L RvA := by
      field_simp [ne_of_gt hRApos, ne_of_gt hRBpos, hQtot0, hsum_ne]
    rw [hratio]
    unfold hydraulicResistance
    field_simp [hpi, hmu0, hL0, hRvA0, hRvB0]

end BioProblems.Proofs.OrganoidMicrofluidicShear
