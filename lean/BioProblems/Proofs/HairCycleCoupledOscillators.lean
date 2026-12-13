import BioProblems.Statements.HairCycleCoupledOscillators

/-!
# Verified Proofs for Mouse Hair Cycle Coupled Mesenchymal–Epithelial Phase Oscillators

Machine-checked Lean 4 proofs for Tasseff R et al. (2014), *PLoS Computational Biology*
10(11):e1003914 (`PMC4222602`):
1. `solution_out_of_phase_inverse_and_realizability`
2. `solution_incoherent_stability_and_critical_threshold`
3. `solution_routh_hurwitz_sync_stability_and_coupling_audit`
-/

namespace BioProblems.Proofs.HairCycleCoupledOscillators

open BioProblems.Statements.HairCycleCoupledOscillators

theorem solution_out_of_phase_inverse_and_realizability :
    TargetOutOfPhaseInverseAndRealizability := by
  refine ⟨?_, ?_⟩
  · intro p γ Q rp rm _hp _hp1 hrp hrp1 hrm hrm1 hRne
    have hrp_ne : rp ≠ 0 := ne_of_gt hrp
    have hrm_ne : rm ≠ 0 := ne_of_gt hrm
    have h1rp_pos : 0 < 1 - rp ^ 2 := by nlinarith
    have h1rm_pos : 0 < 1 - rm ^ 2 := by nlinarith
    have h1rm_ne : 1 - rm ^ 2 ≠ 0 := ne_of_gt h1rm_pos
    constructor
    · rintro ⟨h1, h2⟩
      unfold drPos at h1
      unfold drNeg at h2
      have hγ : γ = gammaInv p rp rm := by
        unfold gammaInv
        field_simp [hrp_ne]
        linarith
      have hQ : Q = qInv rp rm := by
        rw [hγ] at h2
        unfold gammaInv at h2
        unfold qInv
        have hfac : (p * rp - (1 - p) * rm) *
            (Q * (1 - rm ^ 2) - rm * (1 - rp ^ 2) / rp) = 0 := by
          field_simp [hrp_ne] at h2 ⊢
          linarith
        have hbr : Q * (1 - rm ^ 2) - rm * (1 - rp ^ 2) / rp = 0 :=
          (mul_eq_zero.mp hfac).resolve_left hRne
        field_simp [hrp_ne, h1rm_ne] at hbr ⊢
        linarith
      exact ⟨hγ, hQ⟩
    · rintro ⟨rfl, rfl⟩
      unfold drPos drNeg gammaInv qInv
      constructor
      · field_simp [hrp_ne]; ring
      · field_simp [hrp_ne, h1rm_ne]; ring
  · intro p rp rm _hp _hp1 hrp hrp1 hrm hrm1
    have h1rp_pos : 0 < 1 - rp ^ 2 := by nlinarith
    have h1rm_pos : 0 < 1 - rm ^ 2 := by nlinarith
    have hq_pos : 0 < qInv rp rm := by
      unfold qInv
      exact div_pos (mul_pos hrm h1rp_pos) (mul_pos hrp h1rm_pos)
    have hgam_iff1 : 0 < gammaInv p rp rm ↔ (1 - p) * rm < p * rp := by
      unfold gammaInv
      rw [div_pos_iff_of_pos_right (by linarith : 0 < 2 * rp)]
      constructor
      · intro h
        have hpos : 0 < p * rp - (1 - p) * rm := by nlinarith
        linarith
      · intro h
        exact mul_pos (by linarith) h1rp_pos
    have hgam_iff2 : 0 < gammaInv p rp rm ↔ rm / (rp + rm) < p := by
      rw [hgam_iff1, div_lt_iff₀ (by linarith : 0 < rp + rm)]
      constructor <;> intro h <;> linarith
    exact ⟨hq_pos, hgam_iff1, hgam_iff2⟩

theorem solution_incoherent_stability_and_critical_threshold :
    TargetIncoherentStabilityAndCriticalThreshold := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam p γ Q
    unfold incohJacobian
    rw [Matrix.det_fin_two]
    simp
    ring
  · intro p γ Q _hγ hQ
    unfold pCrit
    have h1Q : 0 < 1 + Q := by linarith
    rw [lt_div_iff₀ h1Q]
    constructor <;> intro h <;> linarith
  · intro p rp rm hrp hrp1 hrm hrm1
    unfold pCrit
    have hrp_ne : rp ≠ 0 := ne_of_gt hrp
    have h1rm_ne : 1 - rm ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    have hsum_ne : rp + rm ≠ 0 := ne_of_gt (by linarith)
    have hprod_pos : 0 < 1 - rp * rm := by nlinarith
    have hprod_ne : 1 - rp * rm ≠ 0 := ne_of_gt hprod_pos
    have h1Q_eq : 1 + qInv rp rm = (rp + rm) * (1 - rp * rm) / (rp * (1 - rm ^ 2)) := by
      unfold qInv
      field_simp [hrp_ne, h1rm_ne]
      ring
    have hnum_eq : qInv rp rm + 2 * gammaInv p rp rm =
        (rm * (1 - rp ^ 2) + (p * rp - (1 - p) * rm) * (1 - rp ^ 2) * (1 - rm ^ 2)) /
          (rp * (1 - rm ^ 2)) := by
      unfold qInv gammaInv
      field_simp [hrp_ne, h1rm_ne]
    rw [hnum_eq, h1Q_eq]
    have hsub_ne : rp * (1 - rm ^ 2) ≠ 0 := mul_ne_zero hrp_ne h1rm_ne
    rw [div_div_div_cancel_right₀ hsub_ne]
    have hden_ne : (rp + rm) * (1 - rp * rm) ≠ 0 := mul_ne_zero hsum_ne hprod_ne
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_ne]
    ring

theorem solution_routh_hurwitz_sync_stability_and_coupling_audit :
    TargetRouthHurwitzSyncStabilityAndCouplingAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p γ Q rp rm
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- ∂(drPos)/∂rp
      have hfn : (fun x : ℝ => drPos p γ x rm) =
          fun x => -p * x ^ 3 + (1 - p) * rm * x ^ 2 + (p - 2 * γ) * x - (1 - p) * rm := by
        funext x; unfold drPos; ring
      rw [hfn]
      have hd3 : HasDerivAt (fun x : ℝ => -p * x ^ 3) (-p * (3 * rp ^ 2)) rp :=
        (hasDerivAt_pow 3 rp).const_mul (-p)
      have hd2 : HasDerivAt (fun x : ℝ => (1 - p) * rm * x ^ 2) ((1 - p) * rm * (2 * rp ^ 1)) rp :=
        (hasDerivAt_pow 2 rp).const_mul ((1 - p) * rm)
      have hd1 : HasDerivAt (fun x : ℝ => (p - 2 * γ) * x) (p - 2 * γ) rp := by
        simpa using (hasDerivAt_id' rp).const_mul (p - 2 * γ)
      have htot := ((hd3.add hd2).add hd1).sub_const ((1 - p) * rm)
      have hval : -p * (3 * rp ^ 2) + (1 - p) * rm * (2 * rp ^ 1) + (p - 2 * γ) = j11 p γ rp rm := by
        unfold j11; ring
      exact htot.congr_deriv hval
    · -- ∂(drPos)/∂rm
      have hfn : (fun y : ℝ => drPos p γ rp y) =
          fun y => (-(1 - p) * (1 - rp ^ 2)) * y + (-2 * γ * rp + p * rp * (1 - rp ^ 2)) := by
        funext y; unfold drPos; ring
      rw [hfn]
      have hd : HasDerivAt (fun y : ℝ => (-(1 - p) * (1 - rp ^ 2)) * y) (-(1 - p) * (1 - rp ^ 2)) rm := by
        simpa using (hasDerivAt_id' rm).const_mul (-(1 - p) * (1 - rp ^ 2))
      simpa [j12] using hd.add_const (-2 * γ * rp + p * rp * (1 - rp ^ 2))
    · -- ∂(drNeg)/∂rp
      have hfn : (fun x : ℝ => drNeg p γ Q x rm) =
          fun x => (Q * p * (1 - rm ^ 2)) * x + (-2 * γ * rm - Q * (1 - p) * rm * (1 - rm ^ 2)) := by
        funext x; unfold drNeg; ring
      rw [hfn]
      have hd : HasDerivAt (fun x : ℝ => (Q * p * (1 - rm ^ 2)) * x) (Q * p * (1 - rm ^ 2)) rp := by
        simpa using (hasDerivAt_id' rp).const_mul (Q * p * (1 - rm ^ 2))
      simpa [j21] using hd.add_const (-2 * γ * rm - Q * (1 - p) * rm * (1 - rm ^ 2))
    · -- ∂(drNeg)/∂rm
      have hfn : (fun y : ℝ => drNeg p γ Q rp y) =
          fun y => Q * (1 - p) * y ^ 3 - Q * p * rp * y ^ 2 +
            (-2 * γ - Q * (1 - p)) * y + Q * p * rp := by
        funext y; unfold drNeg; ring
      rw [hfn]
      have hd3 : HasDerivAt (fun y : ℝ => Q * (1 - p) * y ^ 3) (Q * (1 - p) * (3 * rm ^ 2)) rm :=
        (hasDerivAt_pow 3 rm).const_mul (Q * (1 - p))
      have hd2 : HasDerivAt (fun y : ℝ => Q * p * rp * y ^ 2) (Q * p * rp * (2 * rm ^ 1)) rm :=
        (hasDerivAt_pow 2 rm).const_mul (Q * p * rp)
      have hd1 : HasDerivAt (fun y : ℝ => (-2 * γ - Q * (1 - p)) * y) (-2 * γ - Q * (1 - p)) rm := by
        simpa using (hasDerivAt_id' rm).const_mul (-2 * γ - Q * (1 - p))
      have htot := ((hd3.sub hd2).add hd1).add_const (Q * p * rp)
      have hval : Q * (1 - p) * (3 * rm ^ 2) - Q * p * rp * (2 * rm ^ 1) +
          (-2 * γ - Q * (1 - p)) = j22 p γ Q rp rm := by
        unfold j22; ring
      exact htot.congr_deriv hval
  · intro p rp rm _hp _hp1 hrp hrp1 hrm hrm1
    dsimp only
    set R : ℝ := p * rp - (1 - p) * rm
    intro hR
    have hrp_ne : rp ≠ 0 := ne_of_gt hrp
    have h1rp_pos : 0 < 1 - rp ^ 2 := by nlinarith
    have h1rm_pos : 0 < 1 - rm ^ 2 := by nlinarith
    have h1rm_ne : 1 - rm ^ 2 ≠ 0 := ne_of_gt h1rm_pos
    have htr_eq :
        j11 p (gammaInv p rp rm) rp rm + j22 p (gammaInv p rp rm) (qInv rp rm) rp rm =
        -(R * ((1 - rp ^ 2 * rm ^ 2) + rp ^ 2 * (1 - rm ^ 2) + rm ^ 2 * (1 - rp ^ 2))) /
          (rp * (1 - rm ^ 2)) := by
      unfold j11 j22 gammaInv qInv
      dsimp only [R]
      field_simp [hrp_ne, h1rm_ne]
      ring
    have htr_neg :
        j11 p (gammaInv p rp rm) rp rm + j22 p (gammaInv p rp rm) (qInv rp rm) rp rm < 0 := by
      rw [htr_eq]
      have h1 : 0 < 1 - rp ^ 2 * rm ^ 2 := by
        have hsq1 : rp ^ 2 < 1 := by nlinarith
        have hsq2 : rm ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg rp, sq_nonneg rm]
      have h2 : 0 < rp ^ 2 * (1 - rm ^ 2) := mul_pos (sq_pos_of_pos hrp) h1rm_pos
      have h3 : 0 < rm ^ 2 * (1 - rp ^ 2) := mul_pos (sq_pos_of_pos hrm) h1rp_pos
      have hnum : 0 < R * ((1 - rp ^ 2 * rm ^ 2) + rp ^ 2 * (1 - rm ^ 2) + rm ^ 2 * (1 - rp ^ 2)) :=
        mul_pos hR (by linarith)
      have hden : 0 < rp * (1 - rm ^ 2) := mul_pos hrp h1rm_pos
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    have hdet_eq :
        j11 p (gammaInv p rp rm) rp rm * j22 p (gammaInv p rp rm) (qInv rp rm) rp rm -
          j12 p rp * j21 p (qInv rp rm) rm =
        2 * (1 - rp ^ 2) * R *
          (p * rp ^ 3 * (1 + rm ^ 2) - (1 - p) * rm ^ 3 * (1 + rp ^ 2)) /
          (rp ^ 2 * (1 - rm ^ 2)) := by
      unfold j11 j12 j21 j22 gammaInv qInv
      dsimp only [R]
      field_simp [hrp_ne, h1rm_ne]
      ring
    have hdet_iff :
        0 < j11 p (gammaInv p rp rm) rp rm * j22 p (gammaInv p rp rm) (qInv rp rm) rp rm -
          j12 p rp * j21 p (qInv rp rm) rm ↔
        (1 - p) * rm ^ 3 * (1 + rp ^ 2) < p * rp ^ 3 * (1 + rm ^ 2) := by
      rw [hdet_eq]
      have hden : 0 < rp ^ 2 * (1 - rm ^ 2) := mul_pos (sq_pos_of_pos hrp) h1rm_pos
      have hpref : 0 < 2 * (1 - rp ^ 2) * R := by nlinarith
      rw [div_pos_iff_of_pos_right hden]
      constructor
      · intro h
        have hpos : 0 < p * rp ^ 3 * (1 + rm ^ 2) - (1 - p) * rm ^ 3 * (1 + rp ^ 2) := by nlinarith
        linarith
      · intro h
        exact mul_pos hpref (by linarith)
    have hdet_suff : rm ≤ rp →
        0 < j11 p (gammaInv p rp rm) rp rm * j22 p (gammaInv p rp rm) (qInv rp rm) rp rm -
          j12 p rp * j21 p (qInv rp rm) rm := by
      intro hle
      rw [hdet_iff]
      have hsq_le : rm ^ 2 * (1 + rp ^ 2) ≤ rp ^ 2 * (1 + rm ^ 2) := by nlinarith
      have hprp_gt : (1 - p) * rm < p * rp := by
        dsimp only [R] at hR
        linarith
      have hfac_pos : 0 < rp ^ 2 * (1 + rm ^ 2) := mul_pos (sq_pos_of_pos hrp) (by positivity)
      have h1 : (1 - p) * rm * (rm ^ 2 * (1 + rp ^ 2)) ≤ (1 - p) * rm * (rp ^ 2 * (1 + rm ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq_le (by nlinarith)
      have h2 : (1 - p) * rm * (rp ^ 2 * (1 + rm ^ 2)) < p * rp * (rp ^ 2 * (1 + rm ^ 2)) :=
        mul_lt_mul_of_pos_right hprp_gt hfac_pos
      linarith
    exact ⟨htr_eq, htr_neg, hdet_eq, hdet_iff, hdet_suff⟩
  · intro Kpos Kneg Q hKp _hKn hQ ⟨h1, h2⟩
    have hsq : Kpos * (1 - Q ^ 2) = 0 := by
      have hsub : Kpos = Q ^ 2 * Kpos := by nlinarith
      linarith
    have hQsq : Q ^ 2 = 1 := by
      have h0 : 1 - Q ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hKp)
      linarith
    nlinarith
  · intro rp rm hrp hrp1 hrm hrm1
    unfold qInv
    have hden_pos : 0 < rp * (1 - rm ^ 2) := mul_pos hrp (by nlinarith)
    rw [div_eq_one_iff_eq (ne_of_gt hden_pos)]
    constructor
    · intro heq
      have hfac : (rm - rp) * (1 + rp * rm) = 0 := by linarith
      have hpos : 1 + rp * rm ≠ 0 := ne_of_gt (by nlinarith)
      have h0 : rm - rp = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
      linarith
    · intro h
      rw [h]

end BioProblems.Proofs.HairCycleCoupledOscillators
