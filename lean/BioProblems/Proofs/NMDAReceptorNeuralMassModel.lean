import BioProblems.Statements.NMDAReceptorNeuralMassModel

/-!
# Verified Proofs: Next-Generation NMDA Neural Mass Model & Published-Equation Audits

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.NMDAReceptorNeuralMassModel` for Sheheitli & Jirsa (2024),
*Journal of Computational Neuroscience* 52(3), 207–222 (`PMC11327200`).
-/

namespace BioProblems.Proofs.NMDAReceptorNeuralMassModel

open BioProblems.Statements.NMDAReceptorNeuralMassModel

theorem solution_magnesium_block_and_nmda_current :
    TargetMagnesiumBlockAndNMDACurrent := by
  constructor
  · intro mg0 k0 v0 V hmg hk hv0
    have hc_pos : 0 < mg0 / k0 := div_pos hmg hk
    have hexp_pos : 0 < Real.exp (V / v0) := Real.exp_pos _
    have hterm_pos : 0 < (mg0 / k0) * Real.exp (V / v0) := mul_pos hc_pos hexp_pos
    have hden_gt1 : 1 < 1 + (mg0 / k0) * Real.exp (V / v0) := by linarith
    have hden_pos : 0 < 1 + (mg0 / k0) * Real.exp (V / v0) := by linarith
    have hden_ne : 1 + (mg0 / k0) * Real.exp (V / v0) ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold mgBlock
      exact inv_pos.mpr hden_pos
    · unfold mgBlock
      rw [inv_lt_one_iff₀]
      right
      exact hden_gt1
    · unfold mgBlock mgBlockDeriv
      have hlin : HasDerivAt (fun x : ℝ => x / v0) (1 / v0) V := by
        simpa using (hasDerivAt_id V).div_const v0
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (x / v0)) (Real.exp (V / v0) * (1 / v0)) V :=
        hlin.exp
      have hmul : HasDerivAt (fun x : ℝ => (mg0 / k0) * Real.exp (x / v0))
          ((mg0 / k0) * (Real.exp (V / v0) * (1 / v0))) V :=
        hexp.const_mul (mg0 / k0)
      have hadd : HasDerivAt (fun x : ℝ => 1 + (mg0 / k0) * Real.exp (x / v0))
          ((mg0 / k0) * (Real.exp (V / v0) * (1 / v0))) V :=
        hmul.const_add 1
      have hinv : HasDerivAt (fun x : ℝ => (1 + (mg0 / k0) * Real.exp (x / v0))⁻¹)
          (-((mg0 / k0) * (Real.exp (V / v0) * (1 / v0))) /
            (1 + (mg0 / k0) * Real.exp (V / v0)) ^ 2) V := hadd.inv hden_ne
      convert hinv using 1
      ring
    · unfold mgBlockDeriv
      have hinv_v0_neg : 1 / v0 < 0 := div_neg_of_pos_of_neg (by norm_num) hv0
      have hnum_pos : 0 < -((mg0 / k0) * (1 / v0) * Real.exp (V / v0)) := by
        have hneg : (mg0 / k0) * (1 / v0) * Real.exp (V / v0) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos hinv_v0_neg) hexp_pos
        linarith
      exact div_pos hnum_pos (sq_pos_of_pos hden_pos)
  · intro eN c gamma v hc hgamma
    have hexp_pos : 0 < Real.exp (-gamma * (v - 1)) := Real.exp_pos _
    have hden_pos : 0 < 1 + c * Real.exp (-gamma * (v - 1)) := by
      have : 0 < c * Real.exp (-gamma * (v - 1)) := mul_pos hc hexp_pos
      linarith
    have hden_ne : 1 + c * Real.exp (-gamma * (v - 1)) ≠ 0 := ne_of_gt hden_pos
    have hinv_pos : 0 < (1 + c * Real.exp (-gamma * (v - 1)))⁻¹ := inv_pos.mpr hden_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold fNMDA; simp
    · unfold fNMDA
      rw [mul_pos_iff_of_pos_right hinv_pos, sub_pos]
    · unfold fNMDA
      constructor
      · intro h
        have hsub : eN - v < 0 := by
          by_contra hge
          push Not at hge
          have : 0 ≤ (eN - v) * (1 + c * Real.exp (-gamma * (v - 1)))⁻¹ :=
            mul_nonneg hge (le_of_lt hinv_pos)
          linarith
        linarith
      · intro h
        exact mul_neg_of_neg_of_pos (by linarith) hinv_pos
    · unfold fNMDA fNMDADeriv
      have hlin1 : HasDerivAt (fun x : ℝ => eN - x) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub eN
      have hlin2 : HasDerivAt (fun x : ℝ => -gamma * (x - 1)) (-gamma * 1) v :=
        ((hasDerivAt_id v).sub_const 1).const_mul (-gamma)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-gamma * (x - 1)))
          (Real.exp (-gamma * (v - 1)) * (-gamma * 1)) v := hlin2.exp
      have hadd : HasDerivAt (fun x : ℝ => 1 + c * Real.exp (-gamma * (x - 1)))
          (c * (Real.exp (-gamma * (v - 1)) * (-gamma * 1))) v :=
        (hexp.const_mul c).const_add 1
      have hinv : HasDerivAt (fun x : ℝ => (1 + c * Real.exp (-gamma * (x - 1)))⁻¹)
          (-(c * (Real.exp (-gamma * (v - 1)) * (-gamma * 1))) /
            (1 + c * Real.exp (-gamma * (v - 1))) ^ 2) v := hadd.inv hden_ne
      have hprod : HasDerivAt
          (fun x : ℝ => (eN - x) * (1 + c * Real.exp (-gamma * (x - 1)))⁻¹)
          ((-1) * (1 + c * Real.exp (-gamma * (v - 1)))⁻¹ +
            (eN - v) * (-(c * (Real.exp (-gamma * (v - 1)) * (-gamma * 1))) /
              (1 + c * Real.exp (-gamma * (v - 1))) ^ 2)) v := hlin1.mul hinv
      convert hprod using 1
      ring
    · unfold fNMDADeriv
      have he_pos : 0 < 1 + c * Real.exp (-gamma * (eN - 1)) := by
        have : 0 < c * Real.exp (-gamma * (eN - 1)) := mul_pos hc (Real.exp_pos _)
        linarith
      have hzero : c * gamma * (eN - eN) * Real.exp (-gamma * (eN - 1)) /
          (1 + c * Real.exp (-gamma * (eN - 1))) ^ 2 = 0 := by simp
      rw [hzero, add_zero]
      exact neg_lt_zero.mpr (inv_pos.mpr he_pos)

theorem solution_lorentzian_continuity_audit :
    TargetLorentzianContinuityAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y v hx
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : 0 < (v - y) ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (v - y)]
    constructor
    · unfold lorentzTrue
      exact div_pos hx (mul_pos hpi hden)
    · unfold lorentzTrue
      have hxne : x ≠ 0 := ne_of_gt hx
      have hpine : Real.pi ≠ 0 := ne_of_gt hpi
      field_simp [hxne, hpine]
      ring
  · intro x y v hx habs
    unfold lorentzPrinted
    have hsq : (v - y) ^ 2 < x ^ 2 := by
      have h1 : -(x) < v - y ∧ v - y < x := abs_lt.mp habs
      nlinarith
    have hden_neg : Real.pi * ((v - y) ^ 2 - x ^ 2) < 0 :=
      mul_neg_of_pos_of_neg Real.pi_pos (by linarith)
    exact div_neg_of_pos_of_neg hx hden_neg
  · intro x y hx
    unfold lorentzPrinted
    have hxne : x ≠ 0 := ne_of_gt hx
    have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsub : (y - y) ^ 2 - x ^ 2 = -(x ^ 2) := by ring
    rw [hsub]
    field_simp [hxne, hpine]
  · intro c2 c1 c0 x y v
    dsimp only
    unfold contResidualTrueNum contResidualPrintedNum
    constructor <;> ring
  · intro c2 c1 c0 x y v hx hvy hc2
    dsimp only
    unfold contResidualPrintedNum
    have hid :
        let D := (v - y) ^ 2 - x ^ 2
        let vdot := c2 * v ^ 2 + c1 * v + c0
        let dvdot := 2 * c2 * v + c1
        ((c1 * x + 2 * c2 * x * y) * D +
          x * (2 * (v - y) * (c1 * y + c2 * (y ^ 2 - x ^ 2) + c0) + 2 * x * (c1 * x + 2 * c2 * x * y))) +
          (x * dvdot * D - 2 * x * (v - y) * vdot) = 4 * x ^ 3 * (y - v) * c2 := by
      ring
    rw [hid]
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hx)
    have hyv : y - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvy)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx3) hyv) hc2

theorem solution_kuramoto_conformal_bijection :
    TargetKuramotoConformalBijection := by
  intro r v hr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < (1 + Real.pi * r) ^ 2 + v ^ 2 := by
    have h1 : 1 ≤ 1 + Real.pi * r := by nlinarith
    nlinarith [sq_nonneg v]
  have hden_ne : (1 + Real.pi * r) ^ 2 + v ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hid : 1 - kuramotoNormSq r v = (4 * Real.pi * r) / ((1 + Real.pi * r) ^ 2 + v ^ 2) := by
    unfold kuramotoNormSq kuramotoRe kuramotoIm
    field_simp [hden_ne]
    ring
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro hrpos
    have hpos : 0 < (4 * Real.pi * r) / ((1 + Real.pi * r) ^ 2 + v ^ 2) :=
      div_pos (by nlinarith) hden_pos
    linarith
  · intro hr0
    rw [hr0] at hid ⊢
    simp at hid
    linarith
  · constructor
    · rintro ⟨hre, him⟩
      unfold kuramotoIm at him
      have hv0 : v = 0 := by
        have h2v : 2 * v = 0 := (div_eq_zero_iff.mp him).resolve_right hden_ne
        linarith
      unfold kuramotoRe at hre
      have hnum : 1 - (Real.pi * r) ^ 2 - v ^ 2 = 0 :=
        (div_eq_zero_iff.mp hre).resolve_right hden_ne
      rw [hv0] at hnum
      have hsq : (Real.pi * r) ^ 2 = 1 := by linarith
      have hpir : Real.pi * r = 1 := by
        have hnn : 0 ≤ Real.pi * r := mul_nonneg (le_of_lt hpi) hr
        nlinarith
      have hr1 : r = 1 / Real.pi := by
        have hpine : Real.pi ≠ 0 := ne_of_gt hpi
        field_simp [hpine]
        linarith
      exact ⟨hr1, hv0⟩
    · rintro ⟨hr1, hv0⟩
      have hpine : Real.pi ≠ 0 := ne_of_gt hpi
      unfold kuramotoRe kuramotoIm
      rw [hr1, hv0]
      constructor
      · have hpir : Real.pi * (1 / Real.pi) = 1 := by field_simp [hpine]
        rw [hpir]
        norm_num
      · simp

theorem solution_cortical_piecewise_sign_audit :
    TargetCorticalPiecewiseSignAudit := by
  dsimp only [TargetCorticalPiecewiseSignAudit]
  unfold corticalA corticalB corticalC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end BioProblems.Proofs.NMDAReceptorNeuralMassModel
