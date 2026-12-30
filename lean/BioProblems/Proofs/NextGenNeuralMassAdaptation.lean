import BioProblems.Statements.NextGenNeuralMassAdaptation

/-!
# Proofs for Population Spiking and Bursting in Next Generation Neural Masses with Spike-Frequency Adaptation

Complete machine-checked Lean 4 proofs for Ferrara, Angulo-Garcia, Torcini, and Olmi (2023),
*Physical Review E* 107(2):024311, `arXiv:2210.04673`, including verbatim formal audits of
four published errata (`L336-L338`, `L400-L407`, `L1101`, `L1102-L1103`).
-/

namespace BioProblems.NextGenNeuralMassAdaptation

/-- Helper: exact 4-term polynomial AM-GM identity `(3a + b)^4 - 256 a^3 b = (a - b)^2 (81 a^2 + 14 a b + b^2)`. -/
private lemma amgm_three_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    256 * a ^ 3 * b ≤ (3 * a + b) ^ 4 := by
  have h : (3 * a + b) ^ 4 - 256 * a ^ 3 * b = (a - b) ^ 2 * (81 * a ^ 2 + 14 * a * b + b ^ 2) := by
    ring
  have hnn : 0 ≤ (a - b) ^ 2 * (81 * a ^ 2 + 14 * a * b + b ^ 2) := by
    have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have h2 : 0 ≤ 81 * a ^ 2 + 14 * a * b + b ^ 2 := by positivity
    exact mul_nonneg h1 h2
  linarith

/-- Helper: exact determinant of `lam * I_4 - H(d)` where entry `(2, 4)` equals `d`. -/
private lemma det_shifted_neural_mass_4x4 (r0 v0 J alpha tauS tauA d lam : ℝ)
    (hS : tauS ≠ 0) (hA : tauA ≠ 0) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      !![2 * v0, 2 * r0, 0, 0;
         -2 * Real.pi ^ 2 * r0, 2 * v0, J, d;
         1 / tauS, 0, -1 / tauS, 0;
         alpha / tauA, 0, 0, -1 / tauA]).det =
      (-2 * d * alpha * r0 * (1 + lam * tauS) +
        (1 + lam * tauA) * (-2 * J * r0 +
          (4 * Real.pi ^ 2 * r0 ^ 2 + (lam - 2 * v0) ^ 2) * (1 + lam * tauS))) /
        (tauA * tauS) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Matrix.one_apply]
  field_simp [hS, hA]
  ring

/-- Helper: exact determinant of `H(d)` (evaluating `lam = 0`). -/
private lemma det_neural_mass_4x4 (r0 v0 J alpha tauS tauA d : ℝ)
    (hS : tauS ≠ 0) (hA : tauA ≠ 0) :
    (!![2 * v0, 2 * r0, 0, 0;
        -2 * Real.pi ^ 2 * r0, 2 * v0, J, d;
        1 / tauS, 0, -1 / tauS, 0;
        alpha / tauA, 0, 0, -1 / tauA] : Matrix (Fin 4) (Fin 4) ℝ).det =
      (-2 * d * alpha * r0 + (-2 * J * r0 + (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2))) /
        (tauA * tauS) := by
  have h := det_shifted_neural_mass_4x4 r0 v0 J alpha tauS tauA d 0 hS hA
  rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at h
  simp only [Even.neg_one_pow (by decide : Even 4), one_mul] at h
  rw [h]
  field_simp [hS, hA]
  ring

theorem solution_single_pop_equilibrium_and_cusp :
    StatementSinglePopEquilibriumAndCusp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Delta etaBar J alpha tauS tauA r0 v0 s0 A0 hr0 hS hA
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    have hSne : tauS ≠ 0 := ne_of_gt hS
    have hAne : tauA ≠ 0 := ne_of_gt hA
    constructor
    · intro hzero
      have h0 : singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 s0 A0 0 = 0 := congrFun hzero 0
      have h1 : singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 s0 A0 1 = 0 := congrFun hzero 1
      have h2 : singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 s0 A0 2 = 0 := congrFun hzero 2
      have h3 : singlePopRHS Delta etaBar J alpha tauS tauA r0 v0 s0 A0 3 = 0 := congrFun hzero 3
      simp only [singlePopRHS] at h0 h1 h2 h3
      have hs : s0 = r0 := by
        have h2' := (div_eq_zero_iff.mp h2).resolve_right hSne
        linarith
      have hAeq : A0 = alpha * r0 := by
        have h3' := (div_eq_zero_iff.mp h3).resolve_right hAne
        linarith
      have hv : v0 = eqV Delta r0 := by
        unfold eqV
        field_simp [hpi, hr0ne] at h0 ⊢
        linarith
      refine ⟨hs, hAeq, hv, ?_⟩
      rw [hs, hAeq, hv] at h1
      unfold eqV at h1
      unfold eqEtaBar
      field_simp [hpi, hr0ne] at h1 ⊢
      linarith
    · rintro ⟨hs, hAeq, hv, heta⟩
      ext i
      fin_cases i
      · simp only [singlePopRHS, Pi.zero_apply]
        rw [hv]; unfold eqV
        field_simp [hpi, hr0ne]
        ring
      · simp only [singlePopRHS, Pi.zero_apply]
        rw [hs, hAeq, hv, heta]; unfold eqV eqEtaBar
        field_simp [hpi, hr0ne]
        ring
      · simp only [singlePopRHS, Pi.zero_apply]
        rw [hs]; ring
      · simp only [singlePopRHS, Pi.zero_apply]
        rw [hAeq]; ring
  · intro Delta r0 hD hr0
    unfold eqV
    have hden : 0 < 2 * Real.pi * r0 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hD) hden
  · intro Delta Jeff r0 hr0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    have h1 : HasDerivAt (fun x : ℝ => (Real.pi * x) ^ 2) (2 * Real.pi ^ 2 * r0) r0 := by
      have hm : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi r0 := by
        simpa using (hasDerivAt_id r0).const_mul Real.pi
      exact (hm.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Jeff * x) Jeff r0 := by
      simpa using (hasDerivAt_id r0).const_mul Jeff
    have h3 : HasDerivAt (fun x : ℝ => Delta ^ 2 / (4 * Real.pi ^ 2 * x ^ 2))
        (-(Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3))) r0 := by
      have hden : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x ^ 2)
          (8 * Real.pi ^ 2 * r0) r0 :=
        ((hasDerivAt_pow 2 r0).const_mul (4 * Real.pi ^ 2)).congr_deriv (by ring)
      have hden_ne : 4 * Real.pi ^ 2 * r0 ^ 2 ≠ 0 := by positivity
      exact ((hasDerivAt_const r0 (Delta ^ 2)).div hden hden_ne).congr_deriv (by
        field_simp [hpi, hr0ne]
        ring)
    have hall : HasDerivAt
        (fun x : ℝ => (Real.pi * x) ^ 2 - Jeff * x - Delta ^ 2 / (4 * Real.pi ^ 2 * x ^ 2))
        (eqEtaBarDeriv Delta Jeff r0) r0 :=
      ((h1.sub h2).sub h3).congr_deriv (by unfold eqEtaBarDeriv; ring)
    exact hall
  · intro Delta r0 hD hr0
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    set a : ℝ := (2 / 3 : ℝ) * Real.pi ^ 2 * r0
    set b : ℝ := Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hsum : 3 * a + b = 2 * Real.pi ^ 2 * r0 + Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3) := by
      dsimp only [a, b]; ring
    have hprod : 256 * a ^ 3 * b = 1024 * Real.pi ^ 4 * Delta ^ 2 / 27 := by
      dsimp only [a, b]
      field_simp [hpi, hr0ne]
      ring
    rw [← hsum, ← hprod]
    exact amgm_three_one a b ha hb
  · intro Delta hD
    dsimp only
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have harg_pos : 0 < Real.sqrt 3 * Delta / (2 * Real.pi ^ 2) := by positivity
    set rc := cuspRate Delta
    have hrc_pos : 0 < rc := Real.sqrt_pos.mpr harg_pos
    have hrc_ne : rc ≠ 0 := ne_of_gt hrc_pos
    have hrc2 : rc ^ 2 = Real.sqrt 3 * Delta / (2 * Real.pi ^ 2) :=
      Real.sq_sqrt (le_of_lt harg_pos)
    have hrc4 : rc ^ 4 = 3 * Delta ^ 2 / (4 * Real.pi ^ 4) := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc rc ^ 4 = (rc ^ 2) ^ 2 := by ring
        _ = (Real.sqrt 3 * Delta / (2 * Real.pi ^ 2)) ^ 2 := by rw [hrc2]
        _ = Real.sqrt 3 ^ 2 * Delta ^ 2 / (4 * Real.pi ^ 4) := by ring
        _ = 3 * Delta ^ 2 / (4 * Real.pi ^ 4) := by rw [hsq3]
    refine ⟨hrc_pos, ?_, ?_, ?_, ?_⟩
    · unfold eqEtaBarDeriv
      ring
    · unfold eqEtaBarSecondDeriv
      rw [hrc4]
      field_simp [hpi]
      ring
    · have hterm : Delta ^ 2 / (2 * Real.pi ^ 2 * rc ^ 3) = (2 / 3 : ℝ) * Real.pi ^ 2 * rc := by
        field_simp [hpi, hrc_ne]
        have hmul : 3 * Delta ^ 2 = 4 * Real.pi ^ 4 * rc ^ 4 := by
          rw [hrc4]; field_simp [hpi]
        linarith
      have hJeq : 2 * Real.pi ^ 2 * rc + Delta ^ 2 / (2 * Real.pi ^ 2 * rc ^ 3) =
          (8 / 3 : ℝ) * Real.pi ^ 2 * rc := by
        rw [hterm]; ring
      rw [hJeq]
      calc ((8 / 3 : ℝ) * Real.pi ^ 2 * rc) ^ 4
          = (4096 / 81 : ℝ) * Real.pi ^ 8 * rc ^ 4 := by ring
        _ = (4096 / 81 : ℝ) * Real.pi ^ 8 * (3 * Delta ^ 2 / (4 * Real.pi ^ 4)) := by rw [hrc4]
        _ = 1024 * Real.pi ^ 4 * Delta ^ 2 / 27 := by field_simp [hpi]; ring
    · unfold eqEtaBar
      have hsim : (Real.pi * rc) ^ 2 -
          (2 * Real.pi ^ 2 * rc + Delta ^ 2 / (2 * Real.pi ^ 2 * rc ^ 3)) * rc -
          Delta ^ 2 / (4 * Real.pi ^ 2 * rc ^ 2) =
          -(Real.pi ^ 2 * rc ^ 2) - 3 * Delta ^ 2 / (4 * Real.pi ^ 2 * rc ^ 2) := by
        field_simp [hpi, hrc_ne]
        ring
      rw [hsim, hrc2]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
      have hD_ne : Delta ≠ 0 := ne_of_gt hD
      field_simp [hpi, hs3_ne, hD_ne]
      nlinarith [hsq3]
  · intro Delta Jeff r0 hD hr0 hcase
    unfold eqEtaBarDeriv
    set F := 2 * Real.pi ^ 2 * r0 + Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3)
    have hFpos : 0 < F := by positivity
    rcases hcase with hle | ⟨hJpos, hJ4⟩
    · linarith
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hr0ne : r0 ≠ 0 := ne_of_gt hr0
      set a : ℝ := (2 / 3 : ℝ) * Real.pi ^ 2 * r0
      set b : ℝ := Delta ^ 2 / (2 * Real.pi ^ 2 * r0 ^ 3)
      have hF4 : 1024 * Real.pi ^ 4 * Delta ^ 2 / 27 ≤ F ^ 4 := by
        have hsum : 3 * a + b = F := by dsimp only [a, b, F]; ring
        have hprod : 256 * a ^ 3 * b = 1024 * Real.pi ^ 4 * Delta ^ 2 / 27 := by
          dsimp only [a, b]; field_simp [hpi, hr0ne]; ring
        rw [← hsum, ← hprod]
        exact amgm_three_one a b (by positivity) (by positivity)
      have hlt4 : Jeff ^ 4 < F ^ 4 := lt_of_lt_of_le hJ4 hF4
      by_contra hnot
      push Not at hnot
      have hle4 : F ^ 4 ≤ Jeff ^ 4 := by
        have hle2 : F ^ 2 ≤ Jeff ^ 2 := by nlinarith
        nlinarith [sq_nonneg F, sq_nonneg Jeff]
      linarith

theorem solution_char_poly_and_appendix_a_errata :
    StatementCharPolyAndAppendixAErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r0 v0 J alpha tauS tauA lam hS hA
    unfold singlePopJacobian charPolyReal
    have h := det_shifted_neural_mass_4x4 r0 v0 J alpha tauS tauA (-1) lam hS hA
    rw [h]
    field_simp [hS, hA]
  · intro Delta J alpha tauS tauA r0 hr0 hS hA
    unfold charPolyReal eqV eqEtaBarDeriv
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    field_simp [hpi, hr0ne, hS, hA]
    ring
  · intro r0 v0 J alpha tauS tauA omega hS hA hv0
    have hSne : tauS ≠ 0 := ne_of_gt hS
    have hAne : tauA ≠ 0 := ne_of_gt hA
    have hden_neg : appendixP3Denom v0 tauS tauA < 0 := by
      unfold appendixP3Denom
      have hprod : 0 < tauA * tauS := mul_pos hA hS
      have hneg : 4 * v0 * (tauA * tauS) < 0 := mul_neg_of_neg_of_pos (by linarith) hprod
      linarith
    have hden_ne : appendixP3Denom v0 tauS tauA ≠ 0 := ne_of_lt hden_neg
    have hprod_ne : tauA * tauS ≠ 0 := mul_ne_zero hAne hSne
    have hre_core :
        (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).re =
          tauA * tauS * omega ^ 4 - appendixP1 r0 v0 tauS tauA * omega ^ 2 -
            appendixP2Exact r0 v0 J alpha tauS tauA / (4 * tauA * tauS) := by
      unfold charPolyComplex appendixP1 appendixP2Exact
      dsimp only
      have hdiv : ((tauA : ℂ) * (tauS : ℂ)) = ((tauA * tauS : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.div_ofReal_re, mul_div_cancel₀ _ hprod_ne]
      simp [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hSne, hAne]
      ring
    have him_core :
        (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).im =
          omega * appendixP3Denom v0 tauS tauA *
            (omega ^ 2 - 2 * appendixP3Exact r0 v0 J alpha tauS tauA) := by
      unfold charPolyComplex appendixP3Exact
      dsimp only
      have hdiv : ((tauA : ℂ) * (tauS : ℂ)) = ((tauA * tauS : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.div_ofReal_im, mul_div_cancel₀ _ hprod_ne]
      simp [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [hden_ne]
      unfold appendixP3Denom
      ring
    refine ⟨hden_neg, hre_core, him_core, ?_⟩
    intro hw2
    rw [hre_core]
    have hw4 : omega ^ 4 = (2 * appendixP3Exact r0 v0 J alpha tauS tauA) ^ 2 := by
      calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
        _ = (2 * appendixP3Exact r0 v0 J alpha tauS tauA) ^ 2 := by rw [hw2]
    rw [hw4, hw2]
    unfold hurwitzH3 appendixP3Exact appendixP2Exact appendixP1 charPolyDeriv0Scaled
      charPoly0Scaled
    dsimp only
    field_simp [hSne, hAne, hden_ne]
    unfold appendixP3Denom
    ring
  · intro r0 v0 J alpha tauS tauA
    unfold appendixP2Exact appendixP2PrintedL1101
    ring
  · intro r0 v0 J alpha tauS tauA hden
    unfold appendixP3Exact appendixP3PrintedL1102
    field_simp [hden]
    ring
  · dsimp only
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp only [singlePopRHS, Pi.zero_apply]; field_simp [hpi]; ring
      · simp only [singlePopRHS, Pi.zero_apply]; field_simp [hpi]; ring
      · simp only [singlePopRHS, Pi.zero_apply]; ring
      · simp only [singlePopRHS, Pi.zero_apply]; ring
    · intro lam
      unfold charPolyComplex
      dsimp only
      push_cast
      field_simp [hpiC]
      ring
    · unfold appendixP3Exact appendixP3Denom
      field_simp [hpi]
      ring
    · have hsimp : appendixP3PrintedL1102 (1 / Real.pi) (-1) ((175 / 24 : ℝ) * Real.pi)
          ((235 / 24 : ℝ) * Real.pi) 1 4 =
          (-75 * Real.pi ^ 2 - 16 * Real.pi + 80) / (168 * Real.pi ^ 2) := by
        unfold appendixP3PrintedL1102 appendixP3Denom
        field_simp [hpi]
        ring
      rw [hsimp]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hnum : -75 * Real.pi ^ 2 - 16 * Real.pi + 80 < 0 := by nlinarith
      have hden : 0 < 168 * Real.pi ^ 2 := by positivity
      exact div_neg_of_neg_of_pos hnum hden
    · unfold appendixP2Exact
      field_simp [hpi]
      ring
    · have hdiff : appendixP2PrintedL1101 (1 / Real.pi) ((175 / 24 : ℝ) * Real.pi)
            ((235 / 24 : ℝ) * Real.pi) 1 4 -
          appendixP2Exact (1 / Real.pi) (-1) ((175 / 24 : ℝ) * Real.pi)
            ((235 / 24 : ℝ) * Real.pi) 1 4 =
          64 * (1 - 1 / Real.pi ^ 2) := by
        unfold appendixP2Exact appendixP2PrintedL1101
        field_simp [hpi]
        ring
      intro hEq
      have hzero : 64 * (1 - 1 / Real.pi ^ 2) = 0 := by linarith
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpos : 0 < 64 * (1 - 1 / Real.pi ^ 2) := by
        have hlt : 1 / Real.pi ^ 2 < 1 := by
          rw [div_lt_one (by positivity)]
          nlinarith
        linarith
      linarith

theorem solution_no_adapt_hopf_and_coupling_bound :
    StatementNoAdaptHopfAndCouplingBound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r0 v0 J tauS tauA lam hS hA
    unfold charPolyComplex noAdaptCubicComplex
    dsimp only
    have hSC : (tauS : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
    have hAC : (tauA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
    push_cast
    field_simp [hSC, hAC]
    ring
  · intro r0 v0 J tauS
    dsimp only
    ring
  · intro Delta r0 J tauS hD hr0 hS hJ omega hw hzero
    have hv0 : eqV Delta r0 < 0 := by
      unfold eqV
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hD) (by positivity)
    set v0 := eqV Delta r0
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    unfold noAdaptCubicComplex at hre him
    simp [pow_three, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hre' : 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
        (1 - 4 * v0 * tauS) * omega ^ 2 = 0 := by linarith
    have him' : omega * (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
        tauS * omega ^ 2) = 0 := by linarith
    have him0 : 4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
        tauS * omega ^ 2 = 0 := (mul_eq_zero.mp him').resolve_left hw
    have hRH0 : 2 * J * r0 * tauS -
        4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) = 0 := by
      have hcomb : (1 - 4 * v0 * tauS) *
            (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 - tauS * omega ^ 2) -
          tauS * (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
            (1 - 4 * v0 * tauS) * omega ^ 2) =
          2 * J * r0 * tauS -
            4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by ring
      rw [him0, hre'] at hcomb
      linarith
    have hterm1 : 0 ≤ 2 * J * r0 * tauS := by positivity
    have hterm2 : 0 < -4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by
      have hp1 : 0 < -4 * v0 := by linarith
      have hp2 : 0 < (2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2 := by
        have hs1 : 0 < (2 * Real.pi * r0 * tauS) ^ 2 := by positivity
        have hs2 : 0 ≤ (2 * v0 * tauS - 1) ^ 2 := sq_nonneg _
        linarith
      exact mul_pos hp1 hp2
    linarith
  · intro Delta r0 J tauS omega hD hr0 hS hw
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    have hSne : tauS ≠ 0 := ne_of_gt hS
    set v0 := eqV Delta r0
    have hv0_def : v0 = -Delta / (2 * Real.pi * r0) := rfl
    constructor
    · intro hzero
      have hre := congrArg Complex.re hzero
      have him := congrArg Complex.im hzero
      unfold noAdaptCubicComplex at hre him
      simp [pow_three, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
      have hre' : 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
          (1 - 4 * v0 * tauS) * omega ^ 2 = 0 := by linarith
      have him' : omega * (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
          tauS * omega ^ 2) = 0 := by linarith
      have him0 : 4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
          tauS * omega ^ 2 = 0 := (mul_eq_zero.mp him').resolve_left hw
      have hw2 : omega ^ 2 = 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 4 * v0 / tauS := by
        field_simp [hSne]
        linarith
      refine ⟨hw2, ?_⟩
      have hRH0 : 2 * J * r0 * tauS =
          4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by
        have hcomb : (1 - 4 * v0 * tauS) *
              (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 - tauS * omega ^ 2) -
            tauS * (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
              (1 - 4 * v0 * tauS) * omega ^ 2) =
            2 * J * r0 * tauS -
              4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by ring
        rw [him0, hre'] at hcomb
        linarith
      rw [hv0_def] at hRH0
      field_simp [hpi, hr0ne, hSne] at hRH0 ⊢
      linarith
    · rintro ⟨hw2, hJeq⟩
      apply Complex.ext
      · unfold noAdaptCubicComplex
        simp [pow_three, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.add_im, Complex.sub_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        calc -((1 - 4 * v0 * tauS) * (omega * omega)) +
              (4 * (Real.pi * Real.pi) * (r0 * r0) + 4 * (v0 * v0) - 2 * J * r0)
            = 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
                (1 - 4 * v0 * tauS) * omega ^ 2 := by ring
          _ = 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 -
                2 * (-4 * Real.pi * Delta * tauS -
                  Delta / (Real.pi * r0 ^ 2 * tauS) * (1 + Delta * tauS / (Real.pi * r0)) ^ 2) * r0 -
                (1 - 4 * v0 * tauS) * (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 4 * v0 / tauS) := by
              rw [hw2, hJeq]
          _ = 0 := by rw [hv0_def]; field_simp [hpi, hr0ne, hSne]; ring
      · unfold noAdaptCubicComplex
        simp [pow_three, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.add_im, Complex.sub_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        calc -(tauS * (omega * (omega * omega))) +
              (4 * (Real.pi * Real.pi) * (r0 * r0) * tauS + 4 * (v0 * v0) * tauS - 4 * v0) * omega
            = omega * (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
                tauS * omega ^ 2) := by ring
          _ = omega * (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
                tauS * (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 4 * v0 / tauS)) := by rw [hw2]
          _ = 0 := by field_simp [hSne]; ring
  · intro Delta r0 J tauS omega hD hr0 hS hw hzero
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    have hSne : tauS ≠ 0 := ne_of_gt hS
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    set v0 := eqV Delta r0
    unfold noAdaptCubicComplex at hre him
    simp [pow_three, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hre' : 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
        (1 - 4 * v0 * tauS) * omega ^ 2 = 0 := by linarith
    have him' : omega * (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
        tauS * omega ^ 2) = 0 := by linarith
    have him0 : 4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
        tauS * omega ^ 2 = 0 := (mul_eq_zero.mp him').resolve_left hw
    have hJ : J = -4 * Real.pi * Delta * tauS -
        (Delta / (Real.pi * r0 ^ 2 * tauS)) * (1 + Delta * tauS / (Real.pi * r0)) ^ 2 := by
      have hRH0 : 2 * J * r0 * tauS =
          4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by
        have hcomb : (1 - 4 * v0 * tauS) *
              (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 - tauS * omega ^ 2) -
            tauS * (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * J * r0 -
              (1 - 4 * v0 * tauS) * omega ^ 2) =
            2 * J * r0 * tauS -
              4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by ring
        rw [him0, hre'] at hcomb
        linarith
      have hv0_def : v0 = -Delta / (2 * Real.pi * r0) := rfl
      rw [hv0_def] at hRH0
      field_simp [hpi, hr0ne, hSne] at hRH0 ⊢
      linarith
    have hpos : 0 < (Delta / (Real.pi * r0 ^ 2 * tauS)) * (1 + Delta * tauS / (Real.pi * r0)) ^ 2 := by
      positivity
    linarith
  · intro Delta r0 Js Jc tauS omega hD hr0 hS hw hzero
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0ne : r0 ≠ 0 := ne_of_gt hr0
    have hSne : tauS ≠ 0 := ne_of_gt hS
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    set v0 := eqV Delta r0
    unfold noAdaptCubicComplex at hre him
    simp [pow_three, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hre' : 4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * (Js - Jc) * r0 -
        (1 - 4 * v0 * tauS) * omega ^ 2 = 0 := by linarith
    have him' : omega * (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
        tauS * omega ^ 2) = 0 := by linarith
    have him0 : 4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 -
        tauS * omega ^ 2 = 0 := (mul_eq_zero.mp him').resolve_left hw
    have hJt : Js - Jc = -4 * Real.pi * Delta * tauS -
        (Delta / (Real.pi * r0 ^ 2 * tauS)) * (1 + Delta * tauS / (Real.pi * r0)) ^ 2 := by
      have hRH0 : 2 * (Js - Jc) * r0 * tauS =
          4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by
        have hcomb : (1 - 4 * v0 * tauS) *
              (4 * Real.pi ^ 2 * r0 ^ 2 * tauS + 4 * v0 ^ 2 * tauS - 4 * v0 - tauS * omega ^ 2) -
            tauS * (4 * Real.pi ^ 2 * r0 ^ 2 + 4 * v0 ^ 2 - 2 * (Js - Jc) * r0 -
              (1 - 4 * v0 * tauS) * omega ^ 2) =
            2 * (Js - Jc) * r0 * tauS -
              4 * v0 * ((2 * Real.pi * r0 * tauS) ^ 2 + (2 * v0 * tauS - 1) ^ 2) := by ring
        rw [him0, hre'] at hcomb
        linarith
      have hv0_def : v0 = -Delta / (2 * Real.pi * r0) := rfl
      rw [hv0_def] at hRH0
      field_simp [hpi, hr0ne, hSne] at hRH0 ⊢
      linarith
    have hpos : 0 < (Delta / (Real.pi * r0 ^ 2 * tauS)) * (1 + Delta * tauS / (Real.pi * r0)) ^ 2 := by
      positivity
    linarith

theorem solution_sfa_bogdanov_takens_and_hopf_manifold :
    StatementSFABogdanovTakensAndHopfManifold := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r0 v0 J alpha tauS tauA hS hA
    refine ⟨?_, ?_, ?_⟩
    · have hLs : HasDerivAt (fun lam : ℝ => 1 + lam * tauS) tauS 0 := by
        simpa using ((hasDerivAt_id 0).mul_const tauS).const_add 1
      have hLa : HasDerivAt (fun lam : ℝ => 1 + lam * tauA) tauA 0 := by
        simpa using ((hasDerivAt_id 0).mul_const tauA).const_add 1
      have hsq : HasDerivAt (fun lam : ℝ => (lam - 2 * v0) ^ 2) (-4 * v0) 0 :=
        (((hasDerivAt_id 0).sub_const (2 * v0)).pow 2).congr_deriv (by simp [id]; ring)
      have hsum : HasDerivAt (fun lam : ℝ => 4 * Real.pi ^ 2 * r0 ^ 2 + (lam - 2 * v0) ^ 2)
          (-4 * v0) 0 :=
        hsq.const_add (4 * Real.pi ^ 2 * r0 ^ 2)
      have hmul := hsum.mul hLs
      have hinner := hmul.const_add (-2 * J * r0)
      have h1 := hLs.const_mul (2 * alpha * r0)
      have h2 := hLa.mul hinner
      have hnum : HasDerivAt
          (fun lam : ℝ => 2 * alpha * r0 * (1 + lam * tauS) +
            (1 + lam * tauA) * (-2 * J * r0 +
              (4 * Real.pi ^ 2 * r0 ^ 2 + (lam - 2 * v0) ^ 2) * (1 + lam * tauS)))
          (charPolyDeriv0Scaled r0 v0 J alpha tauS tauA) 0 :=
        (h1.add h2).congr_deriv (by unfold charPolyDeriv0Scaled; simp only [Pi.mul_apply]; ring)
      exact hnum.div_const (tauA * tauS)
    · unfold charPolyDeriv0Scaled charPoly0Scaled
      ring
    · unfold charPolyDeriv0Scaled charPoly0Scaled
      ring
  · intro Delta r0 J alpha tauS tauA hD hr0 hS hA hal0 hp0 hp1
    have hv0 : eqV Delta r0 < 0 := by
      unfold eqV
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hD) (by positivity)
    set v0 := eqV Delta r0
    have hcomb1 : J * r0 * tauS - alpha * r0 * tauA - 2 * v0 = 0 := by
      have hid : charPolyDeriv0Scaled r0 v0 J alpha tauS tauA -
          (tauA + tauS) * charPoly0Scaled r0 v0 J alpha =
          2 * (J * r0 * tauS - alpha * r0 * tauA - 2 * v0) := by
        unfold charPolyDeriv0Scaled charPoly0Scaled; ring
      rw [hp0, hp1] at hid
      linarith
    have hcomb2 : alpha * r0 * (tauA - tauS) =
        2 * Real.pi ^ 2 * r0 ^ 2 * tauS + 2 * v0 ^ 2 * tauS - 2 * v0 := by
      have hid : charPolyDeriv0Scaled r0 v0 J alpha tauS tauA -
          tauA * charPoly0Scaled r0 v0 J alpha =
          2 * (alpha * r0 * (tauS - tauA) + 2 * Real.pi ^ 2 * r0 ^ 2 * tauS +
            2 * v0 ^ 2 * tauS - 2 * v0) := by
        unfold charPolyDeriv0Scaled charPoly0Scaled; ring
      rw [hp0, hp1] at hid
      linarith
    have hrhs_pos : 0 < 2 * Real.pi ^ 2 * r0 ^ 2 * tauS + 2 * v0 ^ 2 * tauS - 2 * v0 := by
      have h1 : 0 < 2 * Real.pi ^ 2 * r0 ^ 2 * tauS := by positivity
      have h2 : 0 ≤ 2 * v0 ^ 2 * tauS := by positivity
      linarith
    have hprod_pos : 0 < alpha * r0 * (tauA - tauS) := by linarith
    have hal_pos : 0 < alpha := by
      rcases eq_or_lt_of_le hal0 with rfl | hpos
      · exfalso; simp at hprod_pos
      · exact hpos
    have htau_lt : tauS < tauA := by
      have h1 : 0 < alpha * r0 := mul_pos hal_pos hr0
      nlinarith
    have hJ_gt : alpha < J := by
      unfold charPoly0Scaled at hp0
      have hpos : 0 < 2 * Real.pi ^ 2 * r0 ^ 2 + 2 * v0 ^ 2 := by positivity
      nlinarith
    have hJ_lt : J < (tauA / tauS) * alpha := by
      have h1 : J * r0 * tauS < alpha * r0 * tauA := by linarith
      have h2 : J * tauS < alpha * tauA := by nlinarith
      rw [div_mul_eq_mul_div, lt_div_iff₀ hS]
      linarith
    exact ⟨hal_pos, htau_lt, hJ_gt, hJ_lt⟩
  · intro r0 v0 J alpha tauS tauA omega hS hA hne hw
    have hSne : tauS ≠ 0 := ne_of_gt hS
    have hAne : tauA ≠ 0 := ne_of_gt hA
    have hsub : tauA - tauS ≠ 0 := sub_ne_zero.mpr hne
    have hprod_ne : tauA * tauS ≠ 0 := mul_ne_zero hAne hSne
    have hre_eq :
        (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).re =
          tauA * tauS * omega ^ 4 -
            (1 + 4 * Real.pi ^ 2 * r0 ^ 2 * tauA * tauS + 4 * v0 ^ 2 * tauA * tauS -
              4 * v0 * (tauA + tauS)) * omega ^ 2 +
            2 * (-(J * r0) + alpha * r0 + 2 * Real.pi ^ 2 * r0 ^ 2 + 2 * v0 ^ 2) := by
      unfold charPolyComplex
      dsimp only
      have hdiv : ((tauA : ℂ) * (tauS : ℂ)) = ((tauA * tauS : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.div_ofReal_re]
      field_simp [hSne, hAne]
      simp [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him_eq :
        (tauA * tauS) * (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).im =
          omega * ((4 * v0 * tauA * tauS - tauA - tauS) * omega ^ 2 +
            2 * (-(J * r0) * tauA + (alpha * r0) * tauS +
              2 * Real.pi ^ 2 * r0 ^ 2 * (tauA + tauS) + 2 * v0 ^ 2 * (tauA + tauS) - 2 * v0)) := by
      unfold charPolyComplex
      dsimp only
      have hdiv : ((tauA : ℂ) * (tauS : ℂ)) = ((tauA * tauS : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.div_ofReal_im]
      field_simp [hSne, hAne]
      simp [sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    constructor
    · intro hzero
      have hre0 : (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).re = 0 := by
        rw [hzero]; rfl
      have him0 : (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).im = 0 := by
        rw [hzero]; rfl
      rw [hre0, mul_zero] at hre_eq
      rw [him0, mul_zero] at him_eq
      have hre1 : tauA * tauS * omega ^ 4 -
          (1 + 4 * Real.pi ^ 2 * r0 ^ 2 * tauA * tauS + 4 * v0 ^ 2 * tauA * tauS -
            4 * v0 * (tauA + tauS)) * omega ^ 2 +
          2 * (-(J * r0) + alpha * r0 + 2 * Real.pi ^ 2 * r0 ^ 2 + 2 * v0 ^ 2) = 0 := hre_eq.symm
      have him1 : (4 * v0 * tauA * tauS - tauA - tauS) * omega ^ 2 +
          2 * (-(J * r0) * tauA + (alpha * r0) * tauS +
            2 * Real.pi ^ 2 * r0 ^ 2 * (tauA + tauS) + 2 * v0 ^ 2 * (tauA + tauS) - 2 * v0) = 0 :=
        (mul_eq_zero.mp him_eq.symm).resolve_left hw
      constructor
      · field_simp [hsub]
        linear_combination tauS * hre1 - him1
      · field_simp [hsub]
        linear_combination tauA * hre1 - him1
    · rintro ⟨hJ, hal⟩
      apply Complex.ext
      · have hmul : (tauA * tauS) *
            (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).re = 0 := by
          rw [hre_eq, hJ, hal]
          field_simp [hsub]
          ring
        exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
      · have hmul : (tauA * tauS) *
            (charPolyComplex r0 v0 J alpha tauS tauA ((omega : ℂ) * Complex.I)).im = 0 := by
          rw [him_eq, hJ, hal]
          field_simp [hsub]
          ring
        exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
  · intro r0 v0 J alpha tau lam htau
    unfold charPolyComplex noAdaptCubicComplex
    dsimp only
    have htauC : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau
    push_cast
    field_simp [htauC]
    ring

theorem solution_two_pop_block_diag_and_published_errata :
    StatementTwoPopBlockDiagAndPublishedErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Delta etaBar Js Jc alpha tauS tauA x
    ext i
    rcases i with i | i <;> fin_cases i <;> simp [twoPopRHS, popSwap]
  · constructor
    · unfold ltTransform ltTransformInv
      rw [Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.one_apply, Matrix.smul_apply] <;> split_ifs <;> norm_num
    · unfold ltTransform ltTransformInv
      rw [Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.one_apply, Matrix.smul_apply] <;> split_ifs <;> norm_num
  · intro Delta etaBar Js Jc alpha tauS tauA yl
    dsimp only
    constructor
    · ext i
      fin_cases i <;>
      · simp [Function.comp_apply, ltTransform, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.one_apply,
          twoPopRHS, singlePopRHS]
        ring
    · ext i
      fin_cases i <;>
      · simp [Function.comp_apply, ltTransform, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.one_apply,
          twoPopRHS]
  · intro rl vl Js Jc alpha tauS tauA
    have hAB_add : singlePopJacobian rl vl Js alpha tauS tauA + crossCouplingBlock Jc =
        singlePopJacobian rl vl (Js + Jc) alpha tauS tauA := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [singlePopJacobian, crossCouplingBlock]
    have hAB_sub : singlePopJacobian rl vl Js alpha tauS tauA - crossCouplingBlock Jc =
        singlePopJacobian rl vl (Js - Jc) alpha tauS tauA := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [singlePopJacobian, crossCouplingBlock, sub_eq_add_neg]
    have hsim : ltTransform * twoPopSymJacobian rl vl Js Jc alpha tauS tauA * ltTransformInv =
        Matrix.fromBlocks
          (singlePopJacobian rl vl (Js + Jc) alpha tauS tauA) 0
          0 (singlePopJacobian rl vl (Js - Jc) alpha tauS tauA) := by
      unfold ltTransform ltTransformInv twoPopSymJacobian
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      rw [← hAB_add, ← hAB_sub]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_neg, Matrix.smul_mul,
          Matrix.smul_apply, smul_eq_mul] <;> ring
    refine ⟨hsim, ?_⟩
    intro lam
    have hTT : ltTransform * ltTransformInv = 1 := by
      unfold ltTransform ltTransformInv
      rw [Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.one_apply, Matrix.smul_apply] <;> split_ifs <;> norm_num
    have hconj : ltTransform *
        (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
          twoPopSymJacobian rl vl Js Jc alpha tauS tauA) * ltTransformInv =
        Matrix.fromBlocks
          (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - singlePopJacobian rl vl (Js + Jc) alpha tauS tauA) 0
          0 (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - singlePopJacobian rl vl (Js - Jc) alpha tauS tauA) := by
      calc ltTransform * (lam • 1 - twoPopSymJacobian rl vl Js Jc alpha tauS tauA) * ltTransformInv
          = lam • (ltTransform * ltTransformInv) -
              ltTransform * twoPopSymJacobian rl vl Js Jc alpha tauS tauA * ltTransformInv := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
        _ = lam • 1 - Matrix.fromBlocks
              (singlePopJacobian rl vl (Js + Jc) alpha tauS tauA) 0
              0 (singlePopJacobian rl vl (Js - Jc) alpha tauS tauA) := by
            rw [hTT, hsim]
        _ = Matrix.fromBlocks
              (lam • 1 - singlePopJacobian rl vl (Js + Jc) alpha tauS tauA) 0
              0 (lam • 1 - singlePopJacobian rl vl (Js - Jc) alpha tauS tauA) := by
            ext i j
            rcases i with i | i <;> rcases j with j | j <;>
              simp [Matrix.one_apply, Matrix.smul_apply]
    have hdet_prod : ltTransform.det * ltTransformInv.det = 1 := by
      rw [← Matrix.det_mul, hTT, Matrix.det_one]
    have hdet_eq :
        (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
          twoPopSymJacobian rl vl Js Jc alpha tauS tauA).det =
        (ltTransform *
          (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
            twoPopSymJacobian rl vl Js Jc alpha tauS tauA) * ltTransformInv).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
              twoPopSymJacobian rl vl Js Jc alpha tauS tauA).det
          = (ltTransform.det * ltTransformInv.det) *
              (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
                twoPopSymJacobian rl vl Js Jc alpha tauS tauA).det := by rw [hdet_prod, one_mul]
        _ = ltTransform.det *
              (lam • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) -
                twoPopSymJacobian rl vl Js Jc alpha tauS tauA).det * ltTransformInv.det := by ring
    rw [hdet_eq, hconj, Matrix.det_fromBlocks_zero₁₂]
  · intro Delta rl Js Jc alpha tauS tauA hD hrl hS hA hal0 hJs hJc hdet
    have hSne : tauS ≠ 0 := ne_of_gt hS
    have hAne : tauA ≠ 0 := ne_of_gt hA
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrlne : rl ≠ 0 := ne_of_gt hrl
    have hchar : (singlePopJacobian rl (eqV Delta rl) (Js - Jc) alpha tauS tauA).det =
        (-2 * (-1) * alpha * rl +
          (-2 * (Js - Jc) * rl + (4 * Real.pi ^ 2 * rl ^ 2 + 4 * eqV Delta rl ^ 2))) /
          (tauA * tauS) :=
      det_neural_mass_4x4 rl (eqV Delta rl) (Js - Jc) alpha tauS tauA (-1) hSne hAne
    rw [hdet] at hchar
    have hnum0 : -2 * (-1) * alpha * rl +
        (-2 * (Js - Jc) * rl + (4 * Real.pi ^ 2 * rl ^ 2 + 4 * eqV Delta rl ^ 2)) = 0 :=
      (div_eq_zero_iff.mp hchar.symm).resolve_right (mul_ne_zero hAne hSne)
    have hJeff : Js - Jc - alpha = 2 * Real.pi ^ 2 * rl + Delta ^ 2 / (2 * Real.pi ^ 2 * rl ^ 3) := by
      unfold eqV at hnum0
      field_simp [hpi, hrlne] at hnum0 ⊢
      linarith
    have hpos : 0 < 2 * Real.pi ^ 2 * rl + Delta ^ 2 / (2 * Real.pi ^ 2 * rl ^ 3) := by positivity
    have hJs_abs : |Js| = -Js := abs_of_neg hJs
    have hJc_abs : |Jc| = -Jc := abs_of_neg hJc
    rw [hJs_abs, hJc_abs]
    constructor
    · linarith
    · have hgap : -Jc - -Js - alpha = 2 * Real.pi ^ 2 * rl + Delta ^ 2 / (2 * Real.pi ^ 2 * rl ^ 3) := by
        linarith
      rw [hgap]
      set a : ℝ := (2 / 3 : ℝ) * Real.pi ^ 2 * rl
      set b : ℝ := Delta ^ 2 / (2 * Real.pi ^ 2 * rl ^ 3)
      have hsum : 3 * a + b = 2 * Real.pi ^ 2 * rl + Delta ^ 2 / (2 * Real.pi ^ 2 * rl ^ 3) := by
        dsimp only [a, b]; ring
      have hprod : 256 * a ^ 3 * b = 1024 * Real.pi ^ 4 * Delta ^ 2 / 27 := by
        dsimp only [a, b]; field_simp [hpi, hrlne]; ring
      rw [← hsum, ← hprod]
      exact amgm_three_one a b (by positivity) (by positivity)
  · intro Delta etaBar Js Jc alpha tauS tauA rl vl sl Al
    refine ⟨?_, ?_, ?_⟩
    · simp only [longitudinalRHSPrintedL335, singlePopRHS]; ring
    · simp only [longitudinalRHSPrintedL335, singlePopRHS]; ring
    · simp only [longitudinalRHSPrintedL335, singlePopRHS]; ring
  · intro rl vl Jeff alpha tauS tauA lam hS hA
    have h1 : (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        singlePopJacobian rl vl Jeff alpha tauS tauA).det =
        (-2 * (-1) * alpha * rl * (1 + lam * tauS) +
          (1 + lam * tauA) * (-2 * Jeff * rl +
            (4 * Real.pi ^ 2 * rl ^ 2 + (lam - 2 * vl) ^ 2) * (1 + lam * tauS))) /
          (tauA * tauS) :=
      det_shifted_neural_mass_4x4 rl vl Jeff alpha tauS tauA (-1) lam hS hA
    have h2 : (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        twoPopBlockJacobianPrintedL401 rl vl Jeff alpha tauS tauA).det =
        (-2 * (-1 / tauA) * alpha * rl * (1 + lam * tauS) +
          (1 + lam * tauA) * (-2 * Jeff * rl +
            (4 * Real.pi ^ 2 * rl ^ 2 + (lam - 2 * vl) ^ 2) * (1 + lam * tauS))) /
          (tauA * tauS) :=
      det_shifted_neural_mass_4x4 rl vl Jeff alpha tauS tauA (-1 / tauA) lam hS hA
    have h10 : (singlePopJacobian rl vl Jeff alpha tauS tauA).det =
        (-2 * (-1) * alpha * rl + (-2 * Jeff * rl + (4 * Real.pi ^ 2 * rl ^ 2 + 4 * vl ^ 2))) /
          (tauA * tauS) :=
      det_neural_mass_4x4 rl vl Jeff alpha tauS tauA (-1) hS hA
    have h20 : (twoPopBlockJacobianPrintedL401 rl vl Jeff alpha tauS tauA).det =
        (-2 * (-1 / tauA) * alpha * rl + (-2 * Jeff * rl + (4 * Real.pi ^ 2 * rl ^ 2 + 4 * vl ^ 2))) /
          (tauA * tauS) :=
      det_neural_mass_4x4 rl vl Jeff alpha tauS tauA (-1 / tauA) hS hA
    have h00 : (twoPopBlockJacobianPrintedL401 0 0 Jeff alpha tauS tauA).det =
        (-2 * (-1 / tauA) * alpha * 0 + (-2 * Jeff * 0 + (4 * Real.pi ^ 2 * 0 ^ 2 + 4 * 0 ^ 2))) /
          (tauA * tauS) :=
      det_neural_mass_4x4 0 0 Jeff alpha tauS tauA (-1 / tauA) hS hA
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2]
      field_simp [hS, hA]
      ring
    · rw [h10, h20]
      field_simp [hS, hA]
      ring
    · rw [h00]
      ring

end BioProblems.NextGenNeuralMassAdaptation
