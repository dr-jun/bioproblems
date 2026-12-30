import BioProblems.Statements.CTRNNGlobalCodim2Bifurcations

/-!
# Proofs for The Global Structure of Codimension-2 Local Bifurcations in CTRNNs

Complete machine-checked Lean 4 proofs for Randall D. Beer (2022),
*Biological Cybernetics* 116(4):501-515 (DOI:10.1007/s00422-022-00938-5),
arXiv:2111.04547 (`q-bio.NC, cs.NE`).
-/

namespace BioProblems.CTRNNGlobalCodim2Bifurcations

private lemma sigma_inv_eval (s eps : ℝ) (hs0 : 0 < s) (hs14 : s ≤ 1 / 4)
    (heps : eps = 1 ∨ eps = -1) :
    0 < (1 + eps * Real.sqrt (1 - 4 * s) - 2 * s) / (2 * s) ∧
    sigma (sigmaDerivInv eps s) = (1 + eps * Real.sqrt (1 - 4 * s)) / 2 ∧
    sigmaDeriv1 (sigmaDerivInv eps s) = s := by
  have h14 : 0 ≤ 1 - 4 * s := by linarith
  set r := Real.sqrt (1 - 4 * s)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg (1 - 4 * s)
  have hr_sq : r ^ 2 = 1 - 4 * s := Real.sq_sqrt h14
  have heps_sq : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have hfactor : (1 + eps * r) ^ 2 = 2 * (1 + eps * r - 2 * s) := by
    calc (1 + eps * r) ^ 2 = 1 + 2 * eps * r + eps ^ 2 * r ^ 2 := by ring
      _ = 1 + 2 * eps * r + 1 * (1 - 4 * s) := by rw [heps_sq, hr_sq]
      _ = 2 * (1 + eps * r - 2 * s) := by ring
  have h1_add_pos : 0 < 1 + eps * r := by
    have hlt : r < 1 := by nlinarith
    rcases heps with rfl | rfl <;> linarith
  have harg_pos : 0 < (1 + eps * r - 2 * s) / (2 * s) := by
    have hnum : 0 < 1 + eps * r - 2 * s := by nlinarith
    exact div_pos hnum (by linarith)
  have hsig_eq : sigma (sigmaDerivInv eps s) = (1 + eps * r) / 2 := by
    unfold sigma sigmaDerivInv
    dsimp only [r] at harg_pos hfactor h1_add_pos ⊢
    rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
    have hnum_ne : 1 + eps * r - 2 * s ≠ 0 := by nlinarith
    have h1r_ne : 1 + eps * r ≠ 0 := ne_of_gt h1_add_pos
    have hsum : 1 + 2 * s / (1 + eps * r - 2 * s) = 2 / (1 + eps * r) := by
      field_simp [hnum_ne, h1r_ne]
      nlinarith [hfactor]
    rw [hsum, inv_div]
  refine ⟨harg_pos, hsig_eq, ?_⟩
  unfold sigmaDeriv1
  rw [hsig_eq]
  have hprod : (1 + eps * r) / 2 * (1 - (1 + eps * r) / 2) = (1 - eps ^ 2 * r ^ 2) / 4 := by ring
  rw [hprod, heps_sq, hr_sq]
  ring

theorem solution_sigmoid_inverse_and_1neuron_bifurcation :
    StatementSigmoidInverseAnd1NeuronBifurcation := by
  refine ⟨?_, sigma_inv_eval, ?_, ?_⟩
  · intro x
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hden_pos : 0 < 1 + Real.exp (-x) := by linarith
    have hden_ne : 1 + Real.exp (-x) ≠ 0 := ne_of_gt hden_pos
    have hsig_pos : 0 < sigma x := by
      unfold sigma
      exact inv_pos.mpr hden_pos
    have hsig_lt_one : sigma x < 1 := by
      unfold sigma
      have h1 : 1 < 1 + Real.exp (-x) := by linarith
      exact inv_lt_one_iff₀.mpr (Or.inr h1)
    have hderiv_sig : HasDerivAt sigma (sigmaDeriv1 x) x := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (Real.exp (-x) * (-1)) x := by
        simpa using (h1.exp.const_add (1 : ℝ))
      have h3 : HasDerivAt (fun t : ℝ => (1 + Real.exp (-t))⁻¹)
          (-(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2) x :=
        h2.inv hden_ne
      have hval : -(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2 = sigmaDeriv1 x := by
        unfold sigmaDeriv1 sigma
        field_simp [hden_ne]
        ring
      rwa [hval] at h3
    have hderiv_sig1 : HasDerivAt sigmaDeriv1 (sigmaDeriv2 x) x := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - sigma t) (-sigmaDeriv1 x) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).fun_sub hderiv_sig
        simpa using h
      have hmul : HasDerivAt (fun t : ℝ => sigma t * (1 - sigma t))
          (sigmaDeriv1 x * (1 - sigma x) + sigma x * (-sigmaDeriv1 x)) x :=
        hderiv_sig.fun_mul hsub
      have hval : sigmaDeriv1 x * (1 - sigma x) + sigma x * (-sigmaDeriv1 x) = sigmaDeriv2 x := by
        unfold sigmaDeriv2
        ring
      rw [hval] at hmul
      exact hmul
    have hderiv_sig2 : HasDerivAt sigmaDeriv2 (sigmaDeriv3 x) x := by
      have h2sig : HasDerivAt (fun t : ℝ => 2 * sigma t) (2 * sigmaDeriv1 x) x :=
        hderiv_sig.const_mul 2
      have hsub : HasDerivAt (fun t : ℝ => 1 - 2 * sigma t) (-(2 * sigmaDeriv1 x)) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).fun_sub h2sig
        simpa using h
      have hmul : HasDerivAt (fun t : ℝ => sigmaDeriv1 t * (1 - 2 * sigma t))
          (sigmaDeriv2 x * (1 - 2 * sigma x) + sigmaDeriv1 x * (-(2 * sigmaDeriv1 x))) x :=
        hderiv_sig1.fun_mul hsub
      have hval : sigmaDeriv2 x * (1 - 2 * sigma x) + sigmaDeriv1 x * (-(2 * sigmaDeriv1 x)) =
          sigmaDeriv3 x := by
        unfold sigmaDeriv3 sigmaDeriv2 sigmaDeriv1
        ring
      rw [hval] at hmul
      exact hmul
    refine ⟨hderiv_sig, hderiv_sig1, hderiv_sig2, ?_, ?_, ?_⟩
    · unfold sigmaDeriv2 sigmaDeriv1
      ring
    · unfold sigmaDeriv1
      nlinarith
    · unfold sigmaDeriv1
      nlinarith [sq_nonneg (sigma x - 1 / 2)]
  · intro w eps hw heps
    have hw_pos : 0 < w := by linarith
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    have hs_pos : 0 < (1 / w : ℝ) := one_div_pos.mpr hw_pos
    have hs_le : (1 / w : ℝ) ≤ 1 / 4 := by
      rw [one_div_le_one_div hw_pos (by norm_num)]
      exact hw
    have hsig_eq : sigma (sigmaDerivInv eps (1 / w)) =
        (1 + eps * Real.sqrt (1 - 4 * (1 / w))) / 2 :=
      (sigma_inv_eval (1 / w) eps hs_pos hs_le heps).2.1
    set r := Real.sqrt (1 - 4 * (1 / w))
    have hsqrt_rel : w * r = Real.sqrt (w * (w - 4)) := by
      have hrew : w * (w - 4) = w ^ 2 * (1 - 4 * (1 / w)) := by
        field_simp [hw_ne]
      dsimp only [r]
      rw [hrew, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq (le_of_lt hw_pos)]
    unfold theta1D
    rw [hsig_eq]
    unfold sigmaDerivInv
    change Real.log ((1 + eps * r - 2 * (1 / w)) / (2 * (1 / w))) - w * ((1 + eps * r) / 2) =
      Real.log ((w - 2 + eps * Real.sqrt (w * (w - 4))) / 2) -
        (w + eps * Real.sqrt (w * (w - 4))) / 2
    have harg_eq :
        (1 + eps * r - 2 * (1 / w)) / (2 * (1 / w)) =
        (w - 2 + eps * Real.sqrt (w * (w - 4))) / 2 := by
      rw [← hsqrt_rel]
      field_simp [hw_ne]
      ring
    have hterm_eq : w * ((1 + eps * r) / 2) = (w + eps * Real.sqrt (w * (w - 4))) / 2 := by
      rw [← hsqrt_rel]
      ring
    rw [harg_eq, hterm_eq]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold theta1D sigmaDerivInv sigma
      norm_num
    · unfold theta1D sigmaDerivInv sigma
      norm_num
    · unfold sigmaDeriv1 sigma
      norm_num
    · unfold sigmaDeriv2 sigmaDeriv1 sigma
      norm_num

theorem solution_2neuron_bifurcations_and_BT_errata :
    Statement2NeuronBifurcationsAndBTErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w11 w12 w21 w22 s1 s2
    unfold ctrnnJac2 detW2 printedS2L625
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [Matrix.det_fin_two_of]
      ring
    · simp only [Matrix.det_fin_two_of, detW2]
      ring
  · intro w11 w12 w21 w22 s1 s2 pp1 pp2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
      · simp [ctrnnJac2, qVec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two_of]
        ring
    · ext i
      fin_cases i <;>
      · simp [ctrnnJac2, pVec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two_of]
        ring
    · simp [weightMat2, qVec2, pVec2, cuspB2, detW2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [qVec2, pVec2, dotProduct, Fin.sum_univ_two]
      ring
    · simp [ctrnnJac2, qVec2, pVec2, dotProduct, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.det_fin_two_of]
      ring
  · intro w12 w22 s2 hw12 hs2
    unfold printedBT2L727
    have h1 : 0 < w12 ^ 2 * s2 ^ 2 := mul_pos (sq_pos_of_ne_zero hw12) (sq_pos_of_ne_zero hs2)
    have h2 : 0 ≤ (w22 * s2 - 1) ^ 2 := sq_nonneg _
    linarith
  · unfold cuspB2PPPrintedL701 cuspB2PPExact detW2
    intro hEq
    have hsqrt_pos : 0 < Real.sqrt (1 - 4 * (3 / 20 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    have hsimp : ((2 * (3 / 20 : ℝ) - 1) ^ 2 - (2 * (1 / 20 : ℝ) - 1) ^ 2) *
        ((10 * 2 - (-10) * 10) * (1 / 20 : ℝ) - 10) * (3 / 20 : ℝ) *
        Real.sqrt (1 - 4 * (3 / 20 : ℝ)) = 0 := by linarith
    have hcoef : ((2 * (3 / 20 : ℝ) - 1) ^ 2 - (2 * (1 / 20 : ℝ) - 1) ^ 2) *
        ((10 * 2 - (-10) * 10) * (1 / 20 : ℝ) - 10) * (3 / 20 : ℝ) = 24 / 125 := by norm_num
    rw [hcoef] at hsimp
    linarith
  · intro w11 w12 w21 w22 a dW ha2 ha hw11 hw22 hdwa
    have hdW_eq : dW = w11 * w22 - w12 * w21 := rfl
    have h1 : w11 * ((w12 * w21 + a) / (a * w11)) + w22 * (w11 / (dW - a)) - 2 = 0 := by
      field_simp [ha, hw11, hdwa]
      linear_combination ha2 - a * hdW_eq
    have h2 : 1 - w11 * ((w12 * w21 + a) / (a * w11)) - w22 * (w11 / (dW - a)) +
        dW * ((w12 * w21 + a) / (a * w11)) * (w11 / (dW - a)) = 0 := by
      field_simp [ha, hw11, hdwa]
      linear_combination a * hdW_eq
    have h3 : w11 * (w22 / (dW - a)) + w22 * ((w12 * w21 + a) / (a * w22)) - 2 = 0 := by
      field_simp [ha, hw22, hdwa]
      linear_combination ha2 - a * hdW_eq
    have h4 : 1 - w11 * (w22 / (dW - a)) - w22 * ((w12 * w21 + a) / (a * w22)) +
        dW * (w22 / (dW - a)) * ((w12 * w21 + a) / (a * w22)) = 0 := by
      field_simp [ha, hw22, hdwa]
      linear_combination a * hdW_eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [h1]
    · simp only [ctrnnJac2, Matrix.det_fin_two_of]
      have hdet_rew : (w11 * ((w12 * w21 + a) / (a * w11)) - 1) * (w22 * (w11 / (dW - a)) - 1) -
          w12 * (w11 / (dW - a)) * (w21 * ((w12 * w21 + a) / (a * w11))) =
          1 - w11 * ((w12 * w21 + a) / (a * w11)) - w22 * (w11 / (dW - a)) +
          dW * ((w12 * w21 + a) / (a * w11)) * (w11 / (dW - a)) := by
        rw [hdW_eq]; ring
      rw [hdet_rew]; exact h2
    · simp only [ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [h3]
    · simp only [ctrnnJac2, Matrix.det_fin_two_of]
      have hdet_rew : (w11 * (w22 / (dW - a)) - 1) * (w22 * ((w12 * w21 + a) / (a * w22)) - 1) -
          w12 * ((w12 * w21 + a) / (a * w22)) * (w21 * (w22 / (dW - a))) =
          1 - w11 * (w22 / (dW - a)) - w22 * ((w12 * w21 + a) / (a * w22)) +
          dW * (w22 / (dW - a)) * ((w12 * w21 + a) / (a * w22)) := by
        rw [hdW_eq]; ring
      rw [hdet_rew]; exact h4
  · set r30 := Real.sqrt 30
    have hr30_pos : 0 < r30 := Real.sqrt_pos.mpr (by norm_num)
    have hr30_sq : r30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
    have hr30_gt5 : 5 < r30 := by nlinarith
    have hr30_lt6 : r30 < 6 := by nlinarith
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [ctrnnJac2, Matrix.det_fin_two_of]
      nlinarith [hr30_sq]
    · simp only [ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro h0
      linarith
    · simp only [ctrnnJac2, Matrix.det_fin_two_of]
      nlinarith [hr30_sq]
    · simp only [ctrnnJac2, Matrix.det_fin_two_of]
      intro h0
      nlinarith [hr30_sq, hr30_pos]

private lemma w2_lyapunov_zero_of_quartic (s1 : ℝ) (hgt : 3 / 20 < s1) (hlt : s1 < 19 / 100)
    (hq : 90000 * s1 ^ 4 - 42000 * s1 ^ 3 + 6675 * s1 ^ 2 - 485 * s1 + 21 = 0) :
    w2LyapunovOppFactor s1 = 0 := by
  unfold w2LyapunovOppFactor
  have hrad_nn : 0 ≤ (1 - 4 * s1) * (20 * s1 - 3) := by nlinarith
  have hP_neg : 80 * (400 * s1 ^ 2 - 60 * s1 - 3) ≤ 0 := by nlinarith
  have hQ_pos : 0 ≤ 400 * (10 * s1 - 1) := by linarith
  have hsq_eq : (400 * (10 * s1 - 1) * Real.sqrt ((1 - 4 * s1) * (20 * s1 - 3))) ^ 2 =
      (-(80 * (400 * s1 ^ 2 - 60 * s1 - 3))) ^ 2 := by
    have h1 : (400 * (10 * s1 - 1) * Real.sqrt ((1 - 4 * s1) * (20 * s1 - 3))) ^ 2 =
        (400 * (10 * s1 - 1)) ^ 2 * Real.sqrt ((1 - 4 * s1) * (20 * s1 - 3)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hrad_nn]
    linear_combination -25600 * hq
  have hpos1 : 0 ≤ 400 * (10 * s1 - 1) * Real.sqrt ((1 - 4 * s1) * (20 * s1 - 3)) :=
    mul_nonneg hQ_pos (Real.sqrt_nonneg _)
  have hpos2 : 0 ≤ -(80 * (400 * s1 ^ 2 - 60 * s1 - 3)) := by linarith
  have heq_abs : 400 * (10 * s1 - 1) * Real.sqrt ((1 - 4 * s1) * (20 * s1 - 3)) =
      -(80 * (400 * s1 ^ 2 - 60 * s1 - 3)) := by nlinarith
  linarith

private lemma w2_hopf_det_pos (s1 : ℝ) (hgt : 3 / 20 < s1) (hlt : s1 < 19 / 100) :
    0 < (10 * s1 - 1) * (2 * (1 - 5 * s1) - 1) - -10 * (1 - 5 * s1) * (10 * s1) := by
  nlinarith

theorem solution_complex_hopf_norm_and_2neuron_bautin :
    StatementComplexHopfNormAnd2NeuronBautin := by
  refine ⟨?_, ?_, ?_⟩
  · intro n A ω₀ q p AC hω hAq hATp
    have hadj : p ⬝ᵥ (AC.mulVec q) = (AC.transpose.mulVec p) ⬝ᵥ q := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hL : p ⬝ᵥ (AC.mulVec q) = (Complex.I * (ω₀ : ℂ)) * (p ⬝ᵥ q) := by
      rw [hAq]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hR : (AC.transpose.mulVec p) ⬝ᵥ q = (-(Complex.I * (ω₀ : ℂ))) * (p ⬝ᵥ q) := by
      rw [hATp]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hpq0 : p ⬝ᵥ q = 0 := by
      have h2 : (2 * Complex.I * (ω₀ : ℂ)) * (p ⬝ᵥ q) = 0 := by
        linear_combination hL.symm.trans (hadj.trans hR)
      have hcoef : (2 * Complex.I * (ω₀ : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hω)
      exact (mul_eq_zero.mp h2).resolve_left hcoef
    refine ⟨hpq0, ?_⟩
    intro c hc hcne
    unfold hermitianInner
    have hstar_c : star c = (fun i => star (p i)) ⬝ᵥ q := by
      rw [hc]
      simp only [dotProduct, star_sum, star_mul', star_star]
    have hstar_ne : star c ≠ 0 := by
      intro h0
      exact hcne (by simpa using congrArg star h0)
    calc (fun i => star ((c⁻¹ • p) i)) ⬝ᵥ q
        = (star c)⁻¹ * ((fun i => star (p i)) ⬝ᵥ q) := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (star c)⁻¹ * star c := by rw [hstar_c]
      _ = 1 := inv_mul_cancel₀ hstar_ne
  · intro w11 w12 w21 w22 s1 s2 ω₀ A AC q p hω htr hdet
    have htr_eq : w11 * s1 + w22 * s2 - 2 = 0 := by
      simp [A, ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
      linarith
    have hdet_eq : (w11 * s1 - 1) * (w22 * s2 - 1) - w12 * s2 * (w21 * s1) = ω₀ ^ 2 := by
      simpa [A, ctrnnJac2, Matrix.det_fin_two_of] using hdet
    have hw11_eq : w11 * s1 - 1 = 1 - w22 * s2 := by linarith
    have hw1221 : w12 * w21 * s1 * s2 = -(1 - w22 * s2) ^ 2 - ω₀ ^ 2 := by
      linear_combination -hdet_eq + (w22 * s2 - 1) * hw11_eq
    have hw1221C : (w12 : ℂ) * (w21 : ℂ) * (s1 : ℂ) * (s2 : ℂ) =
        -(1 - (w22 : ℂ) * (s2 : ℂ)) ^ 2 - (ω₀ : ℂ) ^ 2 := by
      exact_mod_cast hw1221
    have hw11C : (w11 : ℂ) * (s1 : ℂ) - 1 = 1 - (w22 : ℂ) * (s2 : ℂ) := by
      exact_mod_cast hw11_eq
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [AC, A, q, ctrnnJac2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination (1 - (w22 : ℂ) * (s2 : ℂ) + Complex.I * (ω₀ : ℂ)) * hw11C +
          hw1221C - (ω₀ : ℂ) ^ 2 * hI2
      · simp [AC, A, q, ctrnnJac2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · ext i
      fin_cases i
      · simp [AC, A, p, ctrnnJac2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination (1 - (w22 : ℂ) * (s2 : ℂ) - Complex.I * (ω₀ : ℂ)) * hw11C +
          hw1221C - (ω₀ : ℂ) ^ 2 * hI2
      · simp [AC, A, p, ctrnnJac2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · simp [p, q, dotProduct, Fin.sum_univ_two]
      linear_combination hw1221C - (ω₀ : ℂ) ^ 2 * hI2
    · simp [p, q, dotProduct, Fin.sum_univ_two]
      linear_combination hw1221C + (ω₀ : ℂ) ^ 2 * hI2
    · intro h0
      have hre := congrArg Complex.re h0
      simp [p, q, dotProduct, Fin.sum_univ_two] at hre
      have hsq : ω₀ ^ 2 = 0 := by nlinarith [hw1221]
      exact hω (sq_eq_zero_iff.mp hsq)
  · set a := Real.sqrt 85
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
    have ha_sq : a ^ 2 = 85 := Real.sq_sqrt (by norm_num)
    have ha_gt : (921 / 100 : ℝ) < a := by nlinarith
    have ha_lt : a < (922 / 100 : ℝ) := by nlinarith
    have h4a_pos : 0 < 4 * a - 31 := by linarith
    set b := Real.sqrt (4 * a - 31)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr h4a_pos
    have hb_sq : b ^ 2 = 4 * a - 31 := Real.sq_sqrt (le_of_lt h4a_pos)
    have hb_gt : (241 / 100 : ℝ) < b := by nlinarith
    have hb_lt : b < (243 / 100 : ℝ) := by nlinarith
    have hs1_def : w2GHSigma1 = (a - b + 14) / 120 := rfl
    have hs2_def : w2GHSigma2Exact = (10 - a + b) / 24 := rfl
    have hs2p_def : w2GHSigma2PrintedL826 = (b - 10) / 24 := rfl
    have hs1_gt : (3 / 20 : ℝ) < w2GHSigma1 := by rw [hs1_def]; linarith
    have hs1_lt : w2GHSigma1 < (1 / 4 : ℝ) := by rw [hs1_def]; linarith
    have hs1_lt_bt : w2GHSigma1 < (19 / 100 : ℝ) := by rw [hs1_def]; linarith
    have hs2_eq : w2GHSigma2Exact = 1 - 5 * w2GHSigma1 := by rw [hs1_def, hs2_def]; ring
    have hs2_pos : 0 < w2GHSigma2Exact := by rw [hs2_def]; linarith
    have hs2_lt : w2GHSigma2Exact < (1 / 4 : ℝ) := by rw [hs2_def]; linarith
    have hquartic : 90000 * w2GHSigma1 ^ 4 - 42000 * w2GHSigma1 ^ 3 +
        6675 * w2GHSigma1 ^ 2 - 485 * w2GHSigma1 + 21 = 0 := by
      rw [hs1_def]
      set u := a - b
      have hu1 : u ^ 2 + 116 = (2 * u + 4) * a := by
        dsimp only [u]
        nlinarith [ha_sq, hb_sq]
      have hu2 : (u ^ 2 + 116) ^ 2 - 85 * (2 * u + 4) ^ 2 = 0 := by
        rw [hu1]
        linear_combination (2 * u + 4) ^ 2 * ha_sq
      have hscale : 90000 * ((u + 14) / 120) ^ 4 - 42000 * ((u + 14) / 120) ^ 3 +
          6675 * ((u + 14) / 120) ^ 2 - 485 * ((u + 14) / 120) + 21 =
          ((u ^ 2 + 116) ^ 2 - 85 * (2 * u + 4) ^ 2) / 2304 := by ring
      rw [show a - b + 14 = u + 14 by rfl, hscale, hu2]
      norm_num
    have hlyap : w2LyapunovOppFactor w2GHSigma1 = 0 :=
      w2_lyapunov_zero_of_quartic w2GHSigma1 hs1_gt hs1_lt_bt hquartic
    refine ⟨hs1_gt, hs1_lt, hs2_pos, hs2_lt, hs2_eq, ?_, ?_, hlyap, hquartic, ?_, ?_, ?_⟩
    · simp only [ctrnnJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs2_eq]; ring
    · simp only [ctrnnJac2, Matrix.det_fin_two_of]
      rw [hs2_eq]
      exact w2_hopf_det_pos w2GHSigma1 hs1_gt hs1_lt_bt
    · rw [hs2p_def]; linarith
    · rw [hs2p_def, hs2_def]; ring
    · intro hEq
      have hdiff : w2GHSigma2PrintedL826 - w2GHSigma2Exact = 0 := sub_eq_zero.mpr hEq
      rw [hs2p_def, hs2_def] at hdiff
      linarith

theorem solution_3neuron_bifurcations_and_errata :
    Statement3NeuronBifurcationsAndErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    simp [bialt2AI3, mu2Mat3, minor2, Matrix.det_fin_three, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three]
    ring
  · intro W s1 s2 s3
    refine ⟨?_, ?_⟩
    · simp [ctrnnJac3, minor2, Matrix.det_fin_three]
      ring
    · simp [printedH3L964, bialt2AI3, ctrnnJac3, Matrix.det_fin_three]
      ring
  · intro W s1 s2 s3 pp1 pp2 pp3
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
      · simp [ctrnnJac3, qVec3, minor2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.det_fin_three]
        ring
    · ext i
      fin_cases i <;>
      · simp [ctrnnJac3, pVec3, minor2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.det_fin_three]
        ring
    · simp [qVec3, pVec3, minor2, dotProduct, Fin.sum_univ_three]
      ring
    · simp [qVec3, pVec3, cuspB3Exact, minor2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.det_fin_three]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cuspB3Exact, matW3, minor2, Matrix.det_fin_three]
      norm_num
    · simp [cuspB3W3PrintedL1056]
      norm_num
    · simp [cuspB3PrintedL1029, matW3, minor2, Matrix.det_fin_three]
      norm_num
    · simp [cuspB3Exact, cuspB3W3PrintedL1056, matW3, minor2, Matrix.det_fin_three]
      norm_num
  · intro s1 r hr2 hga
    have hdet_eq : (ctrnnJac3 matW3 s1 ((w3BTAlpha s1 + r) / w3BTGamma s1)
        ((w3BTAlpha s1 - r) / w3BTGamma s1)).det = 0 := by
      simp [ctrnnJac3, matW3, Matrix.det_fin_three]
      field_simp [hga]
      unfold w3BTAlpha w3BTGamma
      have hr : r ^ 2 - (37 + 12 * s1 * (-76 + 3 * s1 * (231 + 13 * s1 * (105 * s1 - 71)))) = 0 :=
        sub_eq_zero.mpr hr2
      linear_combination (37 - 234 * s1) * hr
    have hmu2_eq : mu2Mat3 (ctrnnJac3 matW3 s1 ((w3BTAlpha s1 + r) / w3BTGamma s1)
        ((w3BTAlpha s1 - r) / w3BTGamma s1)) = 0 := by
      simp [mu2Mat3, minor2, ctrnnJac3, matW3]
      field_simp [hga]
      unfold w3BTAlpha w3BTGamma
      have hr : r ^ 2 - (37 + 12 * s1 * (-76 + 3 * s1 * (231 + 13 * s1 * (105 * s1 - 71)))) = 0 :=
        sub_eq_zero.mpr hr2
      linear_combination -37 * hr
    exact ⟨hdet_eq, hmu2_eq⟩
  · set r37 := Real.sqrt 37
    set r97 := Real.sqrt 97
    have hr37_sq : r37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
    have hr97_sq : r97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)
    have hr37_pos : 0 < r37 := Real.sqrt_pos.mpr (by norm_num)
    have hr97_pos : 0 < r97 := Real.sqrt_pos.mpr (by norm_num)
    have hr37_gt : (6 : ℝ) < r37 := by nlinarith
    have hr37_lt : r37 < (61 / 10 : ℝ) := by nlinarith
    have hr97_gt : (98 / 10 : ℝ) < r97 := by nlinarith
    have hr97_lt : r97 < (10 : ℝ) := by nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    unfold w3BTAlpha w3BTBeta
    have hroot : 111 * ((37 - r37) / 222) ^ 2 - 37 * ((37 - r37) / 222) + 3 = 0 := by
      nlinarith [hr37_sq]
    have hfac : (37 + 6 * ((37 - r37) / 222) * (234 * ((37 - r37) / 222) - 77)) ^ 2 -
        (37 + 12 * ((37 - r37) / 222) * (-76 + 3 * ((37 - r37) / 222) *
          (231 + 13 * ((37 - r37) / 222) * (105 * ((37 - r37) / 222) - 71)))) =
        12 * (111 * ((37 - r37) / 222) ^ 2 - 37 * ((37 - r37) / 222) + 3) *
          (1443 * ((37 - r37) / 222) ^ 2 - 468 * ((37 - r37) / 222) + 37) := by ring
    rw [hfac, hroot]
    ring
  · intro s1 eps av heps2 hav2 hden
    set s2 := (w3ZHAlpha s1 + w3ZHBetaCorr s1 av * eps) /
      (w3ZHGamma s1 + (37 - 234 * s1) * eps * av)
    set s3 := (1 - 2 * s1 + av * eps) / 4
    have hs2_sub : s2 = 1 / 2 - s1 - s3 := by
      dsimp only [s2, s3]
      rw [div_eq_iff hden]
      have hnum : 4 * (w3ZHAlpha s1 + w3ZHBetaCorr s1 av * eps) +
          (w3ZHGamma s1 + (37 - 234 * s1) * eps * av) * (2 * s1 + av * eps - 1) = 0 := by
        unfold w3ZHAlpha w3ZHBetaCorr w3ZHGamma
        linear_combination av ^ 2 * heps2 + (5 - 26 * s1) * hav2
      linarith [hnum]
    have htr : (ctrnnJac3 matW3 s1 s2 s3).trace = 0 := by
      simp [ctrnnJac3, matW3, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      linarith [hs2_sub]
    have hdet : (ctrnnJac3 matW3 s1 s2 s3).det = 0 := by
      rw [hs2_sub]
      simp [ctrnnJac3, matW3, Matrix.det_fin_three]
      dsimp only [s3]
      linear_combination (av ^ 2 / 16) * heps2 + ((5 - 26 * s1) / 16) * hav2
    exact ⟨htr, hdet⟩
  · refine ⟨?_, ?_⟩
    · unfold w3ZHBetaPrintedL1132 w3ZHBetaCorr
      norm_num
    · have hcos_le : Real.cos ((1 / 3 : ℝ) * Real.arctan (2 * Real.sqrt (33 / 37))) ≤ 1 :=
        Real.cos_le_one _
      have hr37_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
      have hr37_gt : (6 : ℝ) < Real.sqrt 37 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num)]
      have hdiv_le :
          Real.cos ((1 / 3 : ℝ) * Real.arctan (2 * Real.sqrt (33 / 37))) / (3 * Real.sqrt 37) ≤
          1 / (3 * Real.sqrt 37) :=
        div_le_div_of_nonneg_right hcos_le (by positivity)
      have hbound : 1 / (3 * Real.sqrt 37) < 5 / 26 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith

theorem solution_4neuron_quartic_and_hopf_hopf_erratum :
    Statement4NeuronQuarticAndHopfHopfErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z1 z2
    unfold disc2
    ring
  · intro z1 z2 z3
    unfold disc3
    ring
  · intro z1 z2 z3 z4
    unfold disc4 bialtDet4
    exact ⟨by ring, by ring⟩
  · intro ω₁ ω₂ α
    unfold bialtDet4 disc4 quarticP quarticD
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro ω₁ ω₂
    unfold quarticD
    refine ⟨by ring, ?_⟩
    intro hpos
    nlinarith [sq_nonneg (ω₁ ^ 2 - ω₂ ^ 2)]
  · intro τ μ₂ μ₃ d
    constructor
    · rintro ⟨ω₁, ω₂, hω₁, hω₂, hne, rfl, rfl, rfl, rfl⟩
      unfold quarticP quarticD
      refine ⟨rfl, rfl, by nlinarith, by positivity, ?_⟩
      have hsq_ne : ω₁ ^ 2 - ω₂ ^ 2 ≠ 0 := by
        intro h0
        have : (ω₁ - ω₂) * (ω₁ + ω₂) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with hsub | hadd
        · exact hne (sub_eq_zero.mp hsub)
        · linarith
      have hpos : 0 < (ω₁ ^ 2 - ω₂ ^ 2) ^ 2 := sq_pos_of_ne_zero hsq_ne
      nlinarith
    · rintro ⟨rfl, rfl, hP, hd, hD⟩
      unfold quarticP at hP
      unfold quarticD at hD
      have hμ₂ : 0 < μ₂ := by linarith
      have hdisc : 0 < μ₂ ^ 2 - 4 * d := by linarith
      set r := Real.sqrt (μ₂ ^ 2 - 4 * d)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
      have hr_sq : r ^ 2 = μ₂ ^ 2 - 4 * d := Real.sq_sqrt (le_of_lt hdisc)
      have hr_lt : r < μ₂ := by nlinarith
      set u₁ := (μ₂ + r) / 2
      set u₂ := (μ₂ - r) / 2
      have hu₁ : 0 < u₁ := by dsimp only [u₁]; linarith
      have hu₂ : 0 < u₂ := by dsimp only [u₂]; linarith
      refine ⟨Real.sqrt u₁, Real.sqrt u₂, Real.sqrt_pos.mpr hu₁, Real.sqrt_pos.mpr hu₂, ?_,
        rfl, ?_, rfl, ?_⟩
      · intro hEq
        have hsq := congrArg (fun v => v ^ 2) hEq
        rw [Real.sq_sqrt (le_of_lt hu₁), Real.sq_sqrt (le_of_lt hu₂)] at hsq
        dsimp only [u₁, u₂] at hsq
        linarith
      · rw [Real.sq_sqrt (le_of_lt hu₁), Real.sq_sqrt (le_of_lt hu₂)]
        dsimp only [u₁, u₂]
        ring
      · rw [Real.sq_sqrt (le_of_lt hu₁), Real.sq_sqrt (le_of_lt hu₂)]
        dsimp only [u₁, u₂]
        nlinarith [hr_sq]
  · intro a b ha hb
    have hD : quarticD 0 (2 * (b ^ 2 - a ^ 2)) 0 ((a ^ 2 + b ^ 2) ^ 2) = 256 * a ^ 2 * b ^ 2 := by
      unfold quarticD
      ring
    refine ⟨by unfold bialtDet4; ring, hD, ?_⟩
    rw [hD]
    positivity

end BioProblems.CTRNNGlobalCodim2Bifurcations
