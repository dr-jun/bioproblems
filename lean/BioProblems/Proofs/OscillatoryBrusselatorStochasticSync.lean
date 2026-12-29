import BioProblems.Statements.OscillatoryBrusselatorStochasticSync

/-!
# Proofs for Stability and Synchronisation in Modelling an Oscillatory Stochastic Reaction Network

Complete machine-checked Lean 4 proofs for Truman-Williams (2024),
arXiv:2412.17093.
-/

namespace BioProblems.OscillatoryBrusselatorStochasticSync

theorem solution_brusselator_equilibrium_and_hopf_bifurcation :
    StatementBrusselatorHopfEquilibrium := by
  intro a b x1 x2 ha hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx1
    unfold brussRhs1 brussRhs2
    constructor
    · rintro ⟨h1, h2⟩
      have hx1_eq : x1 = a := by linarith
      refine ⟨hx1_eq, ?_⟩
      rw [hx1_eq] at h2
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hmul : a * (b - a * x2) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 ha_ne
      · exact (eq_div_iff ha_ne).mpr (by linarith)
    · rintro ⟨hx1_eq, hx2_eq⟩
      rw [hx1_eq, hx2_eq]
      have ha_ne : a ≠ 0 := ne_of_gt ha
      constructor <;> (field_simp [ha_ne]; ring)
  · unfold brussEqJac
    simp only [Matrix.det_fin_two_of]
    ring
  · unfold brussEqJac
    simp only [Matrix.det_fin_two_of]
    have : (b - 1) * -(a ^ 2) - a ^ 2 * -b = a ^ 2 := by ring
    rw [this]
    positivity
  · unfold brussEqJac
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · unfold brussEqJac
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> intro h <;> linarith

theorem solution_brusselator_cle_diffusion_covariance :
    StatementCLEDiffusionCovariance := by
  intro tau Omega a b x1 x2 htau hOmega ha hb hx1 hx2
  have hr_pos : 0 < tau / Omega := div_pos htau hOmega
  have hs_sq : Real.sqrt (tau / Omega) ^ 2 = tau / Omega := Real.sq_sqrt (le_of_lt hr_pos)
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hx1_sq : Real.sqrt x1 ^ 2 = x1 := Real.sq_sqrt (le_of_lt hx1)
  have hbx1_sq : Real.sqrt (b * x1) ^ 2 = b * x1 := Real.sq_sqrt (by positivity)
  have hx2_sq : Real.sqrt x2 ^ 2 = x2 := Real.sq_sqrt hx2
  have hmat : brussNoiseMat tau Omega a b x1 x2 *
      (brussNoiseMat tau Omega a b x1 x2).transpose =
      brussDiffMat tau Omega a b x1 x2 := by
    have hval3 : (3 : Fin 4).val = 3 := rfl
    ext i j
    fin_cases i <;> fin_cases j
    · change (brussNoiseMat tau Omega a b x1 x2 *
        (brussNoiseMat tau Omega a b x1 x2).transpose) 0 0 =
        brussDiffMat tau Omega a b x1 x2 0 0
      simp only [brussNoiseMat, brussDiffMat, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
        Matrix.cons_val_zero]
      calc _ = Real.sqrt (tau / Omega) ^ 2 *
            (Real.sqrt a ^ 2 + Real.sqrt x1 ^ 2 + Real.sqrt (b * x1) ^ 2 +
              x1 ^ 2 * Real.sqrt x2 ^ 2) := by ring
        _ = (tau / Omega) * (a + x1 + b * x1 + x1 ^ 2 * x2) := by
            rw [hs_sq, ha_sq, hx1_sq, hbx1_sq, hx2_sq]
        _ = _ := by ring
    · change (brussNoiseMat tau Omega a b x1 x2 *
        (brussNoiseMat tau Omega a b x1 x2).transpose) 0 1 =
        brussDiffMat tau Omega a b x1 x2 0 1
      simp only [brussNoiseMat, brussDiffMat, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc _ = -(Real.sqrt (tau / Omega) ^ 2 *
            (Real.sqrt (b * x1) ^ 2 + x1 ^ 2 * Real.sqrt x2 ^ 2)) := by ring
        _ = -((tau / Omega) * (b * x1 + x1 ^ 2 * x2)) := by
            rw [hs_sq, hbx1_sq, hx2_sq]
        _ = _ := by ring
    · change (brussNoiseMat tau Omega a b x1 x2 *
        (brussNoiseMat tau Omega a b x1 x2).transpose) 1 0 =
        brussDiffMat tau Omega a b x1 x2 1 0
      simp only [brussNoiseMat, brussDiffMat, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc _ = -(Real.sqrt (tau / Omega) ^ 2 *
            (Real.sqrt (b * x1) ^ 2 + x1 ^ 2 * Real.sqrt x2 ^ 2)) := by ring
        _ = -((tau / Omega) * (b * x1 + x1 ^ 2 * x2)) := by
            rw [hs_sq, hbx1_sq, hx2_sq]
        _ = _ := by ring
    · change (brussNoiseMat tau Omega a b x1 x2 *
        (brussNoiseMat tau Omega a b x1 x2).transpose) 1 1 =
        brussDiffMat tau Omega a b x1 x2 1 1
      simp only [brussNoiseMat, brussDiffMat, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hval3,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc _ = Real.sqrt (tau / Omega) ^ 2 *
            (Real.sqrt (b * x1) ^ 2 + x1 ^ 2 * Real.sqrt x2 ^ 2) := by ring
        _ = (tau / Omega) * (b * x1 + x1 ^ 2 * x2) := by
            rw [hs_sq, hbx1_sq, hx2_sq]
        _ = _ := by ring
  have hdet : (brussDiffMat tau Omega a b x1 x2).det =
      (tau / Omega) ^ 2 * (a + x1) * (b * x1 + x1 ^ 2 * x2) := by
    unfold brussDiffMat
    simp only [Matrix.det_fin_two_of]
    ring
  refine ⟨hmat, hdet, ?_, ?_⟩
  · rw [hdet]
    have h1 : 0 < a + x1 := by linarith
    have h2 : 0 < b * x1 + x1 ^ 2 * x2 := by
      have : 0 < b * x1 := mul_pos hb hx1
      have : 0 ≤ x1 ^ 2 * x2 := by positivity
      linarith
    positivity
  · unfold brussDiffMat
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum_pos : 0 < a + (1 + b) * x1 + x1 ^ 2 * x2 + (b * x1 + x1 ^ 2 * x2) := by
      have : 0 ≤ x1 ^ 2 * x2 := by positivity
      nlinarith
    nlinarith

theorem solution_euler_maruyama_fixed_point_and_step_jacobian :
    StatementEulerMaruyamaFixedPoint := by
  intro a b tau ha
  have ha_ne : a ≠ 0 := ne_of_gt ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eulerStep1 brussRhs1
    field_simp [ha_ne]; ring
  · unfold eulerStep2 brussRhs2
    field_simp [ha_ne]; ring
  · unfold brussEqJac
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte]
    ring
  · unfold brussEqJac
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    ring

theorem solution_rds_absorption_cocycle_and_cemetery :
    StatementAbsorbingRDSCocycle := by
  intro Omega X M theta f w x m n
  constructor
  · intro hout
    induction n with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      dsimp only [rdsFlow]
      rw [ih]
      exact if_neg hout
  · induction n with
    | zero => simp [rdsFlow]
    | succ k ih =>
      have hiter : theta^[m + k] w = theta^[k] (theta^[m] w) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
      rw [← Nat.add_assoc]
      dsimp only [rdsFlow]
      rw [ih, hiter]

theorem solution_lna_two_parameter_flow_and_noise_independence :
    StatementLNAFlowAndNoiseIndependence := by
  intro d z C eta1 eta2 s u t x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hC heta
    ext i
    unfold lnaFlow
    rw [hC, heta, Matrix.one_mulVec]
    simp
  · intro hC heta
    ext i
    unfold lnaFlow
    have hdiff : (fun j => z u j + (C s u).mulVec (fun k => x k - z s k) j + eta1 s u j - z u j) =
        (C s u).mulVec (fun k => x k - z s k) + eta1 s u := by
      ext j; simp only [Pi.add_apply]; ring
    rw [hdiff, Matrix.mulVec_add, Matrix.mulVec_mulVec, hC, Pi.add_apply, heta i]
    ring
  · intro i
    unfold lnaFlow
    have hsub : (C s t).mulVec (fun j => x j - z s j) i -
        (C s t).mulVec (fun j => y j - z s j) i =
        (C s t).mulVec (fun j => x j - y j) i := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      congr 1
      ext j
      simp [Pi.sub_apply]
    linarith
  · intro i
    unfold lnaFlow
    ring

end BioProblems.OscillatoryBrusselatorStochasticSync
