import BioProblems.Statements.ResonateAndFireCenterBifurcation

/-!
# Proofs for Bifurcation of Spiking Oscillations from a Center in Resonate-and-Fire Neurons

Complete machine-checked Lean 4 proofs for Makarenkov, Bezaire, and Hasselmo (2025),
arXiv:2510.13156.
-/

namespace BioProblems.ResonateAndFireCenterBifurcation

private lemma omega_pos (p : RFParams) : 0 < omega p := by
  unfold omega
  apply Real.sqrt_pos.mpr
  linarith [p.hk_neg]

private lemma omega_sq (p : RFParams) : (omega p) ^ 2 = -p.k1 * p.k2 := by
  unfold omega
  exact Real.sq_sqrt (by linarith [p.hk_neg])

private lemma hasDerivAt_cos_mul (w s : ℝ) :
    HasDerivAt (fun t => Real.cos (w * t)) (-w * Real.sin (w * s)) s := by
  have h1 : HasDerivAt (fun t => w * t) w s := by
    simpa using (hasDerivAt_id s).const_mul w
  have h2 := h1.cos
  convert h2 using 1
  ring

private lemma hasDerivAt_sin_mul (w s : ℝ) :
    HasDerivAt (fun t => Real.sin (w * t)) (w * Real.cos (w * s)) s := by
  have h1 : HasDerivAt (fun t => w * t) w s := by
    simpa using (hasDerivAt_id s).const_mul w
  have h2 := h1.sin
  convert h2 using 1
  ring

private lemma deriv_cos_mul (w : ℝ) :
    deriv (fun t => Real.cos (w * t)) = fun s => -w * Real.sin (w * s) := by
  ext s
  exact (hasDerivAt_cos_mul w s).deriv

private lemma deriv_sin_mul (w : ℝ) :
    deriv (fun t => Real.sin (w * t)) = fun s => w * Real.cos (w * s) := by
  ext s
  exact (hasDerivAt_sin_mul w s).deriv

private lemma deriv2_cos_mul (w s : ℝ) :
    deriv (deriv (fun t => Real.cos (w * t))) s = -w ^ 2 * Real.cos (w * s) := by
  rw [deriv_cos_mul]
  have h := (hasDerivAt_sin_mul w s).const_mul (-w)
  convert h.deriv using 1
  ring

private lemma deriv2_sin_mul (w s : ℝ) :
    deriv (deriv (fun t => Real.sin (w * t))) s = -w ^ 2 * Real.sin (w * s) := by
  rw [deriv_sin_mul]
  have h := (hasDerivAt_cos_mul w s).const_mul w
  convert h.deriv using 1
  ring

theorem solution_fundamental_matrix_det_and_derivatives :
    StatementFundamentalMatrix := by
  intro p t
  have hwpos : 0 < omega p := omega_pos p
  have hwne : omega p ≠ 0 := ne_of_gt hwpos
  have hwsq : (omega p) ^ 2 = -p.k1 * p.k2 := omega_sq p
  have hdet : (omegaMat p t).det = 1 := by
    simp only [omegaMat, Matrix.det_fin_two_of]
    have hcs := Real.cos_sq_add_sin_sq (omega p * t)
    have h1 : Real.cos (omega p * t) * Real.cos (omega p * t) -
        (p.k1 / omega p) * Real.sin (omega p * t) * ((p.k2 / omega p) * Real.sin (omega p * t)) =
        Real.cos (omega p * t) ^ 2 + ((-p.k1 * p.k2) / (omega p) ^ 2) * Real.sin (omega p * t) ^ 2 := by
      ring
    rw [h1, ← hwsq, div_self (pow_ne_zero 2 hwne), one_mul]
    exact hcs
  have h0 : omegaMat p 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [omegaMat]
  have hd00 : deriv (fun s => omegaMat p s 0 0) 0 = 0 := by
    change deriv (fun s => Real.cos (omega p * s)) 0 = 0
    rw [deriv_cos_mul]; simp
  have hd01 : deriv (fun s => omegaMat p s 0 1) 0 = p.k1 := by
    change deriv (fun s => (p.k1 / omega p) * Real.sin (omega p * s)) 0 = p.k1
    have h := ((hasDerivAt_sin_mul (omega p) 0).const_mul (p.k1 / omega p)).deriv
    rw [h, mul_zero, Real.cos_zero, mul_one]
    field_simp [hwne]
  have hd10 : deriv (fun s => omegaMat p s 1 0) 0 = p.k2 := by
    change deriv (fun s => (p.k2 / omega p) * Real.sin (omega p * s)) 0 = p.k2
    have h := ((hasDerivAt_sin_mul (omega p) 0).const_mul (p.k2 / omega p)).deriv
    rw [h, mul_zero, Real.cos_zero, mul_one]
    field_simp [hwne]
  have hd11 : deriv (fun s => omegaMat p s 1 1) 0 = 0 := by
    change deriv (fun s => Real.cos (omega p * s)) 0 = 0
    rw [deriv_cos_mul]; simp
  have hT0 : omega p * (2 * Real.pi / omega p) = 2 * Real.pi := by
    field_simp [hwne]
  have hdd00 : deriv (deriv (fun s => omegaMat p s 0 0)) (2 * Real.pi / omega p) = -(omega p) ^ 2 := by
    change deriv (deriv (fun s => Real.cos (omega p * s))) (2 * Real.pi / omega p) = -(omega p) ^ 2
    rw [deriv2_cos_mul, hT0, Real.cos_two_pi, mul_one]
  have hdd01 : deriv (deriv (fun s => omegaMat p s 0 1)) (2 * Real.pi / omega p) = 0 := by
    change deriv (deriv (fun s => (p.k1 / omega p) * Real.sin (omega p * s))) (2 * Real.pi / omega p) = 0
    have h1 : deriv (fun s => (p.k1 / omega p) * Real.sin (omega p * s)) =
        fun s => (p.k1 / omega p) * (omega p * Real.cos (omega p * s)) := by
      ext s
      exact ((hasDerivAt_sin_mul (omega p) s).const_mul (p.k1 / omega p)).deriv
    rw [h1]
    have h2 : HasDerivAt (fun s => (p.k1 / omega p) * (omega p * Real.cos (omega p * s)))
        ((p.k1 / omega p) * (omega p * (-omega p * Real.sin (omega p * (2 * Real.pi / omega p)))))
        (2 * Real.pi / omega p) :=
      ((hasDerivAt_cos_mul (omega p) (2 * Real.pi / omega p)).const_mul (omega p)).const_mul (p.k1 / omega p)
    rw [h2.deriv, hT0, Real.sin_two_pi]
    ring
  have hdd10 : deriv (deriv (fun s => omegaMat p s 1 0)) (2 * Real.pi / omega p) = 0 := by
    change deriv (deriv (fun s => (p.k2 / omega p) * Real.sin (omega p * s))) (2 * Real.pi / omega p) = 0
    have h1 : deriv (fun s => (p.k2 / omega p) * Real.sin (omega p * s)) =
        fun s => (p.k2 / omega p) * (omega p * Real.cos (omega p * s)) := by
      ext s
      exact ((hasDerivAt_sin_mul (omega p) s).const_mul (p.k2 / omega p)).deriv
    rw [h1]
    have h2 : HasDerivAt (fun s => (p.k2 / omega p) * (omega p * Real.cos (omega p * s)))
        ((p.k2 / omega p) * (omega p * (-omega p * Real.sin (omega p * (2 * Real.pi / omega p)))))
        (2 * Real.pi / omega p) :=
      ((hasDerivAt_cos_mul (omega p) (2 * Real.pi / omega p)).const_mul (omega p)).const_mul (p.k2 / omega p)
    rw [h2.deriv, hT0, Real.sin_two_pi]
    ring
  have hdd11 : deriv (deriv (fun s => omegaMat p s 1 1)) (2 * Real.pi / omega p) = -(omega p) ^ 2 := by
    change deriv (deriv (fun s => Real.cos (omega p * s))) (2 * Real.pi / omega p) = -(omega p) ^ 2
    rw [deriv2_cos_mul, hT0, Real.cos_two_pi, mul_one]
  exact ⟨hwpos, hdet, h0, ⟨hd00, hd01, hd10, hd11⟩, ⟨hdd00, hdd01, hdd10, hdd11⟩⟩

theorem solution_theorem_neuronthm_floquet_stability :
    StatementFloquetStability := by
  constructor
  · intro a0 b0 hbar ha0 hhbar hb0
    unfold floquetMultiplier
    have ha0sq : 0 < a0 ^ 2 := sq_pos_of_ne_zero ha0
    have hhbarsq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar
    have hba : b0 / a0 ^ 2 < 0 := div_neg_of_neg_of_pos hb0 ha0sq
    have hden : 0 < hbar ^ 2 - b0 / a0 ^ 2 := by linarith
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ hden]; linarith
    · rw [div_lt_iff₀ hden]; linarith
  · intro a0 b0 hbar ha0 hhbar hb0 hne
    unfold floquetMultiplier
    have ha0sq : 0 < a0 ^ 2 := sq_pos_of_ne_zero ha0
    have hhbarsq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar
    have hba : 0 < b0 / a0 ^ 2 := div_pos hb0 ha0sq
    have hden_ne : hbar ^ 2 - b0 / a0 ^ 2 ≠ 0 := sub_ne_zero.mpr hne
    rw [abs_div, one_lt_div (abs_pos.mpr hden_ne)]
    rcases lt_or_gt_of_ne hden_ne with hneg | hpos
    · rw [abs_of_neg hneg, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos hpos, abs_of_pos (by linarith)]; linarith

theorem solution_poincare_discriminant_identity :
    StatementPoincareDiscriminant := by
  intro a0 b0 hbar ha0 hhbar hb0
  have ha0sq : 0 < a0 ^ 2 := sq_pos_of_ne_zero ha0
  have hhbarsq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar
  have hba : b0 / a0 ^ 2 < 0 := div_neg_of_neg_of_pos hb0 ha0sq
  have hden : hbar ^ 2 - b0 / a0 ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hrho_add_eq : floquetMultiplier a0 b0 hbar + 1 =
      2 * hbar ^ 2 / (hbar ^ 2 - b0 / a0 ^ 2) := by
    unfold floquetMultiplier
    rw [div_add_one hden]
    ring
  have hrho_sub_eq : floquetMultiplier a0 b0 hbar - 1 =
      2 * (b0 / a0 ^ 2) / (hbar ^ 2 - b0 / a0 ^ 2) := by
    unfold floquetMultiplier
    rw [div_sub_one hden]
    ring
  have hrho_add : floquetMultiplier a0 b0 hbar + 1 ≠ 0 := by
    rw [hrho_add_eq]
    exact div_ne_zero (by positivity) hden
  refine ⟨?_, ?_, hrho_add, ?_⟩
  · ring
  · exact sq_pos_of_ne_zero hden
  · rw [hrho_sub_eq, hrho_add_eq]
    have hden2 : a0 ^ 2 * hbar ^ 2 - b0 ≠ 0 := ne_of_gt (by nlinarith)
    field_simp [hden, hden2, ha0, hhbar]

theorem solution_single_impact_condition_and_witness :
    StatementSingleImpactCondition := by
  constructor
  · intro a0 b0 hbar ha0 hhbar
    unfold singleImpactExpr
    have ha0sq : 0 < a0 ^ 2 := sq_pos_of_ne_zero ha0
    have h2h : 0 < 2 * hbar := by linarith
    rw [div_lt_iff₀ h2h, zero_mul]
    have hrew : 3 * hbar ^ 2 + b0 / a0 ^ 2 = (3 * a0 ^ 2 * hbar ^ 2 + b0) / a0 ^ 2 := by
      field_simp [ha0]
    rw [hrew, div_lt_iff₀ ha0sq, zero_mul]
  · unfold floquetMultiplier singleImpactExpr
    norm_num

theorem solution_published_erratum_omega_second_derivative :
    StatementPublishedErratumL972 := by
  intro p hne1
  have hpos : 0 < omega p := omega_pos p
  have hdd := (solution_fundamental_matrix_det_and_derivatives p 0).2.2.2.2.2.2.2
  refine ⟨hdd, ?_, ?_⟩
  · rw [hdd]; ring
  · intro heq
    rw [hdd] at heq
    have hfac : omega p * (omega p - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hw0 | hw1
    · linarith
    · exact hne1 (by linarith)

end BioProblems.ResonateAndFireCenterBifurcation
