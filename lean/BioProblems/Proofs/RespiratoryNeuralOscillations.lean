import BioProblems.Statements.RespiratoryNeuralOscillations

/-!
# Formal Proofs for Interacting Oscillations in Neural Control of Breathing

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
J. E. Rubin, B. J. Bacak, Y. I. Molkov, N. A. Shevtsova, J. C. Smith & I. A. Rybak (2011),
*Interacting oscillations in neural control of breathing: modeling and qualitative analysis*,
*Journal of Computational Neuroscience* 30(3):607-632, PMC3648224, PMID:20927576,
DOI:10.1007/s10827-010-0281-0:

1. `solution_gating_kinetics_and_box_invariance`
2. `solution_adaptive_neurons_monotone_nullclines_and_escape_release`
3. `solution_inap_nullcline_geometry_and_cubic_knees`
4. `solution_normocapnic_silencing_and_hypercapnic_recruitment`
5. `solution_pontine_suppression_hypoxia_and_half_center_switching`
6. `solution_opioid_quantal_slowing_and_2d_jacobian_stability`
7. `solution_published_errata_audit`
-/

namespace BioProblems.RespiratoryNeuralOscillations

noncomputable section

/-! ### Private Helper Lemmas: Boltzmann Sigmoids, Cosh, Output Nonlinearity & Exp Bounds -/

private lemma lt_inv_of_mul_lt {a b : ℝ} (hb : 0 < b) (h : a * b < 1) : a < b⁻¹ := by
  rw [inv_eq_one_div, lt_div_iff₀ hb]
  exact h

private lemma inv_lt_of_one_lt_mul {a b : ℝ} (hb : 0 < b) (h : 1 < a * b) : b⁻¹ < a := by
  rw [inv_eq_one_div, div_lt_iff₀ hb]
  exact h

private lemma cosh_ge_one (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hp : 0 < Real.exp x := Real.exp_pos x
  have h1 : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have hmul : (Real.exp x + (Real.exp x)⁻¹) * Real.exp x = (Real.exp x) ^ 2 + 1 := by
    calc (Real.exp x + (Real.exp x)⁻¹) * Real.exp x
        = (Real.exp x) ^ 2 + (Real.exp x)⁻¹ * Real.exp x := by ring
      _ = (Real.exp x) ^ 2 + 1 := by rw [inv_mul_cancel₀ hp.ne']
  have hge : 2 * Real.exp x ≤ (Real.exp x + (Real.exp x)⁻¹) * Real.exp x := by nlinarith
  have h2 : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by nlinarith
  linarith

private lemma cosh_pos (x : ℝ) : 0 < Real.cosh x := by
  linarith [cosh_ge_one x]

private lemma boltzmann_pos (Vhalf k V : ℝ) : 0 < boltzmann Vhalf k V := by
  unfold boltzmann
  have h : 0 < 1 + Real.exp ((V - Vhalf) / k) := by linarith [Real.exp_pos ((V - Vhalf) / k)]
  exact inv_pos.mpr h

private lemma boltzmann_lt_one (Vhalf k V : ℝ) : boltzmann Vhalf k V < 1 := by
  unfold boltzmann
  have h : 1 < 1 + Real.exp ((V - Vhalf) / k) := by linarith [Real.exp_pos ((V - Vhalf) / k)]
  exact inv_lt_one_of_one_lt₀ h

private lemma boltzmann_at_half (Vhalf k : ℝ) : boltzmann Vhalf k Vhalf = 1 / 2 := by
  unfold boltzmann
  simp [sub_self, zero_div, Real.exp_zero]
  norm_num

private lemma boltzmann_strictMono_of_neg {Vhalf k : ℝ} (hk : k < 0) :
    StrictMono (boltzmann Vhalf k) := by
  intro u v huv
  unfold boltzmann
  have hkinv : k⁻¹ < 0 := inv_lt_zero.mpr hk
  have h1 : (v - Vhalf) / k < (u - Vhalf) / k := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nlinarith
  have h2 : Real.exp ((v - Vhalf) / k) < Real.exp ((u - Vhalf) / k) := Real.exp_lt_exp.mpr h1
  have hp : 0 < 1 + Real.exp ((v - Vhalf) / k) := by linarith [Real.exp_pos ((v - Vhalf) / k)]
  exact inv_strictAnti₀ hp (by linarith)

private lemma boltzmann_strictAnti_of_pos {Vhalf k : ℝ} (hk : 0 < k) :
    StrictAnti (boltzmann Vhalf k) := by
  intro u v huv
  unfold boltzmann
  have h1 : (u - Vhalf) / k < (v - Vhalf) / k := div_lt_div_of_pos_right (by linarith) hk
  have h2 : Real.exp ((u - Vhalf) / k) < Real.exp ((v - Vhalf) / k) := Real.exp_lt_exp.mpr h1
  have hp : 0 < 1 + Real.exp ((u - Vhalf) / k) := by linarith [Real.exp_pos ((u - Vhalf) / k)]
  exact inv_strictAnti₀ hp (by linarith)

private lemma hasDerivAt_boltzmann (Vhalf k V : ℝ) (hk : k ≠ 0) :
    HasDerivAt (boltzmann Vhalf k)
      (-(1 / k) * boltzmann Vhalf k V * (1 - boltzmann Vhalf k V)) V := by
  have hlin : HasDerivAt (fun x : ℝ => (x - Vhalf) / k) (1 / k) V := by
    have h1 : HasDerivAt (fun x : ℝ => x - Vhalf) 1 V := (hasDerivAt_id V).sub_const Vhalf
    exact h1.div_const k
  have hexp : HasDerivAt (fun x : ℝ => Real.exp ((x - Vhalf) / k))
      (Real.exp ((V - Vhalf) / k) * (1 / k)) V := hlin.exp
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp ((x - Vhalf) / k))
      (Real.exp ((V - Vhalf) / k) * (1 / k)) V := hexp.const_add 1
  have hpos : 1 + Real.exp ((V - Vhalf) / k) ≠ 0 := by
    linarith [Real.exp_pos ((V - Vhalf) / k)]
  have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp ((x - Vhalf) / k))⁻¹)
      (-(Real.exp ((V - Vhalf) / k) * (1 / k)) / (1 + Real.exp ((V - Vhalf) / k)) ^ 2) V :=
    hden.inv hpos
  have heq : -(Real.exp ((V - Vhalf) / k) * (1 / k)) / (1 + Real.exp ((V - Vhalf) / k)) ^ 2 =
      -(1 / k) * boltzmann Vhalf k V * (1 - boltzmann Vhalf k V) := by
    unfold boltzmann
    field_simp [hpos, hk]
    ring
  rw [heq] at hinv
  exact hinv

private lemma continuous_boltzmann (Vhalf k : ℝ) : Continuous (boltzmann Vhalf k) := by
  unfold boltzmann
  refine Continuous.inv₀ ?_ (fun x => by linarith [Real.exp_pos ((x - Vhalf) / k)])
  exact continuous_const.add (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const k))

private lemma cosh_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hsum : 0 < a + b := by linarith
  have h2 : 1 < Real.exp (a + b) := Real.one_lt_exp_iff.mpr hsum
  have heq : Real.exp (-a) - Real.exp (-b) =
      (Real.exp b - Real.exp a) / Real.exp (a + b) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg]
    have ha' := (Real.exp_pos a).ne'
    have hb' := (Real.exp_pos b).ne'
    field_simp [ha', hb']
  have hdiff : 0 < Real.exp b - Real.exp a := by linarith [Real.exp_lt_exp.mpr hab]
  have hpos : 0 < Real.exp (a + b) := Real.exp_pos (a + b)
  have hlt : (Real.exp b - Real.exp a) / Real.exp (a + b) < Real.exp b - Real.exp a := by
    rw [div_lt_iff₀ hpos]
    nlinarith
  linarith

private lemma outputF_nonneg {Vmin Vmax : ℝ} (h : Vmin < Vmax) (V : ℝ) :
    0 ≤ outputF Vmin Vmax V := by
  unfold outputF
  split_ifs with h1 h2
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num

private lemma outputF_le_one {Vmin Vmax : ℝ} (h : Vmin < Vmax) (V : ℝ) :
    outputF Vmin Vmax V ≤ 1 := by
  unfold outputF
  split_ifs with h1 h2
  · norm_num
  · rw [div_le_one (by linarith)]; linarith
  · exact le_rfl

private lemma outputF_mono {Vmin Vmax : ℝ} (h : Vmin < Vmax) :
    Monotone (outputF Vmin Vmax) := by
  intro u v huv
  unfold outputF
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num
  · linarith
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith
  · linarith
  · linarith
  · exact le_rfl

private lemma outputF_lipschitz {Vmin Vmax : ℝ} (h : Vmin < Vmax) (u v : ℝ) :
    |outputF Vmin Vmax u - outputF Vmin Vmax v| ≤ |u - v| / (Vmax - Vmin) := by
  have hpos : 0 < Vmax - Vmin := by linarith
  have haux : ∀ x y : ℝ, x ≤ y →
      outputF Vmin Vmax y - outputF Vmin Vmax x ≤ (y - x) / (Vmax - Vmin) := by
    intro x y hxy
    unfold outputF
    by_cases hy1 : y < Vmin
    · have hx1 : x < Vmin := lt_of_le_of_lt hxy hy1
      rw [if_pos hy1, if_pos hx1, sub_self]
      exact div_nonneg (by linarith) hpos.le
    · rw [if_neg hy1]
      by_cases hy2 : y < Vmax
      · rw [if_pos hy2]
        by_cases hx1 : x < Vmin
        · rw [if_pos hx1, sub_zero]
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
        · have hx2 : x < Vmax := lt_of_le_of_lt hxy hy2
          rw [if_neg hx1, if_pos hx2, ← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
      · rw [if_neg hy2]
        by_cases hx1 : x < Vmin
        · rw [if_pos hx1, sub_zero, le_div_iff₀ hpos]; linarith
        · rw [if_neg hx1]
          by_cases hx2 : x < Vmax
          · rw [if_pos hx2]
            have h1 : 1 - (x - Vmin) / (Vmax - Vmin) = (Vmax - x) / (Vmax - Vmin) := by
              field_simp [hpos.ne']; ring
            rw [h1]
            exact div_le_div_of_nonneg_right (by linarith) hpos.le
          · rw [if_neg hx2, sub_self]
            exact div_nonneg (by linarith) hpos.le
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (outputF_mono h huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact haux u v huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (outputF_mono h hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact haux v u hvu

private lemma inhInput_nonneg (P : RespParams) (V : Fin 5 → ℝ) (i : Fin 5) :
    0 ≤ inhInput P V i := by
  unfold inhInput
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (P.hb_nonneg j i) (outputF_nonneg P.hVmin_lt_Vmax (V j))

private lemma excConductance_nonneg (P : RespParams) (V : Fin 5 → ℝ) (i : Fin 5) :
    0 ≤ excConductance P V i := by
  unfold excConductance
  fin_cases i
  · exact mul_nonneg P.hgSynEPre (by
      have hf := outputF_nonneg P.hVmin_lt_Vmax (V 4)
      have h1 := mul_nonneg P.ha51 hf
      have h2 := mul_nonneg (P.hc1_nonneg 0) P.hd1
      have h3 := mul_nonneg (P.hc2_nonneg 0) P.hd2
      linarith)
  · exact mul_nonneg P.hgSynEPre (by
      have hf := outputF_nonneg P.hVmin_lt_Vmax (V 0)
      have h1 := mul_nonneg P.ha12 hf
      have h2 := mul_nonneg (P.hc1_nonneg 1) P.hd1
      have h3 := mul_nonneg (P.hc2_nonneg 1) P.hd2
      linarith)
  · exact mul_nonneg P.hgSynE (add_nonneg (mul_nonneg (P.hc1_nonneg 2) P.hd1)
      (mul_nonneg (P.hc2_nonneg 2) P.hd2))
  · exact mul_nonneg P.hgSynE (add_nonneg (mul_nonneg (P.hc1_nonneg 3) P.hd1)
      (mul_nonneg (P.hc2_nonneg 3) P.hd2))
  · exact mul_nonneg P.hgSynE (mul_nonneg P.hc35 P.hd3)

private lemma EL_bounds (P : RespParams) (i : Fin 5) :
    P.ESynI < P.EL i ∧ P.EL i < P.ESynE := by
  unfold RespParams.EL
  split_ifs
  · exact ⟨P.hESynI_lt_EL5, by linarith [P.hEL5_le_ELcore, P.hELcore_lt_Vmin, P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]⟩
  · exact ⟨by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore], by linarith [P.hELcore_lt_Vmin, P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]⟩

/-- Quantitative exponential bounds derived strictly from Mathlib's `exp_one_gt_d9`/`exp_one_lt_d9`. -/
private lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2719 / 1000 := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

private lemma exp_half_bounds : (164 / 100 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 165 / 100 := by
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have ⟨hl, hu⟩ := exp_one_bounds
  constructor <;> nlinarith

private lemma exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  have h := Real.exp_nat_mul 1 n
  rw [mul_one] at h
  exact h

private lemma exp_neg_nat_eq_inv_pow (n : ℕ) : Real.exp (-(n : ℝ)) = ((Real.exp 1) ^ n)⁻¹ := by
  rw [Real.exp_neg, exp_nat_eq_pow]

/-! ### Theorem 1: Boltzmann Gating Kinetics, Output Nonlinearity & 10D Box Invariance -/

/-- **Suite 1 (Eqs. 1-18)**: Exact bounds, monotonicity, logistic derivatives, bell-shaped
    inactivation time constant `tau_hNaP(V)`, Lipschitz output function `f(V)`, and strict
    Nagumo inward boundary vector field on the 10D physiological box `InTightPhysBox`. -/
theorem solution_gating_kinetics_and_box_invariance (P : RespParams) :
    -- (a) Persistent sodium activation m_NaP (Eq. 15)
    (∀ V, 0 < mNaP P V ∧ mNaP P V < 1) ∧
    mNaP P P.VmNaP = 1 / 2 ∧
    StrictMono (mNaP P) ∧
    (∀ V, HasDerivAt (mNaP P) (-(1 / P.kmNaP) * mNaP P V * (1 - mNaP P V)) V) ∧
    -- (b) Persistent sodium inactivation h_{inf NaP} (Eq. 16)
    (∀ V, 0 < hInfNaP P V ∧ hInfNaP P V < 1) ∧
    hInfNaP P P.VhNaP = 1 / 2 ∧
    StrictAnti (hInfNaP P) ∧
    (∀ V, HasDerivAt (hInfNaP P) (-(1 / P.khNaP) * hInfNaP P V * (1 - hInfNaP P V)) V) ∧
    -- (c) Delayed rectifier potassium activation m_K (Eq. 18)
    (∀ V, 0 < mK P V ∧ mK P V < 1) ∧
    mK P P.VmK = 1 / 2 ∧
    StrictMono (mK P) ∧
    -- (d) Bell-shaped inactivation time constant tau_hNaP (Eq. 17)
    (∀ V, 0 < tauHNaP P V ∧ tauHNaP P V ≤ P.tauhMax) ∧
    tauHNaP P P.VtauhNaP = P.tauhMax ∧
    (∀ δ, tauHNaP P (P.VtauhNaP + δ) = tauHNaP P (P.VtauhNaP - δ)) ∧
    (∀ u v, |u - P.VtauhNaP| < |v - P.VtauhNaP| → tauHNaP P v < tauHNaP P u) ∧
    -- (e) Piecewise-linear output f(V) (Eq. 12)
    (∀ V, 0 ≤ outputF P.Vmin P.Vmax V ∧ outputF P.Vmin P.Vmax V ≤ 1) ∧
    Monotone (outputF P.Vmin P.Vmax) ∧
    (∀ u v, |outputF P.Vmin P.Vmax u - outputF P.Vmin P.Vmax v| ≤ |u - v| / (P.Vmax - P.Vmin)) ∧
    outputF P.Vmin P.Vmax P.Vmin = 0 ∧
    outputF P.Vmin P.Vmax ((P.Vmin + P.Vmax) / 2) = 1 / 2 ∧
    outputF P.Vmin P.Vmax P.Vmax = 1 ∧
    -- (f) Full 10D Nagumo inward boundary vector field on InTightPhysBox
    (∀ s : RespState, InTightPhysBox P s →
      (∀ i : Fin 5, s.V i = P.EK → 0 < dV_dt P s i) ∧
      (s.V 0 = P.ENa → dV_dt P s 0 < 0) ∧
      (s.V 4 = P.ENa → dV_dt P s 4 < 0) ∧
      (s.V 1 = P.ESynE → dV_dt P s 1 < 0) ∧
      (s.V 2 = P.ESynE → dV_dt P s 2 < 0) ∧
      (s.V 3 = P.ESynE → dV_dt P s 3 < 0) ∧
      (s.h1 = 0 → 0 < dh1_dt P s) ∧ (s.h1 = 1 → dh1_dt P s < 0) ∧
      (s.h5 = 0 → 0 < dh5_dt P s) ∧ (s.h5 = 1 → dh5_dt P s < 0) ∧
      (s.m2 = 0 → 0 ≤ dm2_dt P s) ∧ (s.m2 = P.kAD → dm2_dt P s ≤ 0) ∧
      (s.m3 = 0 → 0 ≤ dm3_dt P s) ∧ (s.m3 = P.kAD → dm3_dt P s ≤ 0) ∧
      (s.m4 = 0 → 0 ≤ dm4_dt P s) ∧ (s.m4 = P.kAD → dm4_dt P s ≤ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V; exact ⟨boltzmann_pos _ _ _, boltzmann_lt_one _ _ _⟩
  · exact boltzmann_at_half _ _
  · exact boltzmann_strictMono_of_neg P.hkmNaP
  · intro V; exact hasDerivAt_boltzmann _ _ _ P.hkmNaP.ne
  · intro V; exact ⟨boltzmann_pos _ _ _, boltzmann_lt_one _ _ _⟩
  · exact boltzmann_at_half _ _
  · exact boltzmann_strictAnti_of_pos P.hkhNaP
  · intro V; exact hasDerivAt_boltzmann _ _ _ P.hkhNaP.ne'
  · intro V; exact ⟨boltzmann_pos _ _ _, boltzmann_lt_one _ _ _⟩
  · exact boltzmann_at_half _ _
  · exact boltzmann_strictMono_of_neg P.hkmK
  · intro V
    unfold tauHNaP
    exact ⟨div_pos P.htauhMax (cosh_pos _), div_le_self P.htauhMax.le (cosh_ge_one _)⟩
  · unfold tauHNaP; simp [sub_self, zero_div, Real.cosh_zero]
  · intro δ
    unfold tauHNaP
    have h : (P.VtauhNaP + δ - P.VtauhNaP) / P.ktauhNaP =
        -((P.VtauhNaP - δ - P.VtauhNaP) / P.ktauhNaP) := by ring
    rw [h, Real.cosh_neg]
  · intro u v huv
    unfold tauHNaP
    have h1 : |u - P.VtauhNaP| / P.ktauhNaP < |v - P.VtauhNaP| / P.ktauhNaP :=
      div_lt_div_of_pos_right huv P.hktauhNaP
    have hcu : Real.cosh ((u - P.VtauhNaP) / P.ktauhNaP) =
        Real.cosh (|u - P.VtauhNaP| / P.ktauhNaP) := by
      rcases le_total (u - P.VtauhNaP) 0 with h | h
      · rw [abs_of_nonpos h, neg_div, Real.cosh_neg]
      · rw [abs_of_nonneg h]
    have hcv : Real.cosh ((v - P.VtauhNaP) / P.ktauhNaP) =
        Real.cosh (|v - P.VtauhNaP| / P.ktauhNaP) := by
      rcases le_total (v - P.VtauhNaP) 0 with h | h
      · rw [abs_of_nonpos h, neg_div, Real.cosh_neg]
      · rw [abs_of_nonneg h]
    rw [hcu, hcv]
    have hcm := cosh_strictMono_nonneg (div_nonneg (abs_nonneg _) P.hktauhNaP.le) h1
    exact div_lt_div_of_pos_left P.htauhMax (cosh_pos _) hcm
  · intro V; exact ⟨outputF_nonneg P.hVmin_lt_Vmax V, outputF_le_one P.hVmin_lt_Vmax V⟩
  · exact outputF_mono P.hVmin_lt_Vmax
  · exact outputF_lipschitz P.hVmin_lt_Vmax
  · unfold outputF; simp [P.hVmin_lt_Vmax]
  · unfold outputF
    have h1 : ¬ (P.Vmin + P.Vmax) / 2 < P.Vmin := by linarith [P.hVmin_lt_Vmax]
    have h2 : (P.Vmin + P.Vmax) / 2 < P.Vmax := by linarith [P.hVmin_lt_Vmax]
    rw [if_neg h1, if_pos h2]
    have hne : P.Vmax - P.Vmin ≠ 0 := by linarith [P.hVmin_lt_Vmax]
    field_simp [hne]; ring
  · unfold outputF
    have h1 : ¬ P.Vmax < P.Vmin := by linarith [P.hVmin_lt_Vmax]
    have h2 : ¬ P.Vmax < P.Vmax := lt_irrefl _
    rw [if_neg h1, if_neg h2]
  · intro s hs
    rcases hs with ⟨⟨_, ⟨hh1_lo, _⟩, ⟨hm2_lo, _⟩, ⟨hm3_lo, _⟩, ⟨hm4_lo, _⟩, ⟨hh5_lo, _⟩⟩, _, _, _⟩
    have hEK_ENa : P.EK < P.ENa := by
      linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin,
        P.hVmin_lt_Vmax, P.hVmax_lt_ESynE, P.hESynE_lt_ENa]
    have hEK_ESynE : P.EK < P.ESynE := by
      linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin,
        P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hVi
      have hEL := (EL_bounds P i).1
      have hI_L : I_L P i P.EK < 0 := by
        unfold I_L; exact mul_neg_of_pos_of_neg P.hgL (by linarith [P.hEK_lt_ESynI])
      have hI_SynE : I_SynE P s.V i ≤ 0 := by
        unfold I_SynE; rw [hVi]
        exact mul_nonpos_of_nonneg_of_nonpos (excConductance_nonneg P s.V i) (by linarith)
      have hI_SynI : I_SynI P s.V i ≤ 0 := by
        unfold I_SynI; rw [hVi]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg P.hgSynI (inhInput_nonneg P s.V i)) (by linarith [P.hEK_lt_ESynI])
      fin_cases i
      · have hVi' : s.V 0 = P.EK := hVi
        have hI_L' : I_L P 0 P.EK < 0 := hI_L
        have hI_SynE' : I_SynE P s.V 0 ≤ 0 := hI_SynE
        have hI_SynI' : I_SynI P s.V 0 ≤ 0 := hI_SynI
        change (-I_NaP P (s.V 0) s.h1 - I_K P (s.V 0) - I_L P 0 (s.V 0) -
          I_SynE P s.V 0 - I_SynI P s.V 0) / P.C > 0
        have hI_NaP : I_NaP P P.EK s.h1 ≤ 0 := by
          unfold I_NaP
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg P.hgNaP (boltzmann_pos _ _ _).le) hh1_lo) (by linarith)
        have hI_K : I_K P P.EK = 0 := by unfold I_K; simp
        rw [hVi']
        exact div_pos (by linarith) P.hC
      · have hVi' : s.V 1 = P.EK := hVi
        have hI_L' : I_L P 1 P.EK < 0 := hI_L
        have hI_SynE' : I_SynE P s.V 1 ≤ 0 := hI_SynE
        have hI_SynI' : I_SynI P s.V 1 ≤ 0 := hI_SynI
        change (-I_AD P (s.V 1) s.m2 - I_L P 1 (s.V 1) -
          I_SynE P s.V 1 - I_SynI P s.V 1) / P.C > 0
        have hI_AD : I_AD P P.EK s.m2 = 0 := by unfold I_AD; simp
        rw [hVi']
        exact div_pos (by linarith) P.hC
      · have hVi' : s.V 2 = P.EK := hVi
        have hI_L' : I_L P 2 P.EK < 0 := hI_L
        have hI_SynE' : I_SynE P s.V 2 ≤ 0 := hI_SynE
        have hI_SynI' : I_SynI P s.V 2 ≤ 0 := hI_SynI
        change (-I_AD P (s.V 2) s.m3 - I_L P 2 (s.V 2) -
          I_SynE P s.V 2 - I_SynI P s.V 2) / P.C > 0
        have hI_AD : I_AD P P.EK s.m3 = 0 := by unfold I_AD; simp
        rw [hVi']
        exact div_pos (by linarith) P.hC
      · have hVi' : s.V 3 = P.EK := hVi
        have hI_L' : I_L P 3 P.EK < 0 := hI_L
        have hI_SynE' : I_SynE P s.V 3 ≤ 0 := hI_SynE
        have hI_SynI' : I_SynI P s.V 3 ≤ 0 := hI_SynI
        change (-I_AD P (s.V 3) s.m4 - I_L P 3 (s.V 3) -
          I_SynE P s.V 3 - I_SynI P s.V 3) / P.C > 0
        have hI_AD : I_AD P P.EK s.m4 = 0 := by unfold I_AD; simp
        rw [hVi']
        exact div_pos (by linarith) P.hC
      · have hVi' : s.V 4 = P.EK := hVi
        have hI_L' : I_L P 4 P.EK < 0 := hI_L
        have hI_SynE' : I_SynE P s.V 4 ≤ 0 := hI_SynE
        have hI_SynI' : I_SynI P s.V 4 ≤ 0 := hI_SynI
        change (-I_NaP P (s.V 4) s.h5 - I_K P (s.V 4) - I_L P 4 (s.V 4) -
          I_SynE P s.V 4 - I_SynI P s.V 4) / P.C > 0
        have hI_NaP : I_NaP P P.EK s.h5 ≤ 0 := by
          unfold I_NaP
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg P.hgNaP (boltzmann_pos _ _ _).le) hh5_lo) (by linarith)
        have hI_K : I_K P P.EK = 0 := by unfold I_K; simp
        rw [hVi']
        exact div_pos (by linarith) P.hC
    · intro hV0
      change (-I_NaP P (s.V 0) s.h1 - I_K P (s.V 0) - I_L P 0 (s.V 0) -
        I_SynE P s.V 0 - I_SynI P s.V 0) / P.C < 0
      have hI_NaP : I_NaP P P.ENa s.h1 = 0 := by unfold I_NaP; simp
      have hI_K : 0 ≤ I_K P P.ENa := by
        unfold I_K
        exact mul_nonneg (mul_nonneg P.hgK (pow_nonneg (boltzmann_pos _ _ _).le 4)) (by linarith)
      have hI_L : 0 < I_L P 0 P.ENa := by
        unfold I_L; exact mul_pos P.hgL (by linarith [(EL_bounds P 0).2, P.hESynE_lt_ENa])
      have hI_SynE : 0 ≤ I_SynE P s.V 0 := by
        unfold I_SynE; rw [hV0]
        exact mul_nonneg (excConductance_nonneg P s.V 0) (by linarith [P.hESynE_lt_ENa])
      have hI_SynI : 0 ≤ I_SynI P s.V 0 := by
        unfold I_SynI; rw [hV0]
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 0))
          (by linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin,
            P.hVmin_lt_Vmax, P.hVmax_lt_ESynE, P.hESynE_lt_ENa])
      rw [hV0]
      exact div_neg_of_neg_of_pos (by linarith) P.hC
    · intro hV4
      change (-I_NaP P (s.V 4) s.h5 - I_K P (s.V 4) - I_L P 4 (s.V 4) -
        I_SynE P s.V 4 - I_SynI P s.V 4) / P.C < 0
      have hI_NaP : I_NaP P P.ENa s.h5 = 0 := by unfold I_NaP; simp
      have hI_K : 0 ≤ I_K P P.ENa := by
        unfold I_K
        exact mul_nonneg (mul_nonneg P.hgK (pow_nonneg (boltzmann_pos _ _ _).le 4)) (by linarith)
      have hI_L : 0 < I_L P 4 P.ENa := by
        unfold I_L; exact mul_pos P.hgL (by linarith [(EL_bounds P 4).2, P.hESynE_lt_ENa])
      have hI_SynE : 0 ≤ I_SynE P s.V 4 := by
        unfold I_SynE; rw [hV4]
        exact mul_nonneg (excConductance_nonneg P s.V 4) (by linarith [P.hESynE_lt_ENa])
      have hI_SynI : 0 ≤ I_SynI P s.V 4 := by
        unfold I_SynI; rw [hV4]
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 4))
          (by linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin,
            P.hVmin_lt_Vmax, P.hVmax_lt_ESynE, P.hESynE_lt_ENa])
      rw [hV4]
      exact div_neg_of_neg_of_pos (by linarith) P.hC
    · intro hV1
      change (-I_AD P (s.V 1) s.m2 - I_L P 1 (s.V 1) - I_SynE P s.V 1 - I_SynI P s.V 1) / P.C < 0
      have hI_AD : 0 ≤ I_AD P P.ESynE s.m2 := by
        unfold I_AD; exact mul_nonneg (mul_nonneg P.hgAD hm2_lo) (by linarith)
      have hI_L : 0 < I_L P 1 P.ESynE := by
        unfold I_L; exact mul_pos P.hgL (by linarith [(EL_bounds P 1).2])
      have hI_SynE : I_SynE P s.V 1 = 0 := by unfold I_SynE; rw [hV1]; simp
      have hI_SynI : 0 ≤ I_SynI P s.V 1 := by
        unfold I_SynI; rw [hV1]
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 1))
          (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin, P.hVmin_lt_Vmax, P.hVmax_lt_ESynE])
      rw [hV1]
      exact div_neg_of_neg_of_pos (by linarith) P.hC
    · intro hV2
      change (-I_AD P (s.V 2) s.m3 - I_L P 2 (s.V 2) - I_SynE P s.V 2 - I_SynI P s.V 2) / P.C < 0
      have hI_AD : 0 ≤ I_AD P P.ESynE s.m3 := by
        unfold I_AD; exact mul_nonneg (mul_nonneg P.hgAD hm3_lo) (by linarith)
      have hI_L : 0 < I_L P 2 P.ESynE := by
        unfold I_L; exact mul_pos P.hgL (by linarith [(EL_bounds P 2).2])
      have hI_SynE : I_SynE P s.V 2 = 0 := by unfold I_SynE; rw [hV2]; simp
      have hI_SynI : 0 ≤ I_SynI P s.V 2 := by
        unfold I_SynI; rw [hV2]
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 2))
          (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin, P.hVmin_lt_Vmax, P.hVmax_lt_ESynE])
      rw [hV2]
      exact div_neg_of_neg_of_pos (by linarith) P.hC
    · intro hV3
      change (-I_AD P (s.V 3) s.m4 - I_L P 3 (s.V 3) - I_SynE P s.V 3 - I_SynI P s.V 3) / P.C < 0
      have hI_AD : 0 ≤ I_AD P P.ESynE s.m4 := by
        unfold I_AD; exact mul_nonneg (mul_nonneg P.hgAD hm4_lo) (by linarith)
      have hI_L : 0 < I_L P 3 P.ESynE := by
        unfold I_L; exact mul_pos P.hgL (by linarith [(EL_bounds P 3).2])
      have hI_SynE : I_SynE P s.V 3 = 0 := by unfold I_SynE; rw [hV3]; simp
      have hI_SynI : 0 ≤ I_SynI P s.V 3 := by
        unfold I_SynI; rw [hV3]
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 3))
          (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin, P.hVmin_lt_Vmax, P.hVmax_lt_ESynE])
      rw [hV3]
      exact div_neg_of_neg_of_pos (by linarith) P.hC
    · intro h0; unfold dh1_dt; rw [h0, sub_zero]
      exact div_pos (boltzmann_pos _ _ _) (div_pos P.htauhMax (cosh_pos _))
    · intro h1; unfold dh1_dt hInfNaP; rw [h1]
      exact div_neg_of_neg_of_pos (by linarith [boltzmann_lt_one P.VhNaP P.khNaP (s.V 0)])
        (div_pos P.htauhMax (cosh_pos _))
    · intro h0; unfold dh5_dt; rw [h0, sub_zero]
      exact div_pos (boltzmann_pos _ _ _) (div_pos P.htauhMax (cosh_pos _))
    · intro h1; unfold dh5_dt hInfNaP; rw [h1]
      exact div_neg_of_neg_of_pos (by linarith [boltzmann_lt_one P.VhNaP P.khNaP (s.V 4)])
        (div_pos P.htauhMax (cosh_pos _))
    · intro h0; unfold dm2_dt; rw [h0, sub_zero]
      exact div_nonneg (mul_nonneg P.hkAD.le (outputF_nonneg P.hVmin_lt_Vmax _)) P.htauAD.le
    · intro h1; unfold dm2_dt; rw [h1]
      have := outputF_le_one P.hVmin_lt_Vmax (s.V 1)
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [P.hkAD]) P.htauAD.le
    · intro h0; unfold dm3_dt; rw [h0, sub_zero]
      exact div_nonneg (mul_nonneg P.hkAD.le (outputF_nonneg P.hVmin_lt_Vmax _)) P.htauAD.le
    · intro h1; unfold dm3_dt; rw [h1]
      have := outputF_le_one P.hVmin_lt_Vmax (s.V 2)
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [P.hkAD]) P.htauAD.le
    · intro h0; unfold dm4_dt; rw [h0, sub_zero]
      exact div_nonneg (mul_nonneg P.hkAD.le (outputF_nonneg P.hVmin_lt_Vmax _)) P.htauAD.le
    · intro h1; unfold dm4_dt; rw [h1]
      have := outputF_le_one P.hVmin_lt_Vmax (s.V 3)
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [P.hkAD]) P.htauAD.le

/-! ### Theorem 2: Adaptive BotC/pre-BotC Neurons — Monotone Nullclines & Escape/Release Curves -/

private lemma adaptiveTotalCond_pos (P : RespParams) {gE gI m : ℝ}
    (hgE : 0 ≤ gE) (hgI : 0 ≤ gI) (hm : 0 ≤ m) :
    0 < adaptiveTotalCond P gE gI m := by
  unfold adaptiveTotalCond
  nlinarith [P.hgAD, P.hgL]

private lemma adaptiveVeq_bounds (P : RespParams) {ELi gE gI m : ℝ}
    (hEL_lo : P.EK < ELi) (hEL_hi : ELi < P.ESynE)
    (hgE : 0 ≤ gE) (hgI : 0 ≤ gI) (hm : 0 ≤ m) :
    P.EK < adaptiveVeq P ELi gE gI m ∧ adaptiveVeq P ELi gE gI m < P.ESynE := by
  have hG := adaptiveTotalCond_pos P hgE hgI hm
  unfold adaptiveVeq
  unfold adaptiveTotalCond at hG ⊢
  have hEK_ESynE : P.EK < P.ESynE := by linarith
  have hESynI_hi : P.ESynI < P.ESynE := by
    linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin, P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]
  have hAD_nonneg : 0 ≤ P.gAD * m := mul_nonneg P.hgAD hm
  constructor
  · rw [lt_div_iff₀ hG]
    nlinarith [P.hgL, P.hEK_lt_ESynI]
  · rw [div_lt_iff₀ hG]
    nlinarith [P.hgL]

private lemma adaptiveVeq_strictMono_gE (P : RespParams) {ELi gE1 gE2 gI m : ℝ}
    (hEL_lo : P.EK < ELi) (hEL_hi : ELi < P.ESynE)
    (hgE1 : 0 ≤ gE1) (h12 : gE1 < gE2) (hgI : 0 ≤ gI) (hm : 0 ≤ m) :
    adaptiveVeq P ELi gE1 gI m < adaptiveVeq P ELi gE2 gI m := by
  have hG1 := adaptiveTotalCond_pos P hgE1 hgI hm
  have hgE2 : 0 ≤ gE2 := by linarith
  have hG2 := adaptiveTotalCond_pos P hgE2 hgI hm
  have hV1_hi := (adaptiveVeq_bounds P hEL_lo hEL_hi hgE1 hgI hm).2
  unfold adaptiveVeq at hV1_hi ⊢
  unfold adaptiveTotalCond at hG1 hG2 hV1_hi ⊢
  rw [div_lt_div_iff₀ hG1 hG2]
  rw [div_lt_iff₀ hG1] at hV1_hi
  nlinarith

private lemma adaptiveVeq_strictAnti_m (P : RespParams) {ELi gE gI m1 m2 : ℝ}
    (hgAD : 0 < P.gAD) (hEL_lo : P.EK < ELi) (hEL_hi : ELi < P.ESynE)
    (hgE : 0 ≤ gE) (hgI : 0 ≤ gI) (hm1 : 0 ≤ m1) (h12 : m1 < m2) :
    adaptiveVeq P ELi gE gI m2 < adaptiveVeq P ELi gE gI m1 := by
  have hG1 := adaptiveTotalCond_pos P hgE hgI hm1
  have hm2 : 0 ≤ m2 := by linarith
  have hG2 := adaptiveTotalCond_pos P hgE hgI hm2
  have hV1_lo := (adaptiveVeq_bounds P hEL_lo hEL_hi hgE hgI hm1).1
  unfold adaptiveVeq at hV1_lo ⊢
  unfold adaptiveTotalCond at hG1 hG2 hV1_lo ⊢
  rw [div_lt_div_iff₀ hG2 hG1]
  rw [lt_div_iff₀ hG1] at hV1_lo
  have hpos : 0 < P.gAD * (m2 - m1) := mul_pos hgAD (by linarith)
  nlinarith

private lemma adaptiveVeq_gt_Vmin_iff (P : RespParams) {ELi gE gI m : ℝ}
    (hgE : 0 ≤ gE) (hgI : 0 ≤ gI) (hm : 0 ≤ m) :
    P.Vmin < adaptiveVeq P ELi gE gI m ↔ gI < adaptiveGIOn P ELi gE m := by
  have hG := adaptiveTotalCond_pos P hgE hgI hm
  have hV_I : 0 < P.Vmin - P.ESynI := by
    linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin]
  unfold adaptiveVeq adaptiveGIOn
  unfold adaptiveTotalCond at hG ⊢
  rw [lt_div_iff₀ hG, lt_div_iff₀ hV_I]
  constructor <;> intro h <;> linarith

/-- **Suite 2 (Eqs. 2, 5, 8, 9, 11, 14, Figs. 2, 5c-d, Sec. 4.4)**:
    For every adaptive BotC/pre-BotC neuron (`i in {2, 3, 4}`), proves exact linear contraction
    to the closed-form equilibrium `V_eq^ad`, strict hyperbolic monotonicity of `m_null(V)`,
    uniqueness of isolated equilibria (ruling out intrinsic bursting/bistability), strict
    monotonicity of `V_eq^ad` in `(gE, m)`, and exact affine escape/release threshold lines
    `gI_on(m, gE)` with baseline post-I (`137/25` nS) and early-I (`97/25` nS) intercepts. -/
theorem solution_adaptive_neurons_monotone_nullclines_and_escape_release (P : RespParams)
    (hgAD : 0 < P.gAD) (ELi gE gI : ℝ)
    (hEL_lo : P.EK < ELi) (hEL_hi : ELi < P.ESynE) (hgE : 0 ≤ gE) (hgI : 0 ≤ gI) :
    -- (a) Exact fast-subsystem linear contraction toward V_eq^ad
    (∀ m V, 0 ≤ m →
      adaptiveFastCurrent P ELi gE gI m V =
        -adaptiveTotalCond P gE gI m * (V - adaptiveVeq P ELi gE gI m) ∧
      P.gL ≤ adaptiveTotalCond P gE gI m ∧
      P.EK < adaptiveVeq P ELi gE gI m ∧ adaptiveVeq P ELi gE gI m < P.ESynE) ∧
    -- (b) Exact hyperbolic partial-fraction identity & strict decrease of m_null(V)
    (∀ V, P.EK < V →
      P.gAD * adaptiveMNull P ELi gE gI V =
        -(P.gL + gE + gI) +
          (P.gL * (ELi - P.EK) + gE * (P.ESynE - P.EK) + gI * (P.ESynI - P.EK)) / (V - P.EK)) ∧
    (∀ V1 V2, P.EK < V1 → V1 < V2 →
      adaptiveMNull P ELi gE gI V2 < adaptiveMNull P ELi gE gI V1) ∧
    -- (c) Uniqueness of isolated adaptive equilibrium (V-nullcline intersects m-nullcline at most once)
    (∀ V1 V2, P.EK < V1 → P.EK < V2 →
      adaptiveMNull P ELi gE gI V1 = P.kAD * outputF P.Vmin P.Vmax V1 →
      adaptiveMNull P ELi gE gI V2 = P.kAD * outputF P.Vmin P.Vmax V2 →
      V1 = V2) ∧
    -- (d) Parametric monotonicity of V_eq^ad and exact affine escape/release threshold gI_on
    (∀ m1 m2, 0 ≤ m1 → m1 < m2 → adaptiveVeq P ELi gE gI m2 < adaptiveVeq P ELi gE gI m1) ∧
    (∀ gE' m, 0 ≤ m → gE < gE' → adaptiveVeq P ELi gE gI m < adaptiveVeq P ELi gE' gI m) ∧
    (∀ m, 0 ≤ m → (P.Vmin < adaptiveVeq P ELi gE gI m ↔ gI < adaptiveGIOn P ELi gE m)) ∧
    -- (e) Baseline post-I & early-I threshold intercepts and adaptation slope (-14 nS/unit m)
    (adaptiveGIOn baselineParams (-60) (33 / 10) 0 = 137 / 25 ∧
     adaptiveGIOn baselineParams (-60) (25 / 10) 0 = 97 / 25 ∧
     ∀ m, adaptiveGIOn baselineParams (-60) (33 / 10) m = 137 / 25 - 14 * m) := by
  have hnum_pos :
      0 < P.gL * (ELi - P.EK) + gE * (P.ESynE - P.EK) + gI * (P.ESynI - P.EK) := by
    have h1 : 0 < P.gL * (ELi - P.EK) := mul_pos P.hgL (by linarith)
    have h2 : 0 ≤ gE * (P.ESynE - P.EK) := mul_nonneg hgE (by linarith)
    have h3 : 0 ≤ gI * (P.ESynI - P.EK) := mul_nonneg hgI (by linarith [P.hEK_lt_ESynI])
    linarith
  have hmNull_eq : ∀ V, P.EK < V →
      P.gAD * adaptiveMNull P ELi gE gI V =
        -(P.gL + gE + gI) +
          (P.gL * (ELi - P.EK) + gE * (P.ESynE - P.EK) + gI * (P.ESynI - P.EK)) / (V - P.EK) := by
    intro V hV
    unfold adaptiveMNull
    have hne1 : V - P.EK ≠ 0 := by linarith
    have hne2 : P.gAD ≠ 0 := hgAD.ne'
    field_simp [hne1, hne2]
    ring
  have hmNull_anti : ∀ V1 V2, P.EK < V1 → V1 < V2 →
      adaptiveMNull P ELi gE gI V2 < adaptiveMNull P ELi gE gI V1 := by
    intro V1 V2 hV1 h12
    have hV2 : P.EK < V2 := by linarith
    have h1 := hmNull_eq V1 hV1
    have h2 := hmNull_eq V2 hV2
    have hdiv : (P.gL * (ELi - P.EK) + gE * (P.ESynE - P.EK) + gI * (P.ESynI - P.EK)) / (V2 - P.EK) <
        (P.gL * (ELi - P.EK) + gE * (P.ESynE - P.EK) + gI * (P.ESynI - P.EK)) / (V1 - P.EK) :=
      div_lt_div_of_pos_left hnum_pos (by linarith) (by linarith)
    nlinarith
  refine ⟨?_, hmNull_eq, hmNull_anti, ?_, ?_, ?_, ?_, ?_⟩
  · intro m V hm
    have hG := adaptiveTotalCond_pos P hgE hgI hm
    have hbd := adaptiveVeq_bounds P hEL_lo hEL_hi hgE hgI hm
    refine ⟨?_, ?_, hbd.1, hbd.2⟩
    · unfold adaptiveFastCurrent adaptiveVeq
      unfold adaptiveTotalCond at hG ⊢
      field_simp [hG.ne']
      ring
    · unfold adaptiveTotalCond; nlinarith [P.hgAD]
  · intro V1 V2 hV1 hV2 heq1 heq2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hmNull_anti V1 V2 hV1 hlt
      have h2 := outputF_mono P.hVmin_lt_Vmax hlt.le
      nlinarith [P.hkAD]
    · have h1 := hmNull_anti V2 V1 hV2 hgt
      have h2 := outputF_mono P.hVmin_lt_Vmax hgt.le
      nlinarith [P.hkAD]
  · intro m1 m2 hm1 h12
    exact adaptiveVeq_strictAnti_m P hgAD hEL_lo hEL_hi hgE hgI hm1 h12
  · intro gE' m hm hlt
    exact adaptiveVeq_strictMono_gE P hEL_lo hEL_hi hgE hlt hgI hm
  · intro m hm
    exact adaptiveVeq_gt_Vmin_iff P hgE hgI hm
  · refine ⟨?_, ?_, ?_⟩
    · unfold adaptiveGIOn baselineParams mkRubinParams; norm_num
    · unfold adaptiveGIOn baselineParams mkRubinParams; norm_num
    · intro m; unfold adaptiveGIOn baselineParams mkRubinParams; ring

/-! ### Theorem 3: Slow-Fast `I_NaP` Pacemaker Nullcline, Cubic N-Shape Knees & Riluzole Blockade -/

private lemma napFastCurrent_factor (P : RespParams) {ELi gE gI h V : ℝ}
    (hgNaP : 0 < P.gNaP) (hV : V < P.ENa) :
    napFastCurrent P ELi gE gI h V =
      P.gNaP * mNaP P V * (P.ENa - V) * (h - napHNull P ELi gE gI V) := by
  have hm : mNaP P V ≠ 0 := (boltzmann_pos P.VmNaP P.kmNaP V).ne'
  have hENa : P.ENa - V ≠ 0 := by linarith
  unfold napFastCurrent napHNull
  field_simp [hgNaP.ne', hm, hENa]
  ring

private lemma continuousOn_napHNull (P : RespParams) (ELi gE gI : ℝ)
    (hgNaP : 0 < P.gNaP) {a b : ℝ} (hb : b < P.ENa) :
    ContinuousOn (napHNull P ELi gE gI) (Set.Icc a b) := by
  unfold napHNull
  refine ContinuousOn.div ?_ ?_ ?_
  · have h1 : Continuous (fun V => P.gK * (mK P V) ^ 4 * (V - P.EK)) :=
      (continuous_const.mul ((continuous_boltzmann P.VmK P.kmK).pow 4)).mul
        (continuous_id.sub continuous_const)
    have h2 : Continuous (fun V => P.gL * (V - ELi)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have h3 : Continuous (fun V => gE * (V - P.ESynE)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have h4 : Continuous (fun V => gI * (V - P.ESynI)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact (((h1.add h2).add h3).add h4).continuousOn
  · have hden : Continuous (fun V => P.gNaP * mNaP P V * (P.ENa - V)) :=
      (continuous_const.mul (continuous_boltzmann P.VmNaP P.kmNaP)).mul
        (continuous_const.sub continuous_id)
    exact hden.continuousOn
  · intro V hV
    have hm := boltzmann_pos P.VmNaP P.kmNaP V
    have hENa : 0 < P.ENa - V := by linarith [hV.2]
    exact (mul_pos (mul_pos hgNaP hm) hENa).ne'

/-- Explicit algebraic bounds on `mK` and `mNaP` at integer-exponent points `V in {-64, -58, -46, -40, -34, -22}`. -/
private lemma mK_at_neg58_lt : mK baselineParams (-58) < 1 / 1000 := by
  unfold mK boltzmann baselineParams mkRubinParams
  have hexp : ((-58 : ℝ) - (-30)) / (-4) = (7 : ℕ) := by norm_num
  rw [hexp, exp_nat_eq_pow]
  have ⟨hl, _⟩ := exp_one_bounds
  have h7 : (1000 : ℝ) < (Real.exp 1) ^ 7 := by
    have h2 : (738 / 100 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have h4 : (5446 / 100 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
    have h6 : (4019 / 10 : ℝ) < (Real.exp 1) ^ 6 := by nlinarith
    nlinarith
  exact inv_lt_of_one_lt_mul (by positivity) (by nlinarith)

private lemma mK_at_neg46_lt : mK baselineParams (-46) < 1 / 50 := by
  unfold mK boltzmann baselineParams mkRubinParams
  have hexp : ((-46 : ℝ) - (-30)) / (-4) = (4 : ℕ) := by norm_num
  rw [hexp, exp_nat_eq_pow]
  have ⟨hl, _⟩ := exp_one_bounds
  have h4 : (54 : ℝ) < (Real.exp 1) ^ 4 := by
    have h2 : (738 / 100 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    nlinarith
  exact inv_lt_of_one_lt_mul (by positivity) (by nlinarith)

private lemma mK_at_neg34_bounds :
    (268 / 1000 : ℝ) < mK baselineParams (-34) ∧ mK baselineParams (-34) < 270 / 1000 := by
  unfold mK boltzmann baselineParams mkRubinParams
  have hexp : ((-34 : ℝ) - (-30)) / (-4) = 1 := by norm_num
  rw [hexp]
  have ⟨hl, hu⟩ := exp_one_bounds
  have hp : 0 < 1 + Real.exp 1 := by linarith
  exact ⟨lt_inv_of_mul_lt hp (by nlinarith), inv_lt_of_one_lt_mul hp (by nlinarith)⟩

private lemma mK_at_neg22_gt : (880 / 1000 : ℝ) < mK baselineParams (-22) := by
  unfold mK boltzmann baselineParams mkRubinParams
  have hexp : ((-22 : ℝ) - (-30)) / (-4) = -((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, exp_neg_nat_eq_inv_pow]
  have ⟨hl, _⟩ := exp_one_bounds
  have h2 : (738 / 100 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hinv : ((Real.exp 1) ^ 2)⁻¹ < 100 / 738 := inv_lt_of_one_lt_mul (by positivity) (by nlinarith)
  have hp : 0 < 1 + ((Real.exp 1) ^ 2)⁻¹ := by positivity
  exact lt_inv_of_mul_lt hp (by nlinarith)

private lemma mNaP_at_neg64_gt : (17 / 1000 : ℝ) < mNaP baselineParams (-64) := by
  unfold mNaP boltzmann baselineParams mkRubinParams
  have hexp : ((-64 : ℝ) - (-40)) / (-6) = (4 : ℕ) := by norm_num
  rw [hexp, exp_nat_eq_pow]
  have ⟨_, hu⟩ := exp_one_bounds
  have h4 : (Real.exp 1) ^ 4 < 55 := by
    have h2 : (Real.exp 1) ^ 2 < 74 / 10 := by nlinarith
    nlinarith
  have hp : 0 < 1 + (Real.exp 1) ^ 4 := by positivity
  exact lt_inv_of_mul_lt hp (by nlinarith)

private lemma mNaP_at_neg58_bounds :
    (473 / 10000 : ℝ) < mNaP baselineParams (-58) ∧ mNaP baselineParams (-58) < 476 / 10000 := by
  unfold mNaP boltzmann baselineParams mkRubinParams
  have hexp : ((-58 : ℝ) - (-40)) / (-6) = (3 : ℕ) := by norm_num
  rw [hexp, exp_nat_eq_pow]
  have ⟨hl, hu⟩ := exp_one_bounds
  have h3l : (2007 / 100 : ℝ) < (Real.exp 1) ^ 3 := by
    have h2 : (7387 / 1000 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    nlinarith
  have h3u : (Real.exp 1) ^ 3 < 2011 / 100 := by
    have h2 : (Real.exp 1) ^ 2 < 7393 / 1000 := by nlinarith
    nlinarith
  have hp : 0 < 1 + (Real.exp 1) ^ 3 := by positivity
  exact ⟨lt_inv_of_mul_lt hp (by nlinarith), inv_lt_of_one_lt_mul hp (by nlinarith)⟩

private lemma mNaP_at_neg46_bounds :
    (268 / 1000 : ℝ) < mNaP baselineParams (-46) ∧ mNaP baselineParams (-46) < 270 / 1000 := by
  unfold mNaP boltzmann baselineParams mkRubinParams
  have hexp : ((-46 : ℝ) - (-40)) / (-6) = 1 := by norm_num
  rw [hexp]
  have ⟨hl, hu⟩ := exp_one_bounds
  have hp : 0 < 1 + Real.exp 1 := by linarith
  exact ⟨lt_inv_of_mul_lt hp (by nlinarith), inv_lt_of_one_lt_mul hp (by nlinarith)⟩

private lemma mNaP_at_neg40_eq : mNaP baselineParams (-40) = 1 / 2 := by
  unfold mNaP baselineParams mkRubinParams
  exact boltzmann_at_half (-40) (-6)

private lemma mNaP_at_neg34_bounds :
    (730 / 1000 : ℝ) < mNaP baselineParams (-34) ∧ mNaP baselineParams (-34) < 732 / 1000 := by
  unfold mNaP boltzmann baselineParams mkRubinParams
  have hexp : ((-34 : ℝ) - (-40)) / (-6) = -((1 : ℕ) : ℝ) := by norm_num
  rw [hexp, exp_neg_nat_eq_inv_pow, pow_one]
  have ⟨hl, hu⟩ := exp_one_bounds
  have hinv_l : (1000 / 2719 : ℝ) < (Real.exp 1)⁻¹ :=
    lt_inv_of_mul_lt (by linarith) (by nlinarith)
  have hinv_u : (Real.exp 1)⁻¹ < 1000 / 2718 :=
    inv_lt_of_one_lt_mul (by linarith) (by nlinarith)
  have hp : 0 < 1 + (Real.exp 1)⁻¹ := by positivity
  exact ⟨lt_inv_of_mul_lt hp (by nlinarith), inv_lt_of_one_lt_mul hp (by nlinarith)⟩

private lemma mNaP_at_neg22_lt : mNaP baselineParams (-22) < 955 / 1000 := by
  unfold mNaP boltzmann baselineParams mkRubinParams
  have hexp : ((-22 : ℝ) - (-40)) / (-6) = -((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, exp_neg_nat_eq_inv_pow]
  have ⟨_, hu⟩ := exp_one_bounds
  have h3u : (Real.exp 1) ^ 3 < 2011 / 100 := by
    have h2 : (Real.exp 1) ^ 2 < 7393 / 1000 := by nlinarith
    nlinarith
  have hinv_l : (100 / 2011 : ℝ) < ((Real.exp 1) ^ 3)⁻¹ :=
    lt_inv_of_mul_lt (by positivity) (by nlinarith)
  have hp : 0 < 1 + ((Real.exp 1) ^ 3)⁻¹ := by positivity
  exact inv_lt_of_one_lt_mul hp (by nlinarith)

private lemma napHNull_normo_vals :
    napHNull baselineParams (-64) 0 0 (-64) < 1 / 100 ∧
    65 / 100 < napHNull baselineParams (-64) 0 0 (-58) ∧
    napHNull baselineParams (-64) 0 0 (-34) < 3 / 10 ∧
    8 / 10 < napHNull baselineParams (-64) 0 0 (-22) := by
  have hmK58 := mK_at_neg58_lt
  have hmK64 : mK baselineParams (-64) < 1 / 1000 :=
    lt_trans (boltzmann_strictMono_of_neg baselineParams.hkmK (by norm_num : (-64 : ℝ) < -58)) hmK58
  have hmK64_pos : 0 < mK baselineParams (-64) := boltzmann_pos _ _ _
  have hmK58_pos : 0 < mK baselineParams (-58) := boltzmann_pos _ _ _
  have hmNaP64 := mNaP_at_neg64_gt
  have hmNaP58 := mNaP_at_neg58_bounds
  have hmK34 := mK_at_neg34_bounds
  have hmNaP34 := mNaP_at_neg34_bounds
  have hmK22 := mK_at_neg22_gt
  have hmNaP22 := mNaP_at_neg22_lt
  have hmNaP22_pos : 0 < mNaP baselineParams (-22) := boltzmann_pos _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold napHNull
    change (5 * (mK baselineParams (-64)) ^ 4 * (-64 - (-85)) + 28 / 10 * (-64 - (-64)) +
      0 * (-64 - 0) + 0 * (-64 - (-75))) / (5 * mNaP baselineParams (-64) * (50 - (-64))) < 1 / 100
    rw [div_lt_iff₀ (by nlinarith)]
    have h4 : (mK baselineParams (-64)) ^ 4 < (1 / 1000 : ℝ) ^ 4 := by gcongr
    nlinarith
  · unfold napHNull
    change 65 / 100 < (5 * (mK baselineParams (-58)) ^ 4 * (-58 - (-85)) + 28 / 10 * (-58 - (-64)) +
      0 * (-58 - 0) + 0 * (-58 - (-75))) / (5 * mNaP baselineParams (-58) * (50 - (-58)))
    rw [lt_div_iff₀ (by nlinarith)]
    have h4 : 0 ≤ (mK baselineParams (-58)) ^ 4 := pow_nonneg hmK58_pos.le 4
    nlinarith
  · unfold napHNull
    change (5 * (mK baselineParams (-34)) ^ 4 * (-34 - (-85)) + 28 / 10 * (-34 - (-64)) +
      0 * (-34 - 0) + 0 * (-34 - (-75))) / (5 * mNaP baselineParams (-34) * (50 - (-34))) < 3 / 10
    rw [div_lt_iff₀ (by nlinarith)]
    have h4 : (mK baselineParams (-34)) ^ 4 < (270 / 1000 : ℝ) ^ 4 := by
      have hp : 0 ≤ mK baselineParams (-34) := (boltzmann_pos _ _ _).le
      gcongr; exact hmK34.2
    nlinarith
  · unfold napHNull
    change 8 / 10 < (5 * (mK baselineParams (-22)) ^ 4 * (-22 - (-85)) + 28 / 10 * (-22 - (-64)) +
      0 * (-22 - 0) + 0 * (-22 - (-75))) / (5 * mNaP baselineParams (-22) * (50 - (-22)))
    rw [lt_div_iff₀ (by nlinarith)]
    have h4 : (880 / 1000 : ℝ) ^ 4 < (mK baselineParams (-22)) ^ 4 := by gcongr
    nlinarith

private lemma napHNull_hyper_vals :
    napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-58) < 0 ∧
    245 / 1000 < napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-46) ∧
    napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-46) < 250 / 1000 ∧
    225 / 1000 < napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-40) ∧
    napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-40) < 230 / 1000 ∧
    8 / 10 < napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-22) := by
  have hmK_eq : ∀ V, mK hypercapnia1to1Params V = mK baselineParams V := fun _ => rfl
  have hmNaP_eq : ∀ V, mNaP hypercapnia1to1Params V = mNaP baselineParams V := fun _ => rfl
  have hmK58 := mK_at_neg58_lt
  have hmK46 := mK_at_neg46_lt
  have hmK40_lt : mK baselineParams (-40) < 1 / 10 := by
    unfold mK boltzmann baselineParams mkRubinParams
    have hexp : ((-40 : ℝ) - (-30)) / (-4) = (2 : ℕ) + 1 / 2 := by norm_num
    rw [hexp, Real.exp_add, exp_nat_eq_pow]
    have ⟨hl, _⟩ := exp_one_bounds
    have ⟨hhl, _⟩ := exp_half_bounds
    have h2 : (738 / 100 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have hp : 0 < 1 + (Real.exp 1) ^ 2 * Real.exp (1 / 2) := by positivity
    exact inv_lt_of_one_lt_mul hp (by nlinarith)
  have hmK22 := mK_at_neg22_gt
  have hmNaP58 := mNaP_at_neg58_bounds
  have hmNaP46 := mNaP_at_neg46_bounds
  have hmNaP40 := mNaP_at_neg40_eq
  have hmNaP22 := mNaP_at_neg22_lt
  have hmNaP22_pos : 0 < mNaP baselineParams (-22) := boltzmann_pos _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold napHNull
    rw [hmK_eq, hmNaP_eq]
    change (5 * (mK baselineParams (-58)) ^ 4 * (-58 - (-85)) + 28 / 10 * (-58 - (-64)) +
      4 / 10 * (-58 - 0) + 0 * (-58 - (-75))) / (5 * mNaP baselineParams (-58) * (50 - (-58))) < 0
    rw [div_lt_iff₀ (by nlinarith)]
    have h4 : (mK baselineParams (-58)) ^ 4 < (1 / 1000 : ℝ) ^ 4 := by
      have hp : 0 ≤ mK baselineParams (-58) := (boltzmann_pos _ _ _).le
      gcongr
    nlinarith
  · unfold napHNull
    rw [hmK_eq, hmNaP_eq]
    change 245 / 1000 < (5 * (mK baselineParams (-46)) ^ 4 * (-46 - (-85)) + 28 / 10 * (-46 - (-64)) +
      4 / 10 * (-46 - 0) + 0 * (-46 - (-75))) / (5 * mNaP baselineParams (-46) * (50 - (-46)))
    rw [lt_div_iff₀ (by nlinarith)]
    have h4 : 0 ≤ (mK baselineParams (-46)) ^ 4 := pow_nonneg (boltzmann_pos _ _ _).le 4
    nlinarith
  · unfold napHNull
    rw [hmK_eq, hmNaP_eq]
    change (5 * (mK baselineParams (-46)) ^ 4 * (-46 - (-85)) + 28 / 10 * (-46 - (-64)) +
      4 / 10 * (-46 - 0) + 0 * (-46 - (-75))) / (5 * mNaP baselineParams (-46) * (50 - (-46))) < 250 / 1000
    rw [div_lt_iff₀ (by nlinarith)]
    have h4 : (mK baselineParams (-46)) ^ 4 < (1 / 50 : ℝ) ^ 4 := by
      have hp : 0 ≤ mK baselineParams (-46) := (boltzmann_pos _ _ _).le
      gcongr
    nlinarith
  · unfold napHNull
    rw [hmK_eq, hmNaP_eq, hmNaP40]
    change 225 / 1000 < (5 * (mK baselineParams (-40)) ^ 4 * (-40 - (-85)) + 28 / 10 * (-40 - (-64)) +
      4 / 10 * (-40 - 0) + 0 * (-40 - (-75))) / (5 * (1 / 2) * (50 - (-40)))
    rw [lt_div_iff₀ (by norm_num)]
    have h4 : 0 ≤ (mK baselineParams (-40)) ^ 4 := pow_nonneg (boltzmann_pos _ _ _).le 4
    nlinarith
  · unfold napHNull
    rw [hmK_eq, hmNaP_eq, hmNaP40]
    change (5 * (mK baselineParams (-40)) ^ 4 * (-40 - (-85)) + 28 / 10 * (-40 - (-64)) +
      4 / 10 * (-40 - 0) + 0 * (-40 - (-75))) / (5 * (1 / 2) * (50 - (-40))) < 230 / 1000
    rw [div_lt_iff₀ (by norm_num)]
    have h4 : (mK baselineParams (-40)) ^ 4 < (1 / 10 : ℝ) ^ 4 := by
      have hp : 0 ≤ mK baselineParams (-40) := (boltzmann_pos _ _ _).le
      gcongr
    nlinarith
  · unfold napHNull
    rw [hmK_eq, hmNaP_eq]
    change 8 / 10 < (5 * (mK baselineParams (-22)) ^ 4 * (-22 - (-85)) + 28 / 10 * (-22 - (-64)) +
      4 / 10 * (-22 - 0) + 0 * (-22 - (-75))) / (5 * mNaP baselineParams (-22) * (50 - (-22)))
    rw [lt_div_iff₀ (by nlinarith)]
    have h4 : (880 / 1000 : ℝ) ^ 4 < (mK baselineParams (-22)) ^ 4 := by gcongr
    nlinarith

/-- **Suite 3 (Eqs. 1, 3, 4, 13, 15-18, Figs. 4d, 5a-b)**:
    Proves exact fast-subsystem `V`-nullcline factorization and sign law, strict monotonic shift
    of `h_null(V)` downward with excitatory drive and upward with inhibition, rigorous existence
    of interior Left and Right Knees (cubic N-shape) with triple-branch LB/MB/RB bistability at
    both normocapnia (`d_3 = 0`) and hypercapnia (`d_3 = 0.04`), and the exact riluzole
    (`g_NaP = 0`) late-E silencing theorem for all `d_3 < 49/625`. -/
theorem solution_inap_nullcline_geometry_and_cubic_knees (P : RespParams) :
    -- (a) Exact factorization & parametric shifts of h_null(V)
    (0 < P.gNaP → ∀ ELi gE gI h V, V < P.ENa →
      napFastCurrent P ELi gE gI h V =
        P.gNaP * mNaP P V * (P.ENa - V) * (h - napHNull P ELi gE gI V) ∧
      (0 < napFastCurrent P ELi gE gI h V ↔ napHNull P ELi gE gI V < h)) ∧
    (0 < P.gNaP → ∀ ELi gE1 gE2 gI V, V < P.ESynE → gE1 < gE2 →
      napHNull P ELi gE2 gI V < napHNull P ELi gE1 gI V) ∧
    (0 < P.gNaP → ∀ ELi gE gI1 gI2 V, P.ESynI < V → V < P.ENa → gI1 < gI2 →
      napHNull P ELi gE gI1 V < napHNull P ELi gE gI2 V) ∧
    -- (b) Cubic N-shape at normocapnia (d_3 = 0, inh_5 = 0): interior LK & RK + 3-branch bistability
    (∃ V_LK ∈ Set.Ioo (-64 : ℝ) (-34), ∃ V_RK ∈ Set.Ioo (-58 : ℝ) (-22),
      IsMaxOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-64) (-34)) V_LK ∧
      IsMinOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-58) (-22)) V_RK ∧
      napHNull baselineParams (-64) 0 0 V_RK < 3 / 10 ∧
      65 / 100 < napHNull baselineParams (-64) 0 0 V_LK ∧
      ∀ h, 3 / 10 < h → h < 65 / 100 →
        ∃ V_LB V_MB V_RB,
          -64 < V_LB ∧ V_LB < -58 ∧ -58 < V_MB ∧ V_MB < -34 ∧ -34 < V_RB ∧ V_RB < -22 ∧
          napFastCurrent baselineParams (-64) 0 0 h V_LB = 0 ∧
          napFastCurrent baselineParams (-64) 0 0 h V_MB = 0 ∧
          napFastCurrent baselineParams (-64) 0 0 h V_RB = 0) ∧
    -- (c) Cubic N-shape persists at hypercapnia (d_3 = 0.04, inh_5 = 0) with lowered knees
    (∃ V_LK ∈ Set.Ioo (-58 : ℝ) (-40), ∃ V_RK ∈ Set.Ioo (-46 : ℝ) (-22),
      IsMaxOn (napHNull hypercapnia1to1Params (-64) (4 / 10) 0) (Set.Icc (-58) (-40)) V_LK ∧
      IsMinOn (napHNull hypercapnia1to1Params (-64) (4 / 10) 0) (Set.Icc (-46) (-22)) V_RK ∧
      napHNull hypercapnia1to1Params (-64) (4 / 10) 0 V_RK < 23 / 100 ∧
      245 / 1000 < napHNull hypercapnia1to1Params (-64) (4 / 10) 0 V_LK) ∧
    -- (d) Exact Riluzole (g_NaP = 0) blockade theorem (Fig. 4d): late-E strictly hyperpolarizes
    --     for all V_5 >= V_min whenever d_3 < riluzolePassiveThreshold P (49/625 at baseline)
    (P.gNaP = 0 → 0 < P.gSynE → 0 < P.c35 → P.d3 < riluzolePassiveThreshold P →
      ∀ s : RespState, InPhysBox P s → P.Vmin ≤ s.V 4 → dV_dt P s 4 < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hgNaP ELi gE gI h V hV
    have hfac := napFastCurrent_factor P (ELi := ELi) (gE := gE) (gI := gI) (h := h) (V := V) hgNaP hV
    have hpos : 0 < P.gNaP * mNaP P V * (P.ENa - V) :=
      mul_pos (mul_pos hgNaP (boltzmann_pos _ _ _)) (by linarith)
    refine ⟨hfac, ?_⟩
    rw [hfac]
    constructor
    · intro hp; nlinarith
    · intro hlt; exact mul_pos hpos (by linarith)
  · intro hgNaP ELi gE1 gE2 gI V hV h12
    have hENa : V < P.ENa := lt_trans hV P.hESynE_lt_ENa
    have hden : 0 < P.gNaP * mNaP P V * (P.ENa - V) :=
      mul_pos (mul_pos hgNaP (boltzmann_pos _ _ _)) (by linarith)
    unfold napHNull
    exact div_lt_div_of_pos_right (by nlinarith) hden
  · intro hgNaP ELi gE gI1 gI2 V hVlo hVhi h12
    have hden : 0 < P.gNaP * mNaP P V * (P.ENa - V) :=
      mul_pos (mul_pos hgNaP (boltzmann_pos _ _ _)) (by linarith)
    unfold napHNull
    exact div_lt_div_of_pos_right (by nlinarith) hden
  · have ⟨h64, h58, h34, h22⟩ := napHNull_normo_vals
    have hg5 : 0 < baselineParams.gNaP := by norm_num [baselineParams, mkRubinParams]
    have hENa : (-22 : ℝ) < baselineParams.ENa := by norm_num [baselineParams, mkRubinParams]
    have hcont1 : ContinuousOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-64) (-34)) :=
      continuousOn_napHNull baselineParams (-64) 0 0 hg5 (by linarith)
    have hcont2 : ContinuousOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-58) (-22)) :=
      continuousOn_napHNull baselineParams (-64) 0 0 hg5 hENa
    obtain ⟨V_LK, hLK_mem, hLK_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-64 : ℝ) ≤ -34)) hcont1
    obtain ⟨V_RK, hRK_mem, hRK_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (-58 : ℝ) ≤ -22)) hcont2
    have hLK_ge58 : napHNull baselineParams (-64) 0 0 (-58) ≤ napHNull baselineParams (-64) 0 0 V_LK :=
      hLK_max ⟨by norm_num, by norm_num⟩
    have hRK_le34 : napHNull baselineParams (-64) 0 0 V_RK ≤ napHNull baselineParams (-64) 0 0 (-34) :=
      hRK_min ⟨by norm_num, by norm_num⟩
    have hLK_oo : V_LK ∈ Set.Ioo (-64 : ℝ) (-34) := by
      refine ⟨lt_of_le_of_ne hLK_mem.1 ?_, lt_of_le_of_ne hLK_mem.2 ?_⟩
      · intro heq; rw [← heq] at hLK_ge58; linarith
      · intro heq; rw [heq] at hLK_ge58; linarith
    have hRK_oo : V_RK ∈ Set.Ioo (-58 : ℝ) (-22) := by
      refine ⟨lt_of_le_of_ne hRK_mem.1 ?_, lt_of_le_of_ne hRK_mem.2 ?_⟩
      · intro heq; rw [← heq] at hRK_le34; linarith
      · intro heq; rw [heq] at hRK_le34; linarith
    refine ⟨V_LK, hLK_oo, V_RK, hRK_oo, hLK_max, hRK_min, lt_of_le_of_lt hRK_le34 h34,
      lt_of_lt_of_le h58 hLK_ge58, ?_⟩
    intro h hlo hhi
    have hcontA : ContinuousOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-64) (-58)) :=
      hcont1.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
    have hcontB : ContinuousOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-58) (-34)) :=
      hcont1.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    have hcontC : ContinuousOn (napHNull baselineParams (-64) 0 0) (Set.Icc (-34) (-22)) :=
      hcont2.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    have hLB_in : h ∈ Set.Icc (napHNull baselineParams (-64) 0 0 (-64))
        (napHNull baselineParams (-64) 0 0 (-58)) := ⟨by linarith, by linarith⟩
    have hMB_in : h ∈ Set.Icc (napHNull baselineParams (-64) 0 0 (-34))
        (napHNull baselineParams (-64) 0 0 (-58)) := ⟨by linarith, by linarith⟩
    have hRB_in : h ∈ Set.Icc (napHNull baselineParams (-64) 0 0 (-34))
        (napHNull baselineParams (-64) 0 0 (-22)) := ⟨by linarith, by linarith⟩
    obtain ⟨V_LB, hLB_mem, hLB_eq⟩ := intermediate_value_Icc (by norm_num : (-64 : ℝ) ≤ -58) hcontA hLB_in
    obtain ⟨V_MB, hMB_mem, hMB_eq⟩ := intermediate_value_Icc' (by norm_num : (-58 : ℝ) ≤ -34) hcontB hMB_in
    obtain ⟨V_RB, hRB_mem, hRB_eq⟩ := intermediate_value_Icc (by norm_num : (-34 : ℝ) ≤ -22) hcontC hRB_in
    have hLB_lt : V_LB < baselineParams.ENa := by linarith [hLB_mem.2, hENa]
    have hMB_lt : V_MB < baselineParams.ENa := by linarith [hMB_mem.2, hENa]
    have hRB_lt : V_RB < baselineParams.ENa := by linarith [hRB_mem.2, hENa]
    refine ⟨V_LB, V_MB, V_RB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_ne hLB_mem.1 (by intro heq; rw [← heq] at hLB_eq; linarith)
    · exact lt_of_le_of_ne hLB_mem.2 (by intro heq; rw [heq] at hLB_eq; linarith)
    · exact lt_of_le_of_ne hMB_mem.1 (by intro heq; rw [← heq] at hMB_eq; linarith)
    · exact lt_of_le_of_ne hMB_mem.2 (by intro heq; rw [heq] at hMB_eq; linarith)
    · exact lt_of_le_of_ne hRB_mem.1 (by intro heq; rw [← heq] at hRB_eq; linarith)
    · exact lt_of_le_of_ne hRB_mem.2 (by intro heq; rw [heq] at hRB_eq; linarith)
    · rw [napFastCurrent_factor baselineParams (V := V_LB) hg5 hLB_lt, hLB_eq, sub_self, mul_zero]
    · rw [napFastCurrent_factor baselineParams (V := V_MB) hg5 hMB_lt, hMB_eq, sub_self, mul_zero]
    · rw [napFastCurrent_factor baselineParams (V := V_RB) hg5 hRB_lt, hRB_eq, sub_self, mul_zero]
  · have ⟨h58, h46_lo, _, _, h40_hi, h22⟩ := napHNull_hyper_vals
    have hg5 : 0 < hypercapnia1to1Params.gNaP := by norm_num [hypercapnia1to1Params, mkRubinParams]
    have hENa : (-22 : ℝ) < hypercapnia1to1Params.ENa := by norm_num [hypercapnia1to1Params, mkRubinParams]
    have hcont1 : ContinuousOn (napHNull hypercapnia1to1Params (-64) (4 / 10) 0) (Set.Icc (-58) (-40)) :=
      continuousOn_napHNull hypercapnia1to1Params (-64) (4 / 10) 0 hg5 (by linarith)
    have hcont2 : ContinuousOn (napHNull hypercapnia1to1Params (-64) (4 / 10) 0) (Set.Icc (-46) (-22)) :=
      continuousOn_napHNull hypercapnia1to1Params (-64) (4 / 10) 0 hg5 hENa
    obtain ⟨V_LK, hLK_mem, hLK_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-58 : ℝ) ≤ -40)) hcont1
    obtain ⟨V_RK, hRK_mem, hRK_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (-46 : ℝ) ≤ -22)) hcont2
    have hLK_ge46 : napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-46) ≤
        napHNull hypercapnia1to1Params (-64) (4 / 10) 0 V_LK :=
      hLK_max ⟨by norm_num, by norm_num⟩
    have hRK_le40 : napHNull hypercapnia1to1Params (-64) (4 / 10) 0 V_RK ≤
        napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-40) :=
      hRK_min ⟨by norm_num, by norm_num⟩
    have hLK_oo : V_LK ∈ Set.Ioo (-58 : ℝ) (-40) := by
      refine ⟨lt_of_le_of_ne hLK_mem.1 ?_, lt_of_le_of_ne hLK_mem.2 ?_⟩
      · intro heq; rw [← heq] at hLK_ge46; linarith
      · intro heq; rw [heq] at hLK_ge46; linarith
    have hRK_oo : V_RK ∈ Set.Ioo (-46 : ℝ) (-22) := by
      refine ⟨lt_of_le_of_ne hRK_mem.1 ?_, lt_of_le_of_ne hRK_mem.2 ?_⟩
      · intro heq; rw [← heq] at hRK_le40; linarith
      · intro heq; rw [heq] at hRK_le40; linarith
    exact ⟨V_LK, hLK_oo, V_RK, hRK_oo, hLK_max, hRK_min,
      by linarith, lt_of_lt_of_le h46_lo hLK_ge46⟩
  · intro hg0 hgE hc35 hd3 s hs hV4
    change (-I_NaP P (s.V 4) s.h5 - I_K P (s.V 4) - I_L P 4 (s.V 4) -
      I_SynE P s.V 4 - I_SynI P s.V 4) / P.C < 0
    have hNaP0 : I_NaP P (s.V 4) s.h5 = 0 := by unfold I_NaP; rw [hg0]; ring
    have hEK_V4 : P.EK < s.V 4 := by
      linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin]
    have hI_K : 0 ≤ I_K P (s.V 4) := by
      unfold I_K
      exact mul_nonneg (mul_nonneg P.hgK (pow_nonneg (boltzmann_pos _ _ _).le 4)) (by linarith)
    have hI_SynI : 0 ≤ I_SynI P s.V 4 := by
      unfold I_SynI
      exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 4))
        (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin])
    have hE_Vmin : 0 < P.ESynE - P.Vmin := by linarith [P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]
    unfold riluzolePassiveThreshold at hd3
    have hden : 0 < P.gSynE * P.c35 * (P.ESynE - P.Vmin) := mul_pos (mul_pos hgE hc35) hE_Vmin
    rw [lt_div_iff₀ hden] at hd3
    have hI_LE : 0 < I_L P 4 (s.V 4) + I_SynE P s.V 4 := by
      unfold I_L RespParams.EL I_SynE excConductance
      simp only [ite_true]
      have hV4_diff : 0 ≤ s.V 4 - P.Vmin := by linarith
      have hcond : 0 < P.gL + P.gSynE * (P.c35 * P.d3) := by
        nlinarith [P.hgL, P.hd3]
      nlinarith
    exact div_neg_of_neg_of_pos (by linarith) P.hC

/-! ### Theorem 4: Normocapnic Silencing, Core CPG Decoupling & Hypercapnic Fixed-Point Shift -/

private lemma hInf_bounds_test_points :
    (1 / 2 : ℝ) < hInfNaP baselineParams (-64) ∧
    hInfNaP baselineParams (-58) < 63 / 100 ∧
    26 / 100 < hInfNaP baselineParams (-46) ∧
    hInfNaP baselineParams (-40) < 19 / 100 := by
  have hanti : StrictAnti (hInfNaP baselineParams) :=
    boltzmann_strictAnti_of_pos baselineParams.hkhNaP
  have ⟨hl, hu⟩ := exp_one_bounds
  have ⟨hhl, hhu⟩ := exp_half_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h55 : hInfNaP baselineParams (-55) = 1 / 2 := by
      unfold hInfNaP baselineParams mkRubinParams
      exact boltzmann_at_half (-55) 10
    rw [← h55]
    exact hanti (by norm_num : (-64 : ℝ) < -55)
  · have hlt : hInfNaP baselineParams (-58) < hInfNaP baselineParams (-60) :=
      hanti (by norm_num : (-60 : ℝ) < -58)
    have h60 : hInfNaP baselineParams (-60) < 63 / 100 := by
      unfold hInfNaP boltzmann baselineParams mkRubinParams
      have hexp : ((-60 : ℝ) - (-55)) / 10 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.exp_neg]
      have hinv : (100 / 165 : ℝ) < (Real.exp (1 / 2))⁻¹ :=
        lt_inv_of_mul_lt (Real.exp_pos _) (by nlinarith)
      have hp : 0 < 1 + (Real.exp (1 / 2))⁻¹ := by positivity
      exact inv_lt_of_one_lt_mul hp (by nlinarith)
    exact lt_trans hlt h60
  · have hgt : hInfNaP baselineParams (-45) < hInfNaP baselineParams (-46) :=
      hanti (by norm_num : (-46 : ℝ) < -45)
    have h45 : (26 / 100 : ℝ) < hInfNaP baselineParams (-45) := by
      unfold hInfNaP boltzmann baselineParams mkRubinParams
      have hexp : ((-45 : ℝ) - (-55)) / 10 = 1 := by norm_num
      rw [hexp]
      have hp : 0 < 1 + Real.exp 1 := by linarith
      exact lt_inv_of_mul_lt hp (by nlinarith)
    exact lt_trans h45 hgt
  · unfold hInfNaP boltzmann baselineParams mkRubinParams
    have hexp : ((-40 : ℝ) - (-55)) / 10 = 1 + 1 / 2 := by norm_num
    rw [hexp, Real.exp_add]
    have hp : 0 < 1 + Real.exp 1 * Real.exp (1 / 2) := by positivity
    exact inv_lt_of_one_lt_mul hp (by nlinarith)

/-- **Suite 4 (Secs. 3.1-3.2, Figs. 1b, 4, 5)**:
    Proves exact decoupling of the 4-population core BotC/pre-BotC CPG whenever late-E is
    subthreshold (`V_5 <= V_min`), proves the exact fixed-point bifurcation across `V_min = -50 mV`
    from normocapnic subthreshold LB (`V* in (-64, -58)`) to uninhibited hypercapnic suprathreshold
    MB (`V* in (-46, -40)`) and back to subthreshold LB (`V* in (-64, -58)`) under early-I
    inhibition (`inh_5 = 0.025`), and certifies the exact passive threshold `49/625 + (3/10) * inh_5`. -/
theorem solution_normocapnic_silencing_and_hypercapnic_recruitment :
    -- (a) Exact core CPG decoupling when late-E is silent (V_5 <= V_min)
    (∀ (P1 P2 : RespParams) (s1 s2 : RespState),
      (∀ i : Fin 4, s1.V ⟨i.val, by omega⟩ = s2.V ⟨i.val, by omega⟩) →
      s1.h1 = s2.h1 → s1.m2 = s2.m2 → s1.m3 = s2.m3 → s1.m4 = s2.m4 →
      s1.V 4 ≤ P1.Vmin → s2.V 4 ≤ P1.Vmin →
      P2 = { P1 with d3 := P2.d3, hd3 := P2.hd3 } →
      (∀ i : Fin 4, dV_dt P1 s1 ⟨i.val, by omega⟩ = dV_dt P2 s2 ⟨i.val, by omega⟩) ∧
      dh1_dt P1 s1 = dh1_dt P2 s2 ∧
      dm2_dt P1 s1 = dm2_dt P2 s2 ∧
      dm3_dt P1 s1 = dm3_dt P2 s2 ∧
      dm4_dt P1 s1 = dm4_dt P2 s2) ∧
    -- (b) Normocapnia (d_3 = 0, inh_5 = 0): resting equilibrium strictly subthreshold on LB
    (∃ Vstar ∈ Set.Ioo (-64 : ℝ) (-58),
      Vstar < baselineParams.Vmin ∧
      napHNull baselineParams (-64) 0 0 Vstar = hInfNaP baselineParams Vstar) ∧
    -- (c) Hypercapnia uninhibited (d_3 = 0.04, inh_5 = 0): equilibrium shifts suprathreshold (> V_min)
    (∃ Vstar ∈ Set.Ioo (-46 : ℝ) (-40),
      hypercapnia1to1Params.Vmin < Vstar ∧
      napHNull hypercapnia1to1Params (-64) (4 / 10) 0 Vstar = hInfNaP hypercapnia1to1Params Vstar) ∧
    -- (d) Hypercapnia with inspiratory inhibition (d_3 = 0.04, inh_5 = 0.025): pulled back below V_min
    (∃ Vstar ∈ Set.Ioo (-64 : ℝ) (-58),
      Vstar < hypercapnia1to1Params.Vmin ∧
      napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10) Vstar = hInfNaP hypercapnia1to1Params Vstar) ∧
    -- (e) Exact passive depolarization threshold (g_NaP = 0) vs. inhibition: d_3 = 49/625 + 3 * inh_5
    (∀ inh5 d3 : ℝ,
      -(28 / 10 : ℝ) * ((-50 : ℝ) - (-64)) - 10 * d3 * (-50 - 0) - 60 * inh5 * (-50 - (-75)) > 0 ↔
      d3 > 49 / 625 + 3 * inh5) := by
  have ⟨hh64, hh58, hh46, hh40⟩ := hInf_bounds_test_points
  have ⟨hn64, hn58, _, _⟩ := napHNull_normo_vals
  have ⟨_, _, hh_46hi, hh_40lo, _, _⟩ := napHNull_hyper_vals
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P1 P2 s1 s2 hVcore hh1 hm2 hm3 hm4 hV4_1 hV4_2 hP2
    have hV0 : s1.V 0 = s2.V 0 := hVcore ⟨0, by omega⟩
    have hV1 : s1.V 1 = s2.V 1 := hVcore ⟨1, by omega⟩
    have hV2 : s1.V 2 = s2.V 2 := hVcore ⟨2, by omega⟩
    have hV3 : s1.V 3 = s2.V 3 := hVcore ⟨3, by omega⟩
    have hf4_1 : outputF P1.Vmin P1.Vmax (s1.V 4) = 0 := by
      unfold outputF
      rcases lt_or_eq_of_le hV4_1 with hlt | heq
      · rw [if_pos hlt]
      · rw [heq, if_neg (lt_irrefl _), if_pos P1.hVmin_lt_Vmax, sub_self, zero_div]
    have hf4_2 : outputF P1.Vmin P1.Vmax (s2.V 4) = 0 := by
      unfold outputF
      rcases lt_or_eq_of_le hV4_2 with hlt | heq
      · rw [if_pos hlt]
      · rw [heq, if_neg (lt_irrefl _), if_pos P1.hVmin_lt_Vmax, sub_self, zero_div]
    have hinh : ∀ k : Fin 4,
        inhInput P1 s1.V ⟨k.val, by omega⟩ = inhInput P2 s2.V ⟨k.val, by omega⟩ := by
      intro k
      rw [hP2]
      unfold inhInput
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      simp [P1.hb_exc0, P1.hb_exc4, hV1, hV2, hV3]
    have hexc : ∀ k : Fin 4,
        excConductance P1 s1.V ⟨k.val, by omega⟩ = excConductance P2 s2.V ⟨k.val, by omega⟩ := by
      intro k
      rw [hP2]
      fin_cases k
      · simp [excConductance, hf4_1, hf4_2]
      · simp [excConductance, hV0]
      · simp [excConductance]
      · simp [excConductance]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hk_inh := hinh k
      have hk_exc := hexc k
      rw [hP2] at hk_inh hk_exc ⊢
      fin_cases k
      · have hk_exc' : excConductance P1 s1.V 0 =
            excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 0 := hk_exc
        have hk_inh' : inhInput P1 s1.V 0 =
            inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 0 := hk_inh
        change (-I_NaP P1 (s1.V 0) s1.h1 - I_K P1 (s1.V 0) - I_L P1 0 (s1.V 0) -
          excConductance P1 s1.V 0 * (s1.V 0 - P1.ESynE) -
          P1.gSynI * inhInput P1 s1.V 0 * (s1.V 0 - P1.ESynI)) / P1.C =
          (-I_NaP P1 (s2.V 0) s2.h1 - I_K P1 (s2.V 0) - I_L P1 0 (s2.V 0) -
          excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 0 * (s2.V 0 - P1.ESynE) -
          P1.gSynI * inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 0 * (s2.V 0 - P1.ESynI)) / P1.C
        rw [hV0, hh1, hk_exc', hk_inh']
      · have hk_exc' : excConductance P1 s1.V 1 =
            excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 1 := hk_exc
        have hk_inh' : inhInput P1 s1.V 1 =
            inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 1 := hk_inh
        change (-I_AD P1 (s1.V 1) s1.m2 - I_L P1 1 (s1.V 1) -
          excConductance P1 s1.V 1 * (s1.V 1 - P1.ESynE) -
          P1.gSynI * inhInput P1 s1.V 1 * (s1.V 1 - P1.ESynI)) / P1.C =
          (-I_AD P1 (s2.V 1) s2.m2 - I_L P1 1 (s2.V 1) -
          excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 1 * (s2.V 1 - P1.ESynE) -
          P1.gSynI * inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 1 * (s2.V 1 - P1.ESynI)) / P1.C
        rw [hV1, hm2, hk_exc', hk_inh']
      · have hk_exc' : excConductance P1 s1.V 2 =
            excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 2 := hk_exc
        have hk_inh' : inhInput P1 s1.V 2 =
            inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 2 := hk_inh
        change (-I_AD P1 (s1.V 2) s1.m3 - I_L P1 2 (s1.V 2) -
          excConductance P1 s1.V 2 * (s1.V 2 - P1.ESynE) -
          P1.gSynI * inhInput P1 s1.V 2 * (s1.V 2 - P1.ESynI)) / P1.C =
          (-I_AD P1 (s2.V 2) s2.m3 - I_L P1 2 (s2.V 2) -
          excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 2 * (s2.V 2 - P1.ESynE) -
          P1.gSynI * inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 2 * (s2.V 2 - P1.ESynI)) / P1.C
        rw [hV2, hm3, hk_exc', hk_inh']
      · have hk_exc' : excConductance P1 s1.V 3 =
            excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 3 := hk_exc
        have hk_inh' : inhInput P1 s1.V 3 =
            inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 3 := hk_inh
        change (-I_AD P1 (s1.V 3) s1.m4 - I_L P1 3 (s1.V 3) -
          excConductance P1 s1.V 3 * (s1.V 3 - P1.ESynE) -
          P1.gSynI * inhInput P1 s1.V 3 * (s1.V 3 - P1.ESynI)) / P1.C =
          (-I_AD P1 (s2.V 3) s2.m4 - I_L P1 3 (s2.V 3) -
          excConductance { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 3 * (s2.V 3 - P1.ESynE) -
          P1.gSynI * inhInput { P1 with d3 := P2.d3, hd3 := P2.hd3 } s2.V 3 * (s2.V 3 - P1.ESynI)) / P1.C
        rw [hV3, hm4, hk_exc', hk_inh']
    · rw [hP2]; simp [dh1_dt, hInfNaP, tauHNaP, hV0, hh1]
    · rw [hP2]; simp [dm2_dt, hV1, hm2]
    · rw [hP2]; simp [dm3_dt, hV2, hm3]
    · rw [hP2]; simp [dm4_dt, hV3, hm4]
  · let g : ℝ → ℝ := fun V => napHNull baselineParams (-64) 0 0 V - hInfNaP baselineParams V
    have hcont : ContinuousOn g (Set.Icc (-64) (-58)) :=
      (continuousOn_napHNull baselineParams (-64) 0 0 (by norm_num [baselineParams, mkRubinParams])
        (by norm_num [baselineParams, mkRubinParams])).sub
        (continuous_boltzmann baselineParams.VhNaP baselineParams.khNaP).continuousOn
    have hg64 : g (-64) < 0 := by dsimp [g]; linarith
    have hg58 : 0 < g (-58) := by dsimp [g]; linarith
    obtain ⟨Vstar, hmem, heq⟩ :=
      intermediate_value_Icc (by norm_num : (-64 : ℝ) ≤ -58) hcont ⟨hg64.le, hg58.le⟩
    have hoo : Vstar ∈ Set.Ioo (-64 : ℝ) (-58) :=
      ⟨lt_of_le_of_ne hmem.1 (by intro h; rw [← h] at heq; linarith),
       lt_of_le_of_ne hmem.2 (by intro h; rw [h] at heq; linarith)⟩
    exact ⟨Vstar, hoo, by change Vstar < -50; linarith [hoo.2], sub_eq_zero.mp heq⟩
  · let g : ℝ → ℝ := fun V =>
      napHNull hypercapnia1to1Params (-64) (4 / 10) 0 V - hInfNaP hypercapnia1to1Params V
    have hcont : ContinuousOn g (Set.Icc (-46) (-40)) :=
      (continuousOn_napHNull hypercapnia1to1Params (-64) (4 / 10) 0
        (by norm_num [hypercapnia1to1Params, mkRubinParams])
        (by norm_num [hypercapnia1to1Params, mkRubinParams])).sub
        (continuous_boltzmann hypercapnia1to1Params.VhNaP hypercapnia1to1Params.khNaP).continuousOn
    have hg46 : g (-46) < 0 := by
      dsimp [g]; change napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-46) -
        hInfNaP baselineParams (-46) < 0; linarith
    have hg40 : 0 < g (-40) := by
      dsimp [g]; change 0 < napHNull hypercapnia1to1Params (-64) (4 / 10) 0 (-40) -
        hInfNaP baselineParams (-40); linarith
    obtain ⟨Vstar, hmem, heq⟩ :=
      intermediate_value_Icc (by norm_num : (-46 : ℝ) ≤ -40) hcont ⟨hg46.le, hg40.le⟩
    have hoo : Vstar ∈ Set.Ioo (-46 : ℝ) (-40) :=
      ⟨lt_of_le_of_ne hmem.1 (by intro h; rw [← h] at heq; linarith),
       lt_of_le_of_ne hmem.2 (by intro h; rw [h] at heq; linarith)⟩
    exact ⟨Vstar, hoo, by change (-50 : ℝ) < Vstar; linarith [hoo.1], sub_eq_zero.mp heq⟩
  · let g : ℝ → ℝ := fun V =>
      napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10) V - hInfNaP hypercapnia1to1Params V
    have hcont : ContinuousOn g (Set.Icc (-64) (-58)) :=
      (continuousOn_napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10)
        (by norm_num [hypercapnia1to1Params, mkRubinParams])
        (by norm_num [hypercapnia1to1Params, mkRubinParams])).sub
        (continuous_boltzmann hypercapnia1to1Params.VhNaP hypercapnia1to1Params.khNaP).continuousOn
    have hmK64 : mK baselineParams (-64) < 1 / 1000 :=
      lt_trans (boltzmann_strictMono_of_neg baselineParams.hkmK (by norm_num : (-64 : ℝ) < -58)) mK_at_neg58_lt
    have h64_neg : napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10) (-64) < 0 := by
      unfold napHNull
      change (5 * (mK baselineParams (-64)) ^ 4 * (-64 - (-85)) + 28 / 10 * (-64 - (-64)) +
        4 / 10 * (-64 - 0) + 15 / 10 * (-64 - (-75))) /
        (5 * mNaP baselineParams (-64) * (50 - (-64))) < 0
      have hden : 0 < 5 * mNaP baselineParams (-64) * (50 - (-64)) := by
        nlinarith [mNaP_at_neg64_gt]
      rw [div_lt_iff₀ hden]
      have h4 : (mK baselineParams (-64)) ^ 4 < (1 / 1000 : ℝ) ^ 4 := by
        have hp : 0 ≤ mK baselineParams (-64) := (boltzmann_pos _ _ _).le
        gcongr
      nlinarith
    have h58_gt : 74 / 100 < napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10) (-58) := by
      unfold napHNull
      change 74 / 100 < (5 * (mK baselineParams (-58)) ^ 4 * (-58 - (-85)) + 28 / 10 * (-58 - (-64)) +
        4 / 10 * (-58 - 0) + 15 / 10 * (-58 - (-75))) /
        (5 * mNaP baselineParams (-58) * (50 - (-58)))
      have hm58 := mNaP_at_neg58_bounds
      rw [lt_div_iff₀ (by nlinarith)]
      have h4 : 0 ≤ (mK baselineParams (-58)) ^ 4 := pow_nonneg (boltzmann_pos _ _ _).le 4
      nlinarith
    have hg64 : g (-64) < 0 := by
      dsimp [g]; change napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10) (-64) -
        hInfNaP baselineParams (-64) < 0; linarith
    have hg58 : 0 < g (-58) := by
      dsimp [g]; change 0 < napHNull hypercapnia1to1Params (-64) (4 / 10) (15 / 10) (-58) -
        hInfNaP baselineParams (-58); linarith
    obtain ⟨Vstar, hmem, heq⟩ :=
      intermediate_value_Icc (by norm_num : (-64 : ℝ) ≤ -58) hcont ⟨hg64.le, hg58.le⟩
    have hoo : Vstar ∈ Set.Ioo (-64 : ℝ) (-58) :=
      ⟨lt_of_le_of_ne hmem.1 (by intro h; rw [← h] at heq; linarith),
       lt_of_le_of_ne hmem.2 (by intro h; rw [h] at heq; linarith)⟩
    exact ⟨Vstar, hoo, by change Vstar < -50; linarith [hoo.2], sub_eq_zero.mp heq⟩
  · intro inh5 d3; constructor <;> intro h <;> linarith

/-! ### Theorem 5: Hypercapnic Hypoxia, Pontine Drive Suppression & Half-Center Switching -/

/-- **Suite 5 (Eqs. 2, 8, 9, 11, 14, Sec. 3.3, Figs. 7-8)**:
    Proves the exact pontine silencing threshold `d_1 <= 28/165` for post-I (`i = 3`), proves
    that complete pontine removal (`d_1 = 0`) globally exponentially silences post-I into
    `[-85, -60]` with rate `>= g_L / C = 7/50 ms⁻¹` (shutting off all post-I inhibition across
    the network), proves hypoxia-induced aug-E disinhibition (`V_eq,4 = -1680/71 > -24 mV`),
    and proves mutually inhibitory early-I / post-I winner-take-all switching and release. -/
theorem solution_pontine_suppression_hypoxia_and_half_center_switching :
    -- (a) General pontine silencing threshold for post-I (c_23 = 0)
    (∀ P : RespParams, P.c2 2 = 0 → 0 < P.gSynE → 0 < P.c1 2 →
      P.d1 ≤ pontineSilenceThreshold P →
      ∀ s : RespState, InPhysBox P s →
        (s.V 2 = P.Vmin → dV_dt P s 2 ≤ 0) ∧
        (P.Vmin < s.V 2 → dV_dt P s 2 < 0)) ∧
    -- (b) Complete pontine removal (d_1 = 0): exponential post-I silencing below E_L3 = -60 mV
    (∀ s : RespState, InPhysBox hypoxiaPontineZeroParams s →
      I_SynE hypoxiaPontineZeroParams s.V 2 = 0 ∧
      (hypoxiaPontineZeroParams.ELcore < s.V 2 →
        dV_dt hypoxiaPontineZeroParams s 2 ≤
          -(hypoxiaPontineZeroParams.gL / hypoxiaPontineZeroParams.C) *
            (s.V 2 - hypoxiaPontineZeroParams.ELcore) ∧
        dV_dt hypoxiaPontineZeroParams s 2 < 0)) ∧
    -- (c) Aug-E disinhibition at d_1 = 0, d_2 = 1 (f_2 = f_3 = 0, m_4 = 0)
    (adaptiveVeq hypoxiaPontineZeroParams (-60) (43 / 10) 0 0 = -1680 / 71 ∧
     hypoxiaPontineZeroParams.Vmin < adaptiveVeq hypoxiaPontineZeroParams (-60) (43 / 10) 0 0) ∧
    -- (d) Early-I / post-I winner-take-all mutual inhibition & release thresholds at baseline
    (adaptiveVeq baselineParams (-60) (33 / 10) (60 * (2 / 10)) 0 = -10680 / 181 ∧
     adaptiveVeq baselineParams (-60) (33 / 10) (60 * (2 / 10)) 0 < baselineParams.Vmin ∧
     adaptiveVeq baselineParams (-60) (25 / 10) (60 * (15 / 100)) 0 = -8430 / 143 ∧
     adaptiveVeq baselineParams (-60) (25 / 10) (60 * (15 / 100)) 0 < baselineParams.Vmin ∧
     (∀ inh3, 0 ≤ inh3 →
       (baselineParams.Vmin < adaptiveVeq baselineParams (-60) (33 / 10) (60 * inh3) 0 ↔
        inh3 < 137 / 1500))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hc23 hgE hc13 hd1 s hs
    rcases hs with ⟨_, _, _, ⟨hm3_lo, _⟩, _, _⟩
    have hE_Vmin : 0 < P.ESynE - P.Vmin := by linarith [P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]
    have hden : 0 < P.gSynE * P.c1 2 * (P.ESynE - P.Vmin) := mul_pos (mul_pos hgE hc13) hE_Vmin
    unfold pontineSilenceThreshold at hd1
    rw [le_div_iff₀ hden] at hd1
    have hEL2 : P.EL 2 = P.ELcore := by simp [RespParams.EL]
    constructor
    · intro hV2
      change (-I_AD P (s.V 2) s.m3 - I_L P 2 (s.V 2) - I_SynE P s.V 2 - I_SynI P s.V 2) / P.C ≤ 0
      have hI_AD : 0 ≤ I_AD P P.Vmin s.m3 := by
        unfold I_AD
        exact mul_nonneg (mul_nonneg P.hgAD hm3_lo)
          (by linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin])
      have hI_SynI : 0 ≤ I_SynI P s.V 2 := by
        unfold I_SynI; rw [hV2]
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 2))
          (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin])
      have hI_LE : 0 ≤ I_L P 2 P.Vmin + I_SynE P s.V 2 := by
        unfold I_L I_SynE excConductance
        rw [hV2, hEL2]
        change 0 ≤ P.gL * (P.Vmin - P.ELcore) +
          P.gSynE * (P.c1 2 * P.d1 + P.c2 2 * P.d2) * (P.Vmin - P.ESynE)
        rw [hc23, zero_mul, add_zero]
        nlinarith
      rw [hV2]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) P.hC.le
    · intro hV2
      change (-I_AD P (s.V 2) s.m3 - I_L P 2 (s.V 2) - I_SynE P s.V 2 - I_SynI P s.V 2) / P.C < 0
      have hI_AD : 0 ≤ I_AD P (s.V 2) s.m3 := by
        unfold I_AD
        exact mul_nonneg (mul_nonneg P.hgAD hm3_lo)
          (by linarith [P.hEK_lt_ESynI, P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin])
      have hI_SynI : 0 ≤ I_SynI P s.V 2 := by
        unfold I_SynI
        exact mul_nonneg (mul_nonneg P.hgSynI (inhInput_nonneg P s.V 2))
          (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin])
      have hI_LE : 0 < I_L P 2 (s.V 2) + I_SynE P s.V 2 := by
        unfold I_L I_SynE excConductance
        rw [hEL2]
        change 0 < P.gL * (s.V 2 - P.ELcore) +
          P.gSynE * (P.c1 2 * P.d1 + P.c2 2 * P.d2) * (s.V 2 - P.ESynE)
        rw [hc23, zero_mul, add_zero]
        have hcond : 0 < P.gL + P.gSynE * (P.c1 2 * P.d1) := by
          nlinarith [P.hgL, P.hd1]
        nlinarith
      exact div_neg_of_neg_of_pos (by linarith) P.hC
  · intro s hs
    rcases hs with ⟨_, _, _, ⟨hm3_lo, _⟩, _, _⟩
    have hE0 : I_SynE hypoxiaPontineZeroParams s.V 2 = 0 := by
      unfold I_SynE excConductance hypoxiaPontineZeroParams mkRubinParams baselineC2
      simp
    refine ⟨hE0, ?_⟩
    intro hV2
    have hI_AD : 0 ≤ I_AD hypoxiaPontineZeroParams (s.V 2) s.m3 := by
      unfold I_AD
      exact mul_nonneg (mul_nonneg hypoxiaPontineZeroParams.hgAD hm3_lo)
        (by linarith [hypoxiaPontineZeroParams.hEK_lt_ESynI, hypoxiaPontineZeroParams.hESynI_lt_EL5,
          hypoxiaPontineZeroParams.hEL5_le_ELcore])
    have hI_SynI : 0 ≤ I_SynI hypoxiaPontineZeroParams s.V 2 := by
      unfold I_SynI
      exact mul_nonneg
        (mul_nonneg hypoxiaPontineZeroParams.hgSynI (inhInput_nonneg hypoxiaPontineZeroParams s.V 2))
        (by linarith [hypoxiaPontineZeroParams.hESynI_lt_EL5, hypoxiaPontineZeroParams.hEL5_le_ELcore])
    have hEL2 : hypoxiaPontineZeroParams.EL 2 = hypoxiaPontineZeroParams.ELcore := by
      simp [RespParams.EL]
    have hstep : dV_dt hypoxiaPontineZeroParams s 2 ≤
        -(hypoxiaPontineZeroParams.gL / hypoxiaPontineZeroParams.C) *
          (s.V 2 - hypoxiaPontineZeroParams.ELcore) := by
      change (-I_AD hypoxiaPontineZeroParams (s.V 2) s.m3 - I_L hypoxiaPontineZeroParams 2 (s.V 2) -
        I_SynE hypoxiaPontineZeroParams s.V 2 - I_SynI hypoxiaPontineZeroParams s.V 2) /
          hypoxiaPontineZeroParams.C ≤ _
      rw [hE0]
      unfold I_L
      rw [hEL2]
      have hC := hypoxiaPontineZeroParams.hC
      rw [div_le_iff₀ hC]
      have : -(hypoxiaPontineZeroParams.gL / hypoxiaPontineZeroParams.C) *
          (s.V 2 - hypoxiaPontineZeroParams.ELcore) * hypoxiaPontineZeroParams.C =
          -hypoxiaPontineZeroParams.gL * (s.V 2 - hypoxiaPontineZeroParams.ELcore) := by
        field_simp [hC.ne']
      linarith
    have hneg : -(hypoxiaPontineZeroParams.gL / hypoxiaPontineZeroParams.C) *
        (s.V 2 - hypoxiaPontineZeroParams.ELcore) < 0 := by
      have hq : 0 < hypoxiaPontineZeroParams.gL / hypoxiaPontineZeroParams.C :=
        div_pos hypoxiaPontineZeroParams.hgL hypoxiaPontineZeroParams.hC
      nlinarith
    exact ⟨hstep, lt_of_le_of_lt hstep hneg⟩
  · constructor
    · unfold adaptiveVeq adaptiveTotalCond hypoxiaPontineZeroParams mkRubinParams; norm_num
    · unfold adaptiveVeq adaptiveTotalCond hypoxiaPontineZeroParams mkRubinParams; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold adaptiveVeq adaptiveTotalCond baselineParams mkRubinParams; norm_num
    · unfold adaptiveVeq adaptiveTotalCond baselineParams mkRubinParams; norm_num
    · unfold adaptiveVeq adaptiveTotalCond baselineParams mkRubinParams; norm_num
    · unfold adaptiveVeq adaptiveTotalCond baselineParams mkRubinParams; norm_num
    · intro inh3 hinh
      have hiff := adaptiveVeq_gt_Vmin_iff baselineParams (ELi := -60) (gE := 33 / 10)
        (gI := 60 * inh3) (m := 0) (by norm_num) (by linarith) le_rfl
      rw [hiff]
      unfold adaptiveGIOn baselineParams mkRubinParams
      constructor <;> intro h <;> linarith

/-! ### Theorem 6: Opioid Quantal Slowing & 2D Slow-Fast Jacobian Stability / Hopf Criteria -/

/-- **Suite 6 (Eqs. 1, 2, 7, 8, 13, 14, Sec. 3.4, Figs. 9-10)**:
    (1) Proves the opioid pre-BotC depression (`g_SynEPre` reduction) escape-vs-recruitment
    dichotomy for early-I, showing late-E -> pre-I/I synaptic excitation amplifies drive by
    `54/19 > 2.84x` at `d_1 = 0.4` and creates a concrete recruitment window (`73/27 < 6.5 < 146/19`,
    i.e. `2.704 < 6.5 < 7.684` nS at `inh_2 = 0.03`);
    (2) Proves the Global No-Hopf / No-Saddle-Node Theorem (`tr < 0`, `det > 0`) for every isolated
    adaptive BotC/pre-BotC neuron (`i in {2, 3, 4}`);
    (3) Proves by `HasDerivAt` the exact slope-to-Jacobian law for `I_NaP` pacemakers (`i in {1, 5}`),
    yielding exact geometric criteria for fast knees (`h_null' = 0`), LB/RB stability (`h_null' >= 0`),
    2D saddle-node (`h_null' = h_inf'`), and Andronov-Hopf bifurcation on MB. -/
theorem solution_opioid_quantal_slowing_and_2d_jacobian_stability (P : RespParams) :
    -- (a) Opioid pre-BotC escape vs. recruitment dichotomy (Section 3.4, Fig. 9)
    (∀ inh2 f1, 0 ≤ inh2 → 0 < P.a12 → 0 < f1 → 0 < P.c1 1 * P.d1 + P.c2 1 * P.d2 →
      (P.Vmin < adaptiveVeq P P.ELcore (P.gSynEPre * (P.c1 1 * P.d1 + P.c2 1 * P.d2))
          (P.gSynI * inh2) 0 ↔
        opioidEscThreshold P inh2 < P.gSynEPre) ∧
      opioidRecruitThreshold P inh2 f1 < opioidEscThreshold P inh2) ∧
    -- (b) Concrete Fig. 9d witness (d_1 = 0.4, g_SynEPre = 6.5, inh_2 = 0.03):
    --     autonomous escape fails (6.5 < 146/19 = 7.684) while pre-I recruitment succeeds (73/27 = 2.704 < 6.5)
    ((opioidSlowingParams.a12 + opioidSlowingParams.c1 1 * opioidSlowingParams.d1 +
        opioidSlowingParams.c2 1 * opioidSlowingParams.d2) /
      (opioidSlowingParams.c1 1 * opioidSlowingParams.d1 +
        opioidSlowingParams.c2 1 * opioidSlowingParams.d2) = 54 / 19 ∧
     opioidRecruitThreshold opioidSlowingParams (3 / 100) 1 < opioidSlowingParams.gSynEPre ∧
     opioidSlowingParams.gSynEPre < opioidEscThreshold opioidSlowingParams (3 / 100)) ∧
    -- (c) Global No-Hopf / No-Saddle-Node Theorem for all adaptive neurons (i in {2, 3, 4})
    (∀ gE gI m V fPrime, 0 ≤ gE → 0 ≤ gI → 0 ≤ m → P.EK ≤ V → 0 ≤ fPrime →
      adaptiveJacTrace P gE gI m ≤ -P.gL / P.C - 1 / P.tauAD ∧
      adaptiveJacTrace P gE gI m < 0 ∧
      P.gL / (P.C * P.tauAD) ≤ adaptiveJacDet P gE gI m V fPrime ∧
      0 < adaptiveJacDet P gE gI m V fPrime) ∧
    -- (d) Exact HasDerivAt nullcline-slope identity for I_NaP pacemakers (i in {1, 5})
    (0 < P.gNaP → ∀ ELi gE gI V hNullPrime, V < P.ENa →
      HasDerivAt (napHNull P ELi gE gI) hNullPrime V →
      HasDerivAt (fun x => napFastCurrent P ELi gE gI (napHNull P ELi gE gI V) x)
        (-(P.gNaP * mNaP P V * (P.ENa - V)) * hNullPrime) V) ∧
    -- (e) Exact LB/RB stability, Saddle-Node, and Andronov-Hopf slope criteria for I_NaP pacemakers
    (0 < P.gNaP → ∀ V hNullPrime, V < P.ENa →
      let hInfPrime := -(1 / P.khNaP) * hInfNaP P V * (1 - hInfNaP P V)
      hInfPrime < 0 ∧
      (0 ≤ hNullPrime → napJacTrace P V hNullPrime < 0 ∧ 0 < napJacDet P V hNullPrime hInfPrime) ∧
      (napJacDet P V hNullPrime hInfPrime = 0 ↔ hNullPrime = hInfPrime) ∧
      (napJacTrace P V hNullPrime = 0 ↔
        hNullPrime = -P.C / (tauHNaP P V * P.gNaP * mNaP P V * (P.ENa - V))) ∧
      (napJacTrace P V hNullPrime = 0 → hNullPrime < 0 ∧
        (0 < napJacDet P V hNullPrime hInfPrime ↔ hInfPrime < hNullPrime))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro inh2 f1 hinh ha12 hf1 hcpos
    have hE_Vmin : 0 < P.ESynE - P.Vmin := by linarith [P.hVmin_lt_Vmax, P.hVmax_lt_ESynE]
    have hnum_pos : 0 < P.gL * (P.Vmin - P.ELcore) + P.gSynI * inh2 * (P.Vmin - P.ESynI) := by
      have h1 : 0 < P.gL * (P.Vmin - P.ELcore) := mul_pos P.hgL (by linarith [P.hELcore_lt_Vmin])
      have h2 : 0 ≤ P.gSynI * inh2 * (P.Vmin - P.ESynI) :=
        mul_nonneg (mul_nonneg P.hgSynI hinh) (by linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin])
      linarith
    constructor
    · have hiff := adaptiveVeq_gt_Vmin_iff P (ELi := P.ELcore)
        (gE := P.gSynEPre * (P.c1 1 * P.d1 + P.c2 1 * P.d2)) (gI := P.gSynI * inh2) (m := 0)
        (mul_nonneg P.hgSynEPre hcpos.le) (mul_nonneg P.hgSynI hinh) le_rfl
      rw [hiff]
      unfold adaptiveGIOn opioidEscThreshold
      have hV_I : 0 < P.Vmin - P.ESynI := by
        linarith [P.hESynI_lt_EL5, P.hEL5_le_ELcore, P.hELcore_lt_Vmin]
      have hden : 0 < (P.c1 1 * P.d1 + P.c2 1 * P.d2) * (P.ESynE - P.Vmin) := mul_pos hcpos hE_Vmin
      rw [lt_div_iff₀ hV_I, div_lt_iff₀ hden]
      constructor <;> intro h <;> nlinarith
    · unfold opioidRecruitThreshold opioidEscThreshold
      have hden1 : 0 < (P.c1 1 * P.d1 + P.c2 1 * P.d2) * (P.ESynE - P.Vmin) := mul_pos hcpos hE_Vmin
      have hden_lt : (P.c1 1 * P.d1 + P.c2 1 * P.d2) * (P.ESynE - P.Vmin) <
          (P.a12 * f1 + P.c1 1 * P.d1 + P.c2 1 * P.d2) * (P.ESynE - P.Vmin) := by
        nlinarith [mul_pos ha12 hf1]
      exact div_lt_div_of_pos_left hnum_pos hden1 hden_lt
  · refine ⟨?_, ?_, ?_⟩
    · unfold opioidSlowingParams mkRubinParams baselineC1 baselineC2; norm_num
    · unfold opioidRecruitThreshold opioidSlowingParams mkRubinParams baselineC1 baselineC2; norm_num
    · unfold opioidEscThreshold opioidSlowingParams mkRubinParams baselineC1 baselineC2; norm_num
  · intro gE gI m V fPrime hgE hgI hm hV hfPrime
    have hG_ge : P.gL ≤ adaptiveTotalCond P gE gI m := by
      unfold adaptiveTotalCond; nlinarith [P.hgAD]
    have htr_le : adaptiveJacTrace P gE gI m ≤ -P.gL / P.C - 1 / P.tauAD := by
      unfold adaptiveJacTrace
      have : P.gL / P.C ≤ adaptiveTotalCond P gE gI m / P.C :=
        div_le_div_of_nonneg_right hG_ge P.hC.le
      rw [neg_div, neg_div]
      linarith
    have htr_neg : adaptiveJacTrace P gE gI m < 0 := by
      have h1 : 0 < P.gL / P.C := div_pos P.hgL P.hC
      have h2 : 0 < 1 / P.tauAD := div_pos zero_lt_one P.htauAD
      rw [neg_div] at htr_le
      linarith
    have hdet_ge : P.gL / (P.C * P.tauAD) ≤ adaptiveJacDet P gE gI m V fPrime := by
      unfold adaptiveJacDet
      have hCtau : 0 < P.C * P.tauAD := mul_pos P.hC P.htauAD
      have h1 : P.gL / (P.C * P.tauAD) ≤ adaptiveTotalCond P gE gI m / (P.C * P.tauAD) :=
        div_le_div_of_nonneg_right hG_ge hCtau.le
      have h2 : 0 ≤ P.gAD * (V - P.EK) * P.kAD * fPrime / (P.C * P.tauAD) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg P.hgAD (by linarith)) P.hkAD.le) hfPrime) hCtau.le
      linarith
    have hdet_pos : 0 < adaptiveJacDet P gE gI m V fPrime :=
      lt_of_lt_of_le (div_pos P.hgL (mul_pos P.hC P.htauAD)) hdet_ge
    exact ⟨htr_le, htr_neg, hdet_ge, hdet_pos⟩
  · intro hgNaP ELi gE gI V hNullPrime hV hhDeriv
    let A : ℝ → ℝ := fun x => P.gNaP * mNaP P x * (P.ENa - x)
    have hA_deriv : ∃ A', HasDerivAt A A' V := by
      have hm := hasDerivAt_boltzmann P.VmNaP P.kmNaP V P.hkmNaP.ne
      have h1 : HasDerivAt (fun x => P.gNaP * mNaP P x)
          (P.gNaP * (-(1 / P.kmNaP) * mNaP P V * (1 - mNaP P V))) V := hm.const_mul P.gNaP
      have h2 : HasDerivAt (fun x => P.ENa - x) (-1) V := by
        have h := (hasDerivAt_id V).const_sub P.ENa
        exact h
      exact ⟨_, h1.mul h2⟩
    rcases hA_deriv with ⟨A', hA'⟩
    have hdiff : HasDerivAt (fun x => napHNull P ELi gE gI V - napHNull P ELi gE gI x)
        (-hNullPrime) V := hhDeriv.const_sub (napHNull P ELi gE gI V)
    have hprod := hA'.mul hdiff
    have hsimp : A' * (napHNull P ELi gE gI V - napHNull P ELi gE gI V) + A V * (-hNullPrime) =
        -(P.gNaP * mNaP P V * (P.ENa - V)) * hNullPrime := by
      dsimp [A]; ring
    rw [hsimp] at hprod
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hV] with x hx
    exact napFastCurrent_factor P hgNaP hx
  · intro hgNaP V hNullPrime hV
    dsimp only
    have hm_pos : 0 < mNaP P V := boltzmann_pos _ _ _
    have hh_pos : 0 < hInfNaP P V := boltzmann_pos _ _ _
    have hh_lt1 : hInfNaP P V < 1 := boltzmann_lt_one _ _ _
    have htau_pos : 0 < tauHNaP P V := div_pos P.htauhMax (cosh_pos _)
    have hA_pos : 0 < P.gNaP * mNaP P V * (P.ENa - V) :=
      mul_pos (mul_pos hgNaP hm_pos) (by linarith)
    have hInf_neg : -(1 / P.khNaP) * hInfNaP P V * (1 - hInfNaP P V) < 0 := by
      have h1 : 0 < 1 / P.khNaP := div_pos zero_lt_one P.hkhNaP
      have h2 : 0 < hInfNaP P V * (1 - hInfNaP P V) := mul_pos hh_pos (by linarith)
      nlinarith
    have hcoeff_det : 0 < P.gNaP * mNaP P V * (P.ENa - V) / (P.C * tauHNaP P V) :=
      div_pos hA_pos (mul_pos P.hC htau_pos)
    have htr_iff : napJacTrace P V hNullPrime = 0 ↔
        hNullPrime = -P.C / (tauHNaP P V * P.gNaP * mNaP P V * (P.ENa - V)) := by
      unfold napJacTrace
      have hCne : P.C ≠ 0 := P.hC.ne'
      have htau_ne : tauHNaP P V ≠ 0 := htau_pos.ne'
      have hAne : P.gNaP * mNaP P V * (P.ENa - V) ≠ 0 := hA_pos.ne'
      have hden_ne : tauHNaP P V * P.gNaP * mNaP P V * (P.ENa - V) ≠ 0 := by
        have : tauHNaP P V * P.gNaP * mNaP P V * (P.ENa - V) =
            tauHNaP P V * (P.gNaP * mNaP P V * (P.ENa - V)) := by ring
        rw [this]; exact mul_ne_zero htau_ne hAne
      constructor
      · intro h
        have h1 : P.gNaP * mNaP P V * (P.ENa - V) * hNullPrime * tauHNaP P V = -P.C := by
          field_simp [hCne, htau_ne] at h
          linarith
        rw [eq_div_iff hden_ne]
        linarith
      · intro h
        rw [h]
        have hENa_ne : P.ENa - V ≠ 0 := by linarith
        field_simp [hCne, htau_ne, hgNaP.ne', hm_pos.ne', hENa_ne]
        ring
    refine ⟨hInf_neg, ?_, ?_, htr_iff, ?_⟩
    · intro hnn
      constructor
      · unfold napJacTrace
        have h1 : 0 ≤ P.gNaP * mNaP P V * (P.ENa - V) / P.C * hNullPrime :=
          mul_nonneg (div_nonneg hA_pos.le P.hC.le) hnn
        have h2 : 0 < 1 / tauHNaP P V := div_pos zero_lt_one htau_pos
        linarith
      · unfold napJacDet
        exact mul_pos hcoeff_det (by linarith)
    · unfold napJacDet
      rw [mul_eq_zero, or_iff_right hcoeff_det.ne', sub_eq_zero]
    · intro htr0
      have heq := htr_iff.mp htr0
      have hden_pos : 0 < tauHNaP P V * P.gNaP * mNaP P V * (P.ENa - V) := by
        have : tauHNaP P V * P.gNaP * mNaP P V * (P.ENa - V) =
            tauHNaP P V * (P.gNaP * mNaP P V * (P.ENa - V)) := by ring
        rw [this]; exact mul_pos htau_pos hA_pos
      refine ⟨?_, ?_⟩
      · rw [heq]; exact div_neg_of_neg_of_pos (by linarith [P.hC]) hden_pos
      · unfold napJacDet
        rw [mul_pos_iff_of_pos_left hcoeff_det, sub_pos]

/-! ### Theorem 7: Verbatim Published Errata Audit (4 Verified Errata in PMC3648224.xml) -/

/-- **Suite 7 (Verbatim Published Errata Audit against `PMC3648224.xml`)**:
    Rigorously proves all 4 verbatim-verified mathematical/parameter errata discovered in
    Rubin et al. (2011):
    - **Erratum 1 (Sec. 2.2 / Eq. 17)**: Omission of `V_{tau hNaP}` and `k_{tau hNaP}` leaves
      Eq. (17) underdetermined; `tau_hNaP(V)` is strictly increasing in `k_tau` for every
      `V != V_tau`, and at `V = -35 mV` Butera's `k_tau = 20` exceeds `k_tau = 10` by `> 2x`.
    - **Erratum 2 (Sec. 3.2 `d_3 = 0.3` vs. Fig. 4c `d_3 = 0.03`)**: At `d_3 = 0.3`, for EVERY
      `V in [-85, -50]`, EVERY `h >= 0`, and EVERY unilateral inhibition `gI <= 3` nS (covering
      both maximal post-I `60*0.05 = 3` and maximal early-I `60*0.035 = 2.1`), `C * dV_5/dt > 35 > 0`,
      forcing tonic suprathreshold lock-in and ruling out the 1:3 bursting regime of Fig. 4(a1).
    - **Erratum 3 (Sec. 3.3 Monotonicity Reversal)**: Increasing pontine drive `d_1` strictly
      raises post-I equilibrium voltage `V_eq,3`, increases post-I inhibition `b_35 f(V_3)`, and
      strictly raises the late-E `V_5`-nullcline `h_null`, thereby *suppressing* (not increasing)
      post-I rebound bursts.
    - **Erratum 4 (Eq. 6, Sec. 3.3 `m_5`, Sec. 2.1 BotC/pre-BotC)**: Exact 5-population partition
      `Fin 5 = {0, 4} ⊔ {1, 2, 3}` proving `¬ isAdaptivePop 4` (no adaptation variable `m_5` exists
      for neuron 5; Fig. 7c uses `m_2`) and full `Fin 5` index coverage for Eq. (6). -/
theorem solution_published_errata_audit :
    -- Erratum 1: Eq. (17) underdetermination in Section 2.2 (tau_hNaP strictly depends on omitted k_tau)
    (∀ (tauMax Vtau k1 k2 V : ℝ), 0 < tauMax → 0 < k1 → k1 < k2 → V ≠ Vtau →
      tauMax / Real.cosh ((V - Vtau) / k1) < tauMax / Real.cosh ((V - Vtau) / k2)) ∧
    2 * tauHNaP hypercapnia1to1Params (-35) < tauHNaP buteraKtau20Params (-35) ∧
    -- Erratum 2: Section 3.2 typo d_3 = 0.3 forces global suprathreshold lock-in (> 35 pA on [-85, -50])
    (∀ V h gI : ℝ, -85 ≤ V → V ≤ -50 → 0 ≤ h → 0 ≤ gI → gI ≤ 3 →
      35 < napFastCurrent erratum2DriveParams (-64) (10 * (3 / 10)) gI h V) ∧
    (∀ s : RespState, InPhysBox erratum2DriveParams s →
      -85 ≤ s.V 4 → s.V 4 ≤ -50 →
      (s.V 1 < erratum2DriveParams.Vmin ∨ s.V 2 < erratum2DriveParams.Vmin) →
      7 / 4 < dV_dt erratum2DriveParams s 4) ∧
    -- Erratum 3: Section 3.3 monotonicity reversal (raising d_1 raises post-I voltage & raises h_null,5)
    (∀ d1 d1' m3 inh3 : ℝ, 0 ≤ d1 → d1 < d1' → 0 ≤ m3 → 0 ≤ inh3 →
      adaptiveVeq baselineParams (-60) (10 * (33 / 100) * d1) (60 * inh3) m3 <
        adaptiveVeq baselineParams (-60) (10 * (33 / 100) * d1') (60 * inh3) m3 ∧
      outputF (-50) (-20)
          (adaptiveVeq baselineParams (-60) (10 * (33 / 100) * d1) (60 * inh3) m3) ≤
        outputF (-50) (-20)
          (adaptiveVeq baselineParams (-60) (10 * (33 / 100) * d1') (60 * inh3) m3)) ∧
    (∀ V f3 f3' : ℝ, -75 < V → V < 50 → f3 < f3' →
      napHNull hypercapnia1to1Params (-64) (4 / 10) (60 * (5 / 100) * f3) V <
        napHNull hypercapnia1to1Params (-64) (4 / 10) (60 * (5 / 100) * f3') V) ∧
    -- Erratum 4: Exact index partition Fin 5 = isNaPPop ⊔ isAdaptivePop (no m_5; full Fin 5 for Eq. 6)
    ((∀ i : Fin 5, isNaPPop i ∨ isAdaptivePop i) ∧
     (∀ i : Fin 5, ¬ (isNaPPop i ∧ isAdaptivePop i)) ∧
     ¬ isAdaptivePop 4 ∧ isNaPPop 4) := by
  have hmK50_err2 : mK erratum2DriveParams (-50) < 1 / 100 := by
    unfold mK boltzmann erratum2DriveParams mkRubinParams
    have hexp : ((-50 : ℝ) - (-30)) / (-4) = (5 : ℕ) := by norm_num
    rw [hexp, exp_nat_eq_pow]
    have ⟨hl, _⟩ := exp_one_bounds
    have h5 : (100 : ℝ) < (Real.exp 1) ^ 5 := by
      have h2 : (738 / 100 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      have h4 : (54 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
      nlinarith
    exact inv_lt_of_one_lt_mul (by positivity) (by nlinarith)
  have herr2_cur : ∀ V h gI : ℝ, -85 ≤ V → V ≤ -50 → 0 ≤ h → 0 ≤ gI → gI ≤ 3 →
      35 < napFastCurrent erratum2DriveParams (-64) (10 * (3 / 10)) gI h V := by
    intro V h gI hVlo hVhi hh hgI_lo hgI_hi
    unfold napFastCurrent
    change 35 < -5 * mNaP erratum2DriveParams V * h * (V - 50) -
      5 * (mK erratum2DriveParams V) ^ 4 * (V - (-85)) -
      28 / 10 * (V - (-64)) - 10 * (3 / 10) * (V - 0) - gI * (V - (-75))
    have hNaP : 0 ≤ -5 * mNaP erratum2DriveParams V * h * (V - 50) := by
      have hm : 0 ≤ mNaP erratum2DriveParams V := (boltzmann_pos _ _ _).le
      have hmh : 0 ≤ mNaP erratum2DriveParams V * h := mul_nonneg hm hh
      nlinarith
    have hmKV_le : mK erratum2DriveParams V ≤ mK erratum2DriveParams (-50) :=
      (boltzmann_strictMono_of_neg erratum2DriveParams.hkmK).monotone hVhi
    have hmKV_lt : mK erratum2DriveParams V < 1 / 100 := lt_of_le_of_lt hmKV_le hmK50_err2
    have hK_ub : 5 * (mK erratum2DriveParams V) ^ 4 * (V - (-85)) < 1 / 10 := by
      have hp : 0 ≤ mK erratum2DriveParams V := (boltzmann_pos _ _ _).le
      have h4 : (mK erratum2DriveParams V) ^ 4 < (1 / 100 : ℝ) ^ 4 := by gcongr
      nlinarith
    nlinarith
  refine ⟨?_, ?_, herr2_cur, ?_, ?_, ?_, ?_⟩
  · intro tauMax Vtau k1 k2 V htau hk1 hk12 hne
    have habs : 0 < |V - Vtau| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlt : |V - Vtau| / k2 < |V - Vtau| / k1 := div_lt_div_of_pos_left habs hk1 hk12
    have hcosh_eq : ∀ k : ℝ, 0 < k → Real.cosh ((V - Vtau) / k) = Real.cosh (|V - Vtau| / k) := by
      intro k hk
      rcases le_total (V - Vtau) 0 with h | h
      · rw [abs_of_nonpos h, neg_div, Real.cosh_neg]
      · rw [abs_of_nonneg h]
    rw [hcosh_eq k1 hk1, hcosh_eq k2 (lt_trans hk1 hk12)]
    have hcm := cosh_strictMono_nonneg (div_nonneg habs.le (lt_trans hk1 hk12).le) hlt
    exact div_lt_div_of_pos_left htau (cosh_pos _) hcm
  · change 2 * (4000 / Real.cosh (((-35 : ℝ) - (-55)) / 10)) <
      4000 / Real.cosh (((-35 : ℝ) - (-55)) / 20)
    have h1 : ((-35 : ℝ) - (-55)) / 10 = (2 : ℕ) := by norm_num
    have h2 : ((-35 : ℝ) - (-55)) / 20 = 1 := by norm_num
    rw [h1, h2]
    have hc1_pos : 0 < Real.cosh 1 := cosh_pos 1
    have hc2_pos : 0 < Real.cosh ((2 : ℕ) : ℝ) := cosh_pos _
    have hratio : 2 * Real.cosh 1 < Real.cosh ((2 : ℕ) : ℝ) := by
      rw [Real.cosh_eq, Real.cosh_eq, exp_nat_eq_pow, exp_neg_nat_eq_inv_pow, Real.exp_neg]
      have ⟨hl, hu⟩ := exp_one_bounds
      have hinv_u : (Real.exp 1)⁻¹ < 37 / 100 := inv_lt_of_one_lt_mul (by linarith) (by nlinarith)
      have hinv2_pos : 0 < ((Real.exp 1) ^ 2)⁻¹ := by positivity
      have h2_lo : (738 / 100 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      nlinarith
    have hmul : 2 * (4000 / Real.cosh ((2 : ℕ) : ℝ)) = 8000 / Real.cosh ((2 : ℕ) : ℝ) := by ring
    rw [hmul, div_lt_div_iff₀ hc2_pos hc1_pos]
    nlinarith
  · intro s hs hVlo hVhi hunilat
    have hinh_ub : erratum2DriveParams.gSynI * inhInput erratum2DriveParams s.V 4 ≤ 3 := by
      unfold inhInput
      rw [Fin.sum_univ_five]
      change 60 * (0 * outputF (-50) (-20) (s.V 0) +
        (35 / 1000) * outputF (-50) (-20) (s.V 1) +
        (5 / 100) * outputF (-50) (-20) (s.V 2) +
        0 * outputF (-50) (-20) (s.V 3) +
        0 * outputF (-50) (-20) (s.V 4)) ≤ 3
      have hf1_le := outputF_le_one (by norm_num : (-50 : ℝ) < -20) (s.V 1)
      have hf2_le := outputF_le_one (by norm_num : (-50 : ℝ) < -20) (s.V 2)
      rcases hunilat with h1 | h2
      · have h1' : s.V 1 < -50 := h1
        have hf1_0 : outputF (-50) (-20) (s.V 1) = 0 := by
          unfold outputF; rw [if_pos h1']
        rw [hf1_0]; linarith
      · have h2' : s.V 2 < -50 := h2
        have hf2_0 : outputF (-50) (-20) (s.V 2) = 0 := by
          unfold outputF; rw [if_pos h2']
        rw [hf2_0]; linarith
    have hinh_lo : 0 ≤ erratum2DriveParams.gSynI * inhInput erratum2DriveParams s.V 4 :=
      mul_nonneg erratum2DriveParams.hgSynI (inhInput_nonneg erratum2DriveParams s.V 4)
    have hh5_lo : 0 ≤ s.h5 := hs.2.2.2.2.2.1
    have hcur := herr2_cur (s.V 4) s.h5 (erratum2DriveParams.gSynI * inhInput erratum2DriveParams s.V 4)
      hVlo hVhi hh5_lo hinh_lo hinh_ub
    have heq_dv : dV_dt erratum2DriveParams s 4 =
        napFastCurrent erratum2DriveParams (-64) (10 * (3 / 10))
          (erratum2DriveParams.gSynI * inhInput erratum2DriveParams s.V 4) s.h5 (s.V 4) / 20 := by
      unfold dV_dt napFastCurrent I_NaP I_K I_L RespParams.EL I_SynE excConductance I_SynI
      simp only [ite_true]
      simp only [erratum2DriveParams, mkRubinParams]
      ring
    rw [heq_dv]
    linarith
  · intro d1 d1' m3 inh3 hd1 hlt hm3 hinh
    have hVlt : adaptiveVeq baselineParams (-60) (10 * (33 / 100) * d1) (60 * inh3) m3 <
        adaptiveVeq baselineParams (-60) (10 * (33 / 100) * d1') (60 * inh3) m3 :=
      adaptiveVeq_strictMono_gE baselineParams
        (by norm_num [baselineParams, mkRubinParams])
        (by norm_num [baselineParams, mkRubinParams])
        (by linarith) (by linarith) (by linarith) hm3
    exact ⟨hVlt, outputF_mono (by norm_num : (-50 : ℝ) < -20) hVlt.le⟩
  · intro V f3 f3' hVlo hVhi hlt
    have hden : 0 < hypercapnia1to1Params.gNaP * mNaP hypercapnia1to1Params V *
        (hypercapnia1to1Params.ENa - V) :=
      mul_pos (mul_pos (by norm_num [hypercapnia1to1Params, mkRubinParams]) (boltzmann_pos _ _ _))
        (by change 0 < 50 - V; linarith)
    unfold napHNull
    refine div_lt_div_of_pos_right ?_ hden
    have hVS : 0 < V - hypercapnia1to1Params.ESynI := by change 0 < V - (-75); linarith
    nlinarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [isNaPPop, isAdaptivePop]
    · intro i; fin_cases i <;> simp [isNaPPop, isAdaptivePop]
    · simp [isAdaptivePop]
    · simp [isNaPPop]

end

end BioProblems.RespiratoryNeuralOscillations
