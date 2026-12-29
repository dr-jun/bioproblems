import BioProblems.Statements.Epileptor2IctalDynamics

/-!
# Formal Proofs for Minimal Model of Interictal and Ictal Discharges (Epileptor-2)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering:
1. Na+/K+-ATPase pump boundedness, strict monotonicity & 3:2 electrogenic stoichiometry (`Eqs. 1, 2, 8, 8'`),
2. Short-term synaptic depression invariance `x^D in [0, 1]`, steady-state depletion & recurrent drive ceiling (`Eqs. 4, 4', 5, 6`),
3. Nernst reversal shift, rectified `tanh` firing-rate identity, fast-subsystem `(V, x^D)` baseline uniqueness vs hysteresis geometry & QIF rheobase (`Eqs. 3, 3', 5, 5', 6, 7, 9, 10`),
4. Slow-subsystem `[K]_o`-`[Na]_i` equilibrium coupling, ictal peak-ordering mechanism, `[Na]_i` invariant box & silent-branch border-collision threshold (`Eqs. 1', 2', 5'', 8'`),
5. Verbatim published errata audit directly against `PMC6005638.xml` (5 verified errata).

Source: Anton V. Chizhov, Artyom V. Zefirov, Dmitry V. Amakhin, Elena Yu. Smirnova,
and Aleksey V. Zaitsev (2018), *PLoS Computational Biology* 14(5):e1006186,
DOI:10.1371/journal.pcbi.1006186, PMID:29851959, PMCID:PMC6005638.
-/

namespace BioProblems.Epileptor2IctalDynamics

noncomputable section

/-! ### Helper Lemmas -/

private lemma logistic_denom_pos (x : ℝ) : 0 < 1 + Real.exp x := by
  linarith [Real.exp_pos x]

private lemma logistic_denom_gt_one (x : ℝ) : 1 < 1 + Real.exp x := by
  linarith [Real.exp_pos x]

private lemma two_div_one_add_exp_neg_two_sub_one (x : ℝ) :
    2 / (1 + Real.exp (-2 * x)) - 1 = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < 1 + Real.exp (-2 * x) := logistic_denom_pos _
  have h2 : 0 < Real.exp x + Real.exp (-x) := by linarith [Real.exp_pos x, Real.exp_pos (-x)]
  have hexp : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [ne_of_gt h1, ne_of_gt h2]
  rw [hexp]
  have hmul : (Real.exp x + Real.exp (-x)) * Real.exp (-x) =
      1 + Real.exp (-x) * Real.exp (-x) := by
    linarith [hprod]
  nlinarith [hprod, hmul]

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have hle : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hle
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [le_div_iff₀ h1]
  have hmul : (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
  rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hmul
  linarith

private lemma exp_five_gt : (148413 / 1000 : ℝ) < Real.exp 5 := by
  have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h5]
  have hpow : ((27182818283 / 10000000000 : ℝ)) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  linarith [show (148413 / 1000 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 5 by norm_num]

private lemma exp_five_lt : Real.exp 5 < (148414 / 1000 : ℝ) := by
  have he : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h5]
  have hpow : (Real.exp 1) ^ 5 < ((27182818286 / 10000000000 : ℝ)) ^ 5 :=
    pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  linarith [show ((27182818286 / 10000000000 : ℝ)) ^ 5 < (148414 / 1000 : ℝ) by norm_num]

private lemma exp_three_halves_gt (x : ℝ) (hx : x ≤ 13 / 3) : x < Real.exp (3 / 2) := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : (19683 / 1000 : ℝ) < Real.exp 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [hpow]
    have hlt : ((27 / 10 : ℝ)) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    linarith [show (19683 / 1000 : ℝ) = ((27 / 10 : ℝ)) ^ 3 by norm_num]
  have hsq : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hlt_sq : (13 / 3 : ℝ) ^ 2 < (Real.exp (3 / 2)) ^ 2 := by
    rw [hsq]; linarith [show (13 / 3 : ℝ) ^ 2 < 19683 / 1000 by norm_num]
  have h13 : (13 / 3 : ℝ) < Real.exp (3 / 2) := by
    nlinarith [Real.exp_pos (3 / 2)]
  linarith

private lemma tanh_one_fifth_bounds :
    (3 / 20 : ℝ) ≤ Real.tanh (1 / 5) ∧ Real.tanh (1 / 5) ≤ 1 / 4 := by
  rw [← two_div_one_add_exp_neg_two_sub_one (1 / 5)]
  have he2 : Real.exp (2 / 5) ≥ 7 / 5 := by
    have h := Real.add_one_le_exp (2 / 5 : ℝ)
    linarith
  have he2_lt : Real.exp (2 / 5) ≤ 5 / 3 := by
    have hpow : (Real.exp (2 / 5)) ^ 5 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [hsq]
      exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h5lt : (Real.exp (2 / 5)) ^ 5 < (5 / 3 : ℝ) ^ 5 := by
      rw [hpow]; linarith [show (272 / 100 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 5 by norm_num]
    by_contra hnot
    push Not at hnot
    have hge : (5 / 3 : ℝ) ^ 5 < (Real.exp (2 / 5)) ^ 5 :=
      pow_lt_pow_left₀ hnot (by norm_num) (by norm_num)
    linarith
  have hneg : Real.exp (-2 * (1 / 5 : ℝ)) = (Real.exp (2 / 5))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hneg]
  have hp : 0 < Real.exp (2 / 5) := Real.exp_pos _
  have hd : 0 < 1 + (Real.exp (2 / 5))⁻¹ := by positivity
  constructor
  · rw [show (3 / 20 : ℝ) ≤ 2 / (1 + (Real.exp (2 / 5))⁻¹) - 1 ↔
      23 / 20 ≤ 2 / (1 + (Real.exp (2 / 5))⁻¹) by constructor <;> intro h <;> linarith]
    rw [le_div_iff₀ hd]
    have hinv : (Real.exp (2 / 5))⁻¹ ≤ 5 / 7 := by
      rw [inv_le_comm₀ hp (by norm_num)]; linarith
    linarith
  · rw [show 2 / (1 + (Real.exp (2 / 5))⁻¹) - 1 ≤ (1 / 4 : ℝ) ↔
      2 / (1 + (Real.exp (2 / 5))⁻¹) ≤ 5 / 4 by constructor <;> intro h <;> linarith]
    rw [div_le_iff₀ hd]
    have hinv : (3 / 5 : ℝ) ≤ (Real.exp (2 / 5))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hp]; linarith
    linarith

private lemma tanh_one_gt_half : (1 / 2 : ℝ) < Real.tanh 1 := by
  rw [← two_div_one_add_exp_neg_two_sub_one 1]
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (3 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [hsq]
    have hlt : ((27 / 10 : ℝ)) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (3 : ℝ) < ((27 / 10 : ℝ)) ^ 2 by norm_num]
  have hneg : Real.exp (-2 * (1 : ℝ)) = (Real.exp 2)⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hneg]
  have hp : 0 < Real.exp 2 := Real.exp_pos 2
  have hd : 0 < 1 + (Real.exp 2)⁻¹ := by positivity
  have hinv : (Real.exp 2)⁻¹ < 1 / 3 := by
    rw [inv_lt_comm₀ hp (by norm_num)]; linarith
  rw [show (1 / 2 : ℝ) < 2 / (1 + (Real.exp 2)⁻¹) - 1 ↔
    3 / 2 < 2 / (1 + (Real.exp 2)⁻¹) by constructor <;> intro h <;> linarith]
  rw [lt_div_iff₀ hd]
  linarith

/-! ### Suite 1: Na+/K+-ATPase Pump Kinetics & 3:2 Electrogenic Stoichiometry (`Eqs. 1, 2, 8, 8'`) -/

theorem solution_pump_kinetics_and_stoichiometry :
    -- (1a) Strict positivity and upper saturation bound 0 < I_pump < rho
    (∀ rho Ko Nai : ℝ, 0 < rho → 0 < ipump rho Ko Nai ∧ ipump rho Ko Nai < rho) ∧
    -- (1b) Exact half-activation point I_pump(rho, 3.5, 25) = rho / 4
    (∀ rho : ℝ, ipump rho (35 / 10) 25 = rho / 4) ∧
    -- (1c) Strict monotonicity in both [K]_o and [Na]_i
    (∀ rho K1 K2 Na1 Na2 : ℝ, 0 < rho → K1 < K2 → Na1 < Na2 →
      ipump rho K1 Na1 < ipump rho K2 Na1 ∧
      ipump rho K1 Na1 < ipump rho K1 Na2 ∧
      ipump rho K1 Na1 < ipump rho K2 Na2) ∧
    -- (1d) Exact 3:2 pump elimination identity & maximal-flux asymmetry for basicParams
    (∀ p : Epileptor2Params, ∀ Ko Nai nu : ℝ,
      3 * dKoDt p Ko Nai nu - 2 * p.gamma * dNaiDt p Ko Nai nu =
        3 * ((p.Kbath - Ko) / p.tauK) - 2 * p.gamma * ((p.Nai0 - Nai) / p.tauNa) +
          (3 * p.dKo - 2 * p.gamma * p.dNai) * nu) ∧
    (3 * basicParams.dKo - 2 * basicParams.gamma * basicParams.dNai = -27 / 50 ∧
      basicParams.dKo * basicParams.nuMax < 2 * basicParams.gamma * basicParams.rho ∧
      3 * basicParams.rho < basicParams.dNai * basicParams.nuMax) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rho Ko Nai hrho
    unfold ipump
    have hK : 1 < 1 + Real.exp (35 / 10 - Ko) := logistic_denom_gt_one _
    have hNa : 1 < 1 + Real.exp ((25 - Nai) / 3) := logistic_denom_gt_one _
    have hprod_gt : 1 < (1 + Real.exp (35 / 10 - Ko)) * (1 + Real.exp ((25 - Nai) / 3)) := by
      nlinarith
    have hprod_pos : 0 < (1 + Real.exp (35 / 10 - Ko)) * (1 + Real.exp ((25 - Nai) / 3)) :=
      by linarith
    refine ⟨div_pos hrho hprod_pos, ?_⟩
    rw [div_lt_iff₀ hprod_pos]
    nlinarith
  · intro rho
    unfold ipump
    norm_num
  · intro rho K1 K2 Na1 Na2 hrho hK hNa
    have hstepK : ∀ Na : ℝ, ipump rho K1 Na < ipump rho K2 Na := by
      intro Na
      unfold ipump
      have h1 : 0 < 1 + Real.exp (35 / 10 - K2) := logistic_denom_pos _
      have h2 : 0 < 1 + Real.exp ((25 - Na) / 3) := logistic_denom_pos _
      have hexp : Real.exp (35 / 10 - K2) < Real.exp (35 / 10 - K1) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hden : (1 + Real.exp (35 / 10 - K2)) * (1 + Real.exp ((25 - Na) / 3)) <
          (1 + Real.exp (35 / 10 - K1)) * (1 + Real.exp ((25 - Na) / 3)) :=
        mul_lt_mul_of_pos_right (by linarith) h2
      exact div_lt_div_of_pos_left hrho (mul_pos h1 h2) hden
    have hstepNa : ∀ K : ℝ, ipump rho K Na1 < ipump rho K Na2 := by
      intro K
      unfold ipump
      have h1 : 0 < 1 + Real.exp (35 / 10 - K) := logistic_denom_pos _
      have h2 : 0 < 1 + Real.exp ((25 - Na2) / 3) := logistic_denom_pos _
      have hexp : Real.exp ((25 - Na2) / 3) < Real.exp ((25 - Na1) / 3) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hden : (1 + Real.exp (35 / 10 - K)) * (1 + Real.exp ((25 - Na2) / 3)) <
          (1 + Real.exp (35 / 10 - K)) * (1 + Real.exp ((25 - Na1) / 3)) :=
        mul_lt_mul_of_pos_left (by linarith) h1
      exact div_lt_div_of_pos_left hrho (mul_pos h1 h2) hden
    exact ⟨hstepK Na1, hstepNa K1, lt_trans (hstepK Na1) (hstepNa K2)⟩
  · intro p Ko Nai nu
    unfold dKoDt dNaiDt
    ring
  · unfold basicParams
    norm_num

/-! ### Suite 2: Synaptic Resource Invariance `x^D in [0, 1]` & Steady-State Depletion (`Eqs. 4, 4', 5, 6`) -/

theorem solution_synaptic_depression_invariance_and_depletion :
    -- (2a) Inward-pointing boundary vector field for x^D in [0, 1]
    (∀ p : Epileptor2Params, ∀ nu : ℝ, 0 < p.tauD → 0 < p.dxD → 0 ≤ nu →
      0 < dxDDt p 0 nu ∧ dxDDt p 1 nu ≤ 0 ∧ (0 < nu → dxDDt p 1 nu < 0)) ∧
    -- (2b) Exact steady-state depletion x^D_*(nu) in (0, 1], strictly decreasing in nu
    (∀ p : Epileptor2Params, ∀ nu : ℝ, 0 < p.tauD → 0 < p.dxD → 0 ≤ nu →
      dxDDt p (xDSteady p.tauD p.dxD nu) nu = 0 ∧
      0 < xDSteady p.tauD p.dxD nu ∧ xDSteady p.tauD p.dxD nu ≤ 1) ∧
    (∀ tauD dxD nu1 nu2 : ℝ, 0 < tauD → 0 < dxD → 0 ≤ nu1 → nu1 < nu2 →
      xDSteady tauD dxD nu2 < xDSteady tauD dxD nu1) ∧
    -- (2c) Exact excitatory-to-inhibitory synaptic balance flip at nu = 50 Hz (basicParams)
    (∀ nu : ℝ, 0 ≤ nu →
      (1 / 2 < xDSteady basicParams.tauD basicParams.dxD nu ↔ nu < 50) ∧
      xDSteady basicParams.tauD basicParams.dxD 50 = 1 / 2 ∧
      (xDSteady basicParams.tauD basicParams.dxD nu < 1 / 2 ↔ 50 < nu)) ∧
    -- (2d) Exact universal algebraic upper bound on steady-state recurrent synaptic drive (AM-GM)
    (∀ nu : ℝ, 0 ≤ nu →
      basicParams.gsynRatio * nu *
        (xDSteady basicParams.tauD basicParams.dxD nu - 1 / 2) ≤ 375 - 250 * Real.sqrt 2 ∧
      375 - 250 * Real.sqrt 2 < basicParams.Vth) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p nu htau hdx hnu
    unfold dxDDt
    refine ⟨by simpa using div_pos one_pos htau, ?_, ?_⟩
    · have hnn : 0 ≤ p.dxD * 1 * nu := by positivity
      linarith [show (1 - (1 : ℝ)) / p.tauD = 0 by simp]
    · intro hpos
      have hlt : 0 < p.dxD * 1 * nu := by positivity
      linarith [show (1 - (1 : ℝ)) / p.tauD = 0 by simp]
  · intro p nu htau hdx hnu
    unfold dxDDt xDSteady
    have hden : 0 < 1 + p.tauD * p.dxD * nu := by nlinarith [mul_pos htau hdx]
    refine ⟨?_, div_pos one_pos hden, ?_⟩
    · field_simp [ne_of_gt htau, ne_of_gt hden]
      ring
    · rw [div_le_one hden]
      nlinarith [mul_pos htau hdx]
  · intro tauD dxD nu1 nu2 htau hdx hnu1 hlt
    unfold xDSteady
    have hden1 : 0 < 1 + tauD * dxD * nu1 := by nlinarith [mul_pos htau hdx]
    have hinc : 1 + tauD * dxD * nu1 < 1 + tauD * dxD * nu2 := by
      nlinarith [mul_pos htau hdx]
    exact div_lt_div_of_pos_left one_pos hden1 hinc
  · intro nu hnu
    unfold xDSteady basicParams
    have hden : (0 : ℝ) < 1 + 2 * (1 / 100) * nu := by linarith
    refine ⟨?_, by norm_num, ?_⟩
    · rw [lt_div_iff₀ hden]; constructor <;> intro h <;> linarith
    · rw [div_lt_iff₀ hden]; constructor <;> intro h <;> linarith
  · intro nu hnu
    unfold xDSteady basicParams
    set s : ℝ := (1 / 50 : ℝ) * nu
    have hs : 0 ≤ s := by positivity
    have hden : (0 : ℝ) < 1 + s := by linarith
    have hsq : 0 ≤ (1 + s - Real.sqrt 2) ^ 2 := sq_nonneg _
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrew : (5 : ℝ) * nu * (1 / (1 + 2 * (1 / 100) * nu) - 1 / 2) =
        125 * (s * (1 - s) / (1 + s)) := by
      have hnu_s : nu = 50 * s := by dsimp [s]; ring
      rw [hnu_s]
      field_simp [ne_of_gt hden]
      ring
    refine ⟨?_, ?_⟩
    · rw [hrew]
      have hbound : s * (1 - s) / (1 + s) ≤ 3 - 2 * Real.sqrt 2 := by
        rw [div_le_iff₀ hden]
        nlinarith [hsq, hsqrt2]
      linarith
    · have hgt : (141 / 100 : ℝ) < Real.sqrt 2 := by
        have h1 : ((141 / 100 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
          rw [hsqrt2]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith

/-! ### Suite 3: Nernst Potential, Fast-Subsystem `(V, x^D)` Geometry & QIF Observer (`Eqs. 3-7, 9-10`) -/

theorem solution_nernst_fast_subsystem_and_qif_geometry :
    -- (3a) Nernst potential shift cancels [K]_i and is strictly increasing in [K]_o
    (∀ slope Ki Ko0 Ko : ℝ, 0 < slope → 0 < Ki → 0 < Ko0 → 0 < Ko →
      nernstVK slope Ki Ko - nernstVK slope Ki Ko0 = deltaVK slope Ko0 Ko ∧
      deltaVK slope Ko0 Ko0 = 0 ∧
      (∀ K1 K2 : ℝ, 0 < K1 → K1 < K2 → deltaVK slope Ko0 K1 < deltaVK slope Ko0 K2)) ∧
    -- (3b) Rectified tanh identity, strict positivity above threshold & strict monotonicity of Eq. 5
    (∀ nuMax Vth kNu V : ℝ, 0 < nuMax → 0 < kNu →
      firingRate nuMax Vth kNu V = nuMax * max 0 (Real.tanh ((V - Vth) / kNu)) ∧
      (V ≤ Vth → firingRate nuMax Vth kNu V = 0) ∧
      (Vth < V → 0 < firingRate nuMax Vth kNu V ∧ firingRate nuMax Vth kNu V < nuMax)) ∧
    -- (3c) Baseline deterministic fast subsystem ([K]_o = 3 mM): unique equilibrium (0, 1) & V-nullcline shift
    (dVDt basicParams 3 0 1 = 0 ∧ dxDDt basicParams 1 0 = 0 ∧
      (∀ V : ℝ, basicParams.Vth < V → fastEqResidual basicParams 3 V < 0) ∧
      (∀ K1 K2 V : ℝ, 0 < K1 → K1 < K2 → basicParams.Vth < V →
        fastVNullcline basicParams K2 V < fastVNullcline basicParams K1 V)) ∧
    -- (3d) QIF observer neuron (Eqs. 9-10): completed-square rheobase law & root structure
    (∀ gU U1 U2 U u : ℝ,
      qifDrift gU U1 U2 U u = gU * (U - (U1 + U2) / 2) ^ 2 + (u - qifRheobase gU U1 U2)) ∧
    (∀ gU U1 U2 u : ℝ, 0 < gU → qifRheobase gU U1 U2 < u →
      ∀ U : ℝ, 0 < qifDrift gU U1 U2 U u) ∧
    (qifRheobase basicParams.qifGU basicParams.qifU1 basicParams.qifU2 = 40 ∧
      qifDrift basicParams.qifGU basicParams.qifU1 basicParams.qifU2 (-60) 0 = 0 ∧
      qifDrift basicParams.qifGU basicParams.qifU1 basicParams.qifU2 (-40) 0 = 0 ∧
      (basicParams.qifU1 + basicParams.qifU2) / 2 = basicParams.qifVreset) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro slope Ki Ko0 Ko hslope hKi hKo0 hKo
    refine ⟨?_, ?_, ?_⟩
    · unfold nernstVK deltaVK
      rw [Real.log_div (ne_of_gt hKo) (ne_of_gt hKi),
          Real.log_div (ne_of_gt hKo0) (ne_of_gt hKi),
          Real.log_div (ne_of_gt hKo) (ne_of_gt hKo0)]
      ring
    · unfold deltaVK
      rw [div_self (ne_of_gt hKo0), Real.log_one, mul_zero]
    · intro K1 K2 hK1 hlt
      unfold deltaVK
      have hdiv : K1 / Ko0 < K2 / Ko0 := div_lt_div_of_pos_right hlt hKo0
      exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hK1 hKo0) hdiv) hslope
  · intro nuMax Vth kNu V hnu hk
    have hrew : firingRate nuMax Vth kNu V = nuMax * max 0 (Real.tanh ((V - Vth) / kNu)) := by
      unfold firingRate
      have harg : -2 * (V - Vth) / kNu = -2 * ((V - Vth) / kNu) := by ring
      rw [harg, two_div_one_add_exp_neg_two_sub_one]
    refine ⟨hrew, ?_, ?_⟩
    · intro hle
      rw [hrew]
      have hx : (V - Vth) / kNu ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hk)
      have ht : Real.tanh ((V - Vth) / kNu) ≤ 0 := by
        rw [← two_div_one_add_exp_neg_two_sub_one]
        have hexp : 1 ≤ Real.exp (-2 * ((V - Vth) / kNu)) := by
          rw [Real.one_le_exp_iff]; linarith
        have hpos : 0 < 1 + Real.exp (-2 * ((V - Vth) / kNu)) := by linarith
        rw [sub_nonpos, div_le_one hpos]; linarith
      rw [max_eq_left ht, mul_zero]
    · intro hgt
      rw [hrew]
      have hx : 0 < (V - Vth) / kNu := div_pos (by linarith) hk
      have ht_pos : 0 < Real.tanh ((V - Vth) / kNu) := by
        rw [← two_div_one_add_exp_neg_two_sub_one]
        have hexp : Real.exp (-2 * ((V - Vth) / kNu)) < 1 := by
          rw [Real.exp_lt_one_iff]; linarith
        have hpos : 0 < 1 + Real.exp (-2 * ((V - Vth) / kNu)) := logistic_denom_pos _
        rw [sub_pos, one_lt_div hpos]; linarith
      have ht_lt1 : Real.tanh ((V - Vth) / kNu) < 1 := by
        rw [← two_div_one_add_exp_neg_two_sub_one]
        have hpos : 0 < 1 + Real.exp (-2 * ((V - Vth) / kNu)) := logistic_denom_pos _
        have hgt1 : 1 < 1 + Real.exp (-2 * ((V - Vth) / kNu)) := logistic_denom_gt_one _
        have hlt2 : 2 / (1 + Real.exp (-2 * ((V - Vth) / kNu))) < 2 := by
          rw [div_lt_iff₀ hpos]; linarith
        linarith
      rw [max_eq_right (le_of_lt ht_pos)]
      exact ⟨mul_pos hnu ht_pos, by nlinarith⟩
  · refine ⟨nonvacuous.2.2.2.2.2.2.2.2.1, nonvacuous.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro V hV
      unfold fastEqResidual deltaVK
      have hlog0 : Real.log ((3 : ℝ) / basicParams.Ko0) = 0 := by
        unfold basicParams; norm_num
      rw [hlog0, mul_zero, mul_zero, add_zero]
      have hnu_nn : 0 ≤ firingRate basicParams.nuMax basicParams.Vth basicParams.kNu V := by
        unfold firingRate basicParams
        exact mul_nonneg (by norm_num) (le_max_left _ _)
      have hceil := solution_synaptic_depression_invariance_and_depletion.2.2.2.2
        (firingRate basicParams.nuMax basicParams.Vth basicParams.kNu V) hnu_nn
      linarith [hceil.1, hceil.2]
    · intro K1 K2 V hK1 hlt hV
      unfold fastVNullcline deltaVK
      have hnu_pos : 0 < firingRate basicParams.nuMax basicParams.Vth basicParams.kNu V := by
        unfold firingRate basicParams
        have harg : -2 * (V - 25) / 20 < 0 := by
          have : (25 : ℝ) < V := hV; linarith
        have hexp : Real.exp (-2 * (V - 25) / 20) < 1 := Real.exp_lt_one_iff.mpr harg
        have hpos : 0 < 1 + Real.exp (-2 * (V - 25) / 20) := logistic_denom_pos _
        have hsub : 0 < 2 / (1 + Real.exp (-2 * (V - 25) / 20)) - 1 := by
          rw [sub_pos, one_lt_div hpos]; linarith
        rw [max_eq_right (le_of_lt hsub)]
        linarith
      have hden : 0 < basicParams.gsynRatio * firingRate basicParams.nuMax basicParams.Vth basicParams.kNu V := by
        have : (0 : ℝ) < basicParams.gsynRatio := by unfold basicParams; norm_num
        exact mul_pos this hnu_pos
      have hlog : Real.log (K1 / basicParams.Ko0) < Real.log (K2 / basicParams.Ko0) := by
        have hKo0 : (0 : ℝ) < basicParams.Ko0 := by unfold basicParams; norm_num
        exact Real.log_lt_log (div_pos hK1 hKo0) (div_lt_div_of_pos_right hlt hKo0)
      have hcoeff : (0 : ℝ) < basicParams.gKleakRatio * basicParams.nernstSlope := by
        unfold basicParams; norm_num
      have hnum : V - basicParams.gKleakRatio * (basicParams.nernstSlope * Real.log (K2 / basicParams.Ko0)) <
          V - basicParams.gKleakRatio * (basicParams.nernstSlope * Real.log (K1 / basicParams.Ko0)) := by
        nlinarith
      linarith [div_lt_div_of_pos_right hnum hden]
  · intro gU U1 U2 U u
    unfold qifDrift qifRheobase
    ring
  · intro gU U1 U2 u hgU hu U
    have hrew : qifDrift gU U1 U2 U u = gU * (U - (U1 + U2) / 2) ^ 2 + (u - qifRheobase gU U1 U2) := by
      unfold qifDrift qifRheobase; ring
    rw [hrew]
    have hsq : 0 ≤ gU * (U - (U1 + U2) / 2) ^ 2 := mul_nonneg (le_of_lt hgU) (sq_nonneg _)
    linarith
  · unfold qifRheobase qifDrift basicParams
    norm_num

/-! ### Suite 4: Slow Ion Conservation, Ictal Peak-Ordering & Border-Collision Threshold (`Eqs. 1', 2', 5'', 8'`) -/

theorem solution_slow_ion_conservation_and_equilibria :
    -- (4a) Exact silent-branch ([K]_o < 4.5 mM) equilibrium linear coupling
    (∀ p : Epileptor2Params, ∀ Ko Nai : ℝ,
      0 < p.tauK → 0 < p.tauNa → 0 < p.gamma → 0 < p.rho → Ko < 9 / 2 →
      slowDKoDt p Ko Nai = 0 → slowDNaiDt p Ko Nai = 0 →
      Nai = p.Nai0 - (3 * p.tauNa) / (2 * p.gamma * p.tauK) * (p.Kbath - Ko) ∧
      Ko < p.Kbath ∧ Nai < p.Nai0) ∧
    -- (4b) Exact ictal peak-lag identity on the [K]_o-nullcline (d[K]_o/dt = 0)
    (∀ p : Epileptor2Params, ∀ Ko Nai nu : ℝ, 0 < p.gamma → dKoDt p Ko Nai nu = 0 →
      dNaiDt p Ko Nai nu =
        (p.Nai0 - Nai) / p.tauNa - 3 / (2 * p.gamma * p.tauK) * (p.Kbath - Ko) +
          (p.dNai - 3 * p.dKo / (2 * p.gamma)) * nu) ∧
    (basicParams.dNai - 3 * basicParams.dKo / (2 * basicParams.gamma) = 27 / 1000) ∧
    -- (4c) Global positive invariance of [Na]_i in [9, 70] mM for Eq. 2 across all [K]_o and nu in [0, nu_max]
    (∀ Ko nu : ℝ, 0 ≤ nu → nu ≤ basicParams.nuMax →
      0 < dNaiDt basicParams Ko 9 nu ∧ dNaiDt basicParams Ko 70 nu < 0) ∧
    -- (4d) Existence & tight analytic bracket of the silent-branch border-collision threshold at [K]_o = 4.5 mM
    (∃ NaStar KbathCrit : ℝ,
      9942 / 1000 < NaStar ∧ NaStar < 9943 / 1000 ∧
      dNaiDt basicParams (9 / 2) NaStar 0 = 0 ∧
      KbathCrit = 9 / 2 + 2 * basicParams.gamma * basicParams.tauK * ipump basicParams.rho (9 / 2) NaStar ∧
      64 / 10 < KbathCrit ∧ KbathCrit < 644 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p Ko Nai hK hNa hgam hrho hlt hEqK hEqNa
    unfold slowDKoDt nuBar dKoDt at hEqK
    unfold slowDNaiDt nuBar dNaiDt at hEqNa
    rw [if_pos hlt] at hEqK hEqNa
    have hip_pos : 0 < ipump p.rho Ko Nai :=
      (solution_pump_kinetics_and_stoichiometry.1 p.rho Ko Nai hrho).1
    have h1 : (p.Kbath - Ko) / p.tauK = 2 * p.gamma * ipump p.rho Ko Nai := by linarith
    have h2 : (p.Nai0 - Nai) / p.tauNa = 3 * ipump p.rho Ko Nai := by linarith
    have hK_lt : Ko < p.Kbath := by
      have hpos : 0 < (p.Kbath - Ko) / p.tauK := by rw [h1]; positivity
      have := (div_pos_iff_of_pos_right hK).mp hpos
      linarith
    have hNa_lt : Nai < p.Nai0 := by
      have hpos : 0 < (p.Nai0 - Nai) / p.tauNa := by rw [h2]; positivity
      have := (div_pos_iff_of_pos_right hNa).mp hpos
      linarith
    refine ⟨?_, hK_lt, hNa_lt⟩
    have hden : 2 * p.gamma * p.tauK ≠ 0 := by positivity
    have hK_eq : p.Kbath - Ko = 2 * p.gamma * p.tauK * ipump p.rho Ko Nai := by
      field_simp [ne_of_gt hK] at h1; linarith
    have hNa_eq : p.Nai0 - Nai = 3 * p.tauNa * ipump p.rho Ko Nai := by
      field_simp [ne_of_gt hNa] at h2; linarith
    rw [hK_eq]
    field_simp [hden]
    linarith
  · intro p Ko Nai nu hgam hK0
    unfold dKoDt at hK0
    unfold dNaiDt
    have hip : ipump p.rho Ko Nai = ((p.Kbath - Ko) / p.tauK + p.dKo * nu) / (2 * p.gamma) := by
      have h2g : 2 * p.gamma ≠ 0 := by positivity
      field_simp [h2g]
      linarith
    rw [hip]
    have h2g : 2 * p.gamma ≠ 0 := by positivity
    field_simp [h2g]
    ring
  · unfold basicParams; norm_num
  · intro Ko nu hnu0 hnuMax
    refine ⟨?_, ?_⟩
    · unfold dNaiDt ipump basicParams
      have hK_gt : 1 < 1 + Real.exp (35 / 10 - Ko) := logistic_denom_gt_one _
      have hNa_exp : (148 : ℝ) < Real.exp ((25 - 9) / 3) := by
        have hlt5 : (5 : ℝ) < (25 - 9) / 3 := by norm_num
        have hexp := Real.exp_lt_exp.mpr hlt5
        linarith [exp_five_gt]
      have hden : (149 : ℝ) < (1 + Real.exp (35 / 10 - Ko)) * (1 + Real.exp ((25 - 9) / 3)) := by
        nlinarith [logistic_denom_pos (35 / 10 - Ko)]
      have hip_lt : (2 / 10 : ℝ) / ((1 + Real.exp (35 / 10 - Ko)) * (1 + Real.exp ((25 - 9) / 3))) <
          (2 / 10 : ℝ) / 149 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
      have hnu_term : (0 : ℝ) ≤ (3 / 100 : ℝ) * nu := by linarith
      linarith
    · unfold dNaiDt basicParams
      have hip_pos : 0 < ipump (2 / 10) Ko 70 :=
        (solution_pump_kinetics_and_stoichiometry.1 (2 / 10) Ko 70 (by norm_num)).1
      have hnu_le : nu ≤ 100 := hnuMax
      linarith
  · -- Existence via IVT of f(Na) = dNaiDt basicParams (9/2) Na 0 on [9.942, 9.943]
    let f : ℝ → ℝ := fun Na => dNaiDt basicParams (9 / 2) Na 0
    have hcont : ContinuousOn f (Set.Icc (9942 / 1000) (9943 / 1000)) := by
      refine Continuous.continuousOn ?_
      unfold f dNaiDt ipump basicParams
      refine Continuous.add (Continuous.sub ?_ ?_) continuous_const
      · fun_prop
      · refine Continuous.mul continuous_const ?_
        refine Continuous.div continuous_const ?_ ?_
        · fun_prop
        · intro x
          have h1 : 0 < 1 + Real.exp (35 / 10 - 9 / 2) := logistic_denom_pos _
          have h2 : 0 < 1 + Real.exp ((25 - x) / 3) := logistic_denom_pos _
          exact ne_of_gt (mul_pos h1 h2)
    have hpos_lo : 0 < f (9942 / 1000) := by
      unfold f dNaiDt ipump basicParams
      have he1_lt : Real.exp 1 < 27182819 / 10000000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_m1 : (10000000 / 27182819 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg]
        exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith)
      have hK_eq : (35 / 10 - 9 / 2 : ℝ) = -1 := by norm_num
      rw [hK_eq]
      have hsplit : (25 - 9942 / 1000 : ℝ) / 3 = 5 + 29 / 1500 := by norm_num
      rw [hsplit, Real.exp_add]
      have hfrac_ge : (1 + 29 / 1500 : ℝ) ≤ Real.exp (29 / 1500) := by
        simpa [add_comm] using Real.add_one_le_exp (29 / 1500 : ℝ)
      have hNa_gt : (148413 / 1000 : ℝ) * (1 + 29 / 1500) < Real.exp 5 * Real.exp (29 / 1500) := by
        nlinarith [exp_five_gt, hfrac_ge, Real.exp_pos 5]
      have hden_gt : (1 + 10000000 / 27182819 : ℝ) * (1 + (148413 / 1000) * (1 + 29 / 1500)) <
          (1 + Real.exp (-1)) * (1 + Real.exp 5 * Real.exp (29 / 1500)) :=
        mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
      have hip_lt : (2 / 10 : ℝ) / ((1 + Real.exp (-1)) * (1 + Real.exp 5 * Real.exp (29 / 1500))) <
          (2 / 10 : ℝ) / ((1 + 10000000 / 27182819) * (1 + (148413 / 1000) * (1 + 29 / 1500))) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_gt
      have hnum : (3 : ℝ) * ((2 / 10 : ℝ) /
          ((1 + 10000000 / 27182819) * (1 + (148413 / 1000) * (1 + 29 / 1500)))) <
          (10 - 9942 / 1000) / 20 := by norm_num
      linarith
    have hneg_hi : f (9943 / 1000) < 0 := by
      unfold f dNaiDt ipump basicParams
      have he1_gt : (27182818 / 10000000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he_m1 : Real.exp (-1) < 10000000 / 27182818 := by
        rw [Real.exp_neg]
        exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
      have hK_eq : (35 / 10 - 9 / 2 : ℝ) = -1 := by norm_num
      rw [hK_eq]
      have hsplit : (25 - 9943 / 1000 : ℝ) / 3 = 5 + 19 / 1000 := by norm_num
      rw [hsplit, Real.exp_add]
      have hfrac_le : Real.exp (19 / 1000) ≤ 1 / (1 - 19 / 1000) := exp_le_inv_one_sub (by norm_num)
      have hNa_lt : Real.exp 5 * Real.exp (19 / 1000) < (148414 / 1000 : ℝ) * (1 / (1 - 19 / 1000)) := by
        nlinarith [exp_five_lt, hfrac_le, Real.exp_pos (19 / 1000 : ℝ)]
      have hden_pos : 0 < (1 + Real.exp (-1)) * (1 + Real.exp 5 * Real.exp (19 / 1000)) := by positivity
      have hden_lt : (1 + Real.exp (-1)) * (1 + Real.exp 5 * Real.exp (19 / 1000)) <
          (1 + 10000000 / 27182818 : ℝ) * (1 + (148414 / 1000) * (1 / (1 - 19 / 1000))) :=
        mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
      have hip_gt : (2 / 10 : ℝ) /
          ((1 + 10000000 / 27182818) * (1 + (148414 / 1000) * (1 / (1 - 19 / 1000)))) <
          (2 / 10 : ℝ) / ((1 + Real.exp (-1)) * (1 + Real.exp 5 * Real.exp (19 / 1000))) :=
        div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
      have hnum : (10 - 9943 / 1000 : ℝ) / 20 <
          3 * ((2 / 10 : ℝ) /
            ((1 + 10000000 / 27182818) * (1 + (148414 / 1000) * (1 / (1 - 19 / 1000))))) := by norm_num
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f (9943 / 1000)) (f (9942 / 1000)) :=
      ⟨le_of_lt hneg_hi, le_of_lt hpos_lo⟩
    obtain ⟨NaStar, hmem, hzero⟩ :=
      intermediate_value_Icc' (by norm_num : (9942 / 1000 : ℝ) ≤ 9943 / 1000) hcont h0_mem
    have hNa_gt : 9942 / 1000 < NaStar := by
      refine lt_of_le_of_ne hmem.1 ?_
      intro heq; rw [← heq] at hzero; linarith
    have hNa_lt : NaStar < 9943 / 1000 := by
      refine lt_of_le_of_ne hmem.2 ?_
      intro heq; rw [heq] at hzero; linarith
    have hip_eq : ipump basicParams.rho (9 / 2) NaStar = (10 - NaStar) / 60 := by
      have hz' : (10 - NaStar) / 20 - 3 * ipump basicParams.rho (9 / 2) NaStar + (3 / 100) * 0 = 0 := by
        simpa [f, dNaiDt, basicParams] using hzero
      linarith
    refine ⟨NaStar, 9 / 2 + 2 * basicParams.gamma * basicParams.tauK * ipump basicParams.rho (9 / 2) NaStar,
      hNa_gt, hNa_lt, hzero, rfl, ?_, ?_⟩
    · rw [hip_eq]
      dsimp only [basicParams]
      linarith
    · rw [hip_eq]
      dsimp only [basicParams]
      linarith

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC6005638.xml`) -/

private lemma fast_eq_residual_pos_at_29 {Ko : ℝ} (hKo_gt : 85 / 10 ≤ Ko) :
    0 < fastEqResidual basicParams Ko 29 := by
  unfold fastEqResidual deltaVK firingRate xDSteady basicParams
  have hlog_gt1 : (1 : ℝ) < Real.log (Ko / 3) := by
    have he1 : Real.exp 1 < 85 / 30 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hdiv : Real.exp 1 < Ko / 3 := by linarith
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact hdiv
  have hVrest : (133 / 10 : ℝ) < 1 / 2 * (266 / 10 * Real.log (Ko / 3)) := by linarith
  have harg : -2 * ((29 : ℝ) - 25) / 20 = -2 * (1 / 5 : ℝ) := by ring
  rw [harg, two_div_one_add_exp_neg_two_sub_one (1 / 5)]
  have ht := tanh_one_fifth_bounds
  rw [max_eq_right (by linarith [ht.1] : (0 : ℝ) ≤ Real.tanh (1 / 5))]
  set t : ℝ := Real.tanh (1 / 5)
  have ht_lo : (3 / 20 : ℝ) ≤ t := ht.1
  have ht_hi : t ≤ 1 / 4 := ht.2
  have hden : (0 : ℝ) < 1 + 2 * (1 / 100) * (100 * t) := by linarith
  have hsyn : (20 : ℝ) < 5 * (100 * t) * (1 / (1 + 2 * (1 / 100) * (100 * t)) - 1 / 2) := by
    have hrew : (5 : ℝ) * (100 * t) * (1 / (1 + 2 * (1 / 100) * (100 * t)) - 1 / 2) =
        250 * t * (1 - 2 * t) / (1 + 2 * t) := by
      field_simp [ne_of_gt hden]
      ring
    rw [hrew, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * t)]
    nlinarith
  linarith

private lemma fast_eq_residual_neg_at_25_and_45 {Ko : ℝ} (hKo_pos : 0 < Ko) (hKo_le : Ko ≤ 13) :
    fastEqResidual basicParams Ko 25 < 0 ∧ fastEqResidual basicParams Ko 45 < 0 := by
  have hlog_lt : Real.log (Ko / 3) < 3 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact exp_three_halves_gt (Ko / 3) (by linarith)
  have hVrest : 1 / 2 * (266 / 10 * Real.log (Ko / 3)) < 20 := by linarith
  constructor
  · unfold fastEqResidual deltaVK firingRate xDSteady basicParams
    norm_num
    linarith
  · unfold fastEqResidual deltaVK firingRate xDSteady basicParams
    have harg : -2 * ((45 : ℝ) - 25) / 20 = -2 * (1 : ℝ) := by ring
    rw [harg, two_div_one_add_exp_neg_two_sub_one 1]
    have ht : (1 / 2 : ℝ) < Real.tanh 1 := tanh_one_gt_half
    rw [max_eq_right (by linarith)]
    have hden : (0 : ℝ) < 1 + 2 * (1 / 100) * (100 * Real.tanh 1) := by linarith
    have hneg_fac : 1 / (1 + 2 * (1 / 100) * (100 * Real.tanh 1)) - 1 / 2 < 0 := by
      rw [sub_neg, div_lt_iff₀ hden]; linarith
    have hsyn_neg : 5 * (100 * Real.tanh 1) *
        (1 / (1 + 2 * (1 / 100) * (100 * Real.tanh 1)) - 1 / 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg_fac
    linarith

private lemma fast_eq_residual_continuous (Ko : ℝ) : Continuous (fastEqResidual basicParams Ko) := by
  unfold fastEqResidual firingRate xDSteady basicParams
  refine Continuous.add (Continuous.add (continuous_neg) continuous_const) ?_
  have hnu : Continuous (fun V : ℝ =>
      (100 : ℝ) * max 0 (2 / (1 + Real.exp (-2 * (V - 25) / 20)) - 1)) := by
    refine Continuous.mul continuous_const (Continuous.max continuous_const ?_)
    refine Continuous.sub (Continuous.div continuous_const ?_ ?_) continuous_const
    · fun_prop
    · intro V; exact ne_of_gt (logistic_denom_pos _)
  refine Continuous.mul (Continuous.mul continuous_const hnu) ?_
  refine Continuous.sub (Continuous.div continuous_const ?_ ?_) continuous_const
  · exact Continuous.add continuous_const (Continuous.mul continuous_const hnu)
  · intro V
    have hnn : (0 : ℝ) ≤ (100 : ℝ) * max 0 (2 / (1 + Real.exp (-2 * (V - 25) / 20)) - 1) :=
      mul_nonneg (by norm_num) (le_max_left _ _)
    linarith

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Discussion: no bifurcation occurs in the fast system):
    -- At BOTH [K]_o = 8.5 mM (basic bath) and [K]_o = 13 mM (Fig. 9A dashed curve),
    -- the deterministic fast subsystem has AT LEAST THREE equilibria (rest V_0 < 25 plus two active roots
    -- V_1 in (25, 29) and V_2 in (29, 45)), and at [K]_o = 20 mM (inside the [3, 22] mM ramp) the rest
    -- state has collided past V_th = 25 mV!
    ((∀ Ko : ℝ, 85 / 10 ≤ Ko → Ko ≤ 13 →
      ∃ V0 V1 V2 : ℝ,
        V0 < 25 ∧ 25 < V1 ∧ V1 < 29 ∧ 29 < V2 ∧ V2 < 45 ∧
        fastEqResidual basicParams Ko V0 = 0 ∧
        fastEqResidual basicParams Ko V1 = 0 ∧
        fastEqResidual basicParams Ko V2 = 0) ∧
      25 < basicParams.gKleakRatio * deltaVK basicParams.nernstSlope basicParams.Ko0 20) ∧
    -- Erratum 2 (Eqs. 1 & 8): Cressman pump is strictly positive at [K]_o = 0, so Eq. 1 fails
    -- positive invariance of [K]_o > 0 (required by Nernst Eq. 7) at normalBath ([Na]_i = 25) & basic ([Na]_i = 40)
    (dKoDt normalBathParams 0 25 0 < 0 ∧ dKoDt basicParams 0 40 0 < 0) ∧
    -- Erratum 3 (Eq. 5''): Printed polynomial fit is strictly negative & discontinuous at [K]_o = 4.5 mM
    (nuBarPoly (9 / 2) = -147 / 16000000000 ∧ nuBarPoly (9 / 2) < 0) ∧
    -- Erratum 4 (Results Ionic dynamics vs Eq. 7): +1 mM [K]_o rise gives > 6.65 mV Nernst shift
    -- (> 3.32 mV leak depolarization) from 3 mM and > 2.66 mV (> 1.33 mV) even from 8.5 mM, exceeding about 1 mV
    (665 / 100 < deltaVK basicParams.nernstSlope 3 4 ∧
      332 / 100 < basicParams.gKleakRatio * deltaVK basicParams.nernstSlope 3 4 ∧
      266 / 100 < deltaVK basicParams.nernstSlope (85 / 10) (95 / 10) ∧
      133 / 100 < basicParams.gKleakRatio * deltaVK basicParams.nernstSlope (85 / 10) (95 / 10)) ∧
    -- Erratum 5 (Eq. 9 omitted g_L coupling, V_th * g_L dimensional mismatch & V_GABA -50 vs -51 mV)
    ((∀ gL1 gL2 : ℝ, gL1 ≠ gL2 → gL1 * basicParams.Vth ≠ gL2 * basicParams.Vth) ∧
      1 * basicParams.Vth < qifRheobase basicParams.qifGU basicParams.qifU1 basicParams.qifU2 ∧
      qifRheobase basicParams.qifGU basicParams.qifU1 basicParams.qifU2 < 2 * basicParams.Vth ∧
      publishedVGabaText ≠ publishedVGabaFig8 ∧
      publishedVGabaText - publishedVGabaFig8 = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Erratum 1a: 3 equilibria for any Ko in [8.5, 13]
    intro Ko hlo hhi
    have hKo_pos : 0 < Ko := by linarith
    have h29 : 0 < fastEqResidual basicParams Ko 29 := fast_eq_residual_pos_at_29 hlo
    have h25_45 := fast_eq_residual_neg_at_25_and_45 hKo_pos hhi
    obtain ⟨V1, hmem1, hz1⟩ :=
      intermediate_value_Icc (by norm_num : (25 : ℝ) ≤ 29)
        (fast_eq_residual_continuous Ko).continuousOn
        ⟨le_of_lt h25_45.1, le_of_lt h29⟩
    obtain ⟨V2, hmem2, hz2⟩ :=
      intermediate_value_Icc' (by norm_num : (29 : ℝ) ≤ 45)
        (fast_eq_residual_continuous Ko).continuousOn
        ⟨le_of_lt h25_45.2, le_of_lt h29⟩
    have hV1_gt : 25 < V1 := lt_of_le_of_ne hmem1.1 (by intro h; rw [← h] at hz1; linarith [h25_45.1])
    have hV1_lt : V1 < 29 := lt_of_le_of_ne hmem1.2 (by intro h; rw [h] at hz1; linarith [h29])
    have hV2_gt : 29 < V2 := lt_of_le_of_ne hmem2.1 (by intro h; rw [← h] at hz2; linarith [h29])
    have hV2_lt : V2 < 45 := lt_of_le_of_ne hmem2.2 (by intro h; rw [h] at hz2; linarith [h25_45.2])
    let V0 : ℝ := basicParams.gKleakRatio * deltaVK basicParams.nernstSlope basicParams.Ko0 Ko
    have hV0_lt : V0 < 25 := by
      unfold V0 deltaVK basicParams
      have hlog_lt : Real.log (Ko / 3) < 3 / 2 := by
        rw [Real.log_lt_iff_lt_exp (by linarith)]
        exact exp_three_halves_gt (Ko / 3) (by linarith)
      linarith
    have hz0 : fastEqResidual basicParams Ko V0 = 0 := by
      unfold fastEqResidual
      have hnu0 : firingRate basicParams.nuMax basicParams.Vth basicParams.kNu V0 = 0 :=
        (solution_nernst_fast_subsystem_and_qif_geometry.2.1
          basicParams.nuMax basicParams.Vth basicParams.kNu V0
          (by unfold basicParams; norm_num) (by unfold basicParams; norm_num)).2.1 (le_of_lt hV0_lt)
      rw [hnu0]
      simp [V0]
    exact ⟨V0, V1, V2, hV0_lt, hV1_gt, hV1_lt, hV2_gt, hV2_lt, hz0, hz1, hz2⟩
  · -- Erratum 1b: Border collision past V_th = 25 mV at [K]_o = 20 mM
    unfold deltaVK basicParams
    have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h17 : Real.exp 17 < (20 / 3 : ℝ) ^ 9 := by
      have hpow : Real.exp 17 = (Real.exp 1) ^ 17 := by
        rw [show (17 : ℝ) = (17 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [hpow]
      have hlt : (Real.exp 1) ^ 17 < (27183 / 10000 : ℝ) ^ 17 :=
        pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
      linarith [show (27183 / 10000 : ℝ) ^ 17 < (20 / 3 : ℝ) ^ 9 by norm_num]
    have h9 : Real.exp (17 / 9) < 20 / 3 := by
      by_contra hnot
      push Not at hnot
      have hge : (20 / 3 : ℝ) ^ 9 ≤ (Real.exp (17 / 9)) ^ 9 :=
        pow_le_pow_left₀ (by norm_num) hnot 9
      have hpow9 : (Real.exp (17 / 9)) ^ 9 = Real.exp 17 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hpow9] at hge
      linarith
    have hlog : (17 / 9 : ℝ) < Real.log (20 / 3) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr h9
    linarith
  · -- Erratum 2a: dKoDt normalBathParams 0 25 0 < 0
    unfold dKoDt ipump normalBathParams basicParams
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he4 : Real.exp 4 < (272 / 100 : ℝ) ^ 4 := by
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [hpow]
      exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h35 : Real.exp (35 / 10 - 0) < 55 := by
      have hlt : Real.exp (35 / 10 - 0) < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
      linarith [show (272 / 100 : ℝ) ^ 4 < 55 by norm_num]
    have hden_pos : (0 : ℝ) < (1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 25) / 3)) := by
      positivity
    have hden_lt : (1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 25) / 3)) < 112 := by
      have h0 : Real.exp ((25 - 25) / 3 : ℝ) = 1 := by norm_num
      rw [h0]; linarith
    have hip_gt : (2 / 10 : ℝ) / 112 <
        (2 / 10 : ℝ) / ((1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 25) / 3))) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
    linarith
  · -- Erratum 2b: dKoDt basicParams 0 40 0 < 0
    unfold dKoDt ipump basicParams
    have he1_lt : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h7 : Real.exp 7 < 34 ^ 2 := by
      have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by
        rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [hpow]
      have hlt : (Real.exp 1) ^ 7 < (27183 / 10000 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
      linarith [show (27183 / 10000 : ℝ) ^ 7 < 34 ^ 2 by norm_num]
    have h35 : Real.exp (35 / 10 - 0) < 34 := by
      have hsq : (Real.exp (35 / 10 - 0)) ^ 2 = Real.exp 7 := by
        rw [sq, ← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (35 / 10 - 0)]
    have hm5 : Real.exp ((25 - 40) / 3) < 1 / 100 := by
      have hrew : ((25 - 40) / 3 : ℝ) = -5 := by norm_num
      rw [hrew, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)).mpr (lt_trans (by norm_num) exp_five_gt)
    have hden_pos : (0 : ℝ) < (1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 40) / 3)) := by
      positivity
    have hden_lt : (1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 40) / 3)) < 40 := by
      have hprod : (1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 40) / 3)) <
          (1 + 34) * (1 + 1 / 100) :=
        mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
      linarith
    have hip_gt : (2 / 10 : ℝ) / 40 <
        (2 / 10 : ℝ) / ((1 + Real.exp (35 / 10 - 0)) * (1 + Real.exp ((25 - 40) / 3))) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
    linarith
  · -- Erratum 3: Eq. 5'' polynomial negative & discontinuous at [K]_o = 4.5 mM
    unfold nuBarPoly
    norm_num
  · -- Erratum 4: Nernst shift for +1 mM [K]_o jump exceeds about 1 mV
    unfold deltaVK basicParams
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      by_contra hnot
      push Not at hnot
      have hge : (4 / 3 : ℝ) ^ 4 ≤ (Real.exp (1 / 4)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hnot 4
      have hpow : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hpow] at hge
      linarith [show (272 / 100 : ℝ) < (4 / 3 : ℝ) ^ 4 by norm_num]
    have hlog1917 : (1 / 10 : ℝ) < Real.log ((95 / 10) / (85 / 10)) := by
      have hsimp : (95 / 10 : ℝ) / (85 / 10) = 19 / 17 := by norm_num
      rw [hsimp, Real.lt_log_iff_exp_lt (by norm_num)]
      by_contra hnot
      push Not at hnot
      have hge : (19 / 17 : ℝ) ^ 10 ≤ (Real.exp (1 / 10)) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) hnot 10
      have hpow : (Real.exp (1 / 10)) ^ 10 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hpow] at hge
      linarith [show (272 / 100 : ℝ) < (19 / 17 : ℝ) ^ 10 by norm_num]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- Erratum 5: Eq. 9 omitted g_L coupling, V_th * g_L dimensional mismatch & V_GABA -50 vs -51 mV
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro gL1 gL2 hne heq
      unfold basicParams at heq
      apply hne; linarith
    · unfold qifRheobase basicParams; norm_num
    · unfold qifRheobase basicParams; norm_num
    · unfold publishedVGabaText publishedVGabaFig8; norm_num
    · unfold publishedVGabaText publishedVGabaFig8; norm_num

end

end BioProblems.Epileptor2IctalDynamics
