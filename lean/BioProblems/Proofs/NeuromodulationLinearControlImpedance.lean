import BioProblems.Statements.NeuromodulationLinearControlImpedance

/-!
# Formal Proofs for Spiking Neuromodulation Linear Control & Ionic Impedance

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
both verbatim published errata (`Eq. 14` omitting A-type static conductance `gA * a_inf^3 * b_inf`
from `gamma_0(v_0)` and `Eq. 6` silently setting `C = 1`) for Forni and Sepulchre (2026,
`arXiv:2611.08571`, `root_V5_arxiv.tex`).
-/

namespace BioProblems.NeuromodulationLinearControlImpedance

noncomputable section

/-! ### Suite 1: FitzHugh-Nagumo Closed-Loop Transfer Function Reduction (`Eqs. 1-8`) -/

theorem solution_fhn_closed_loop_transfer_function :
    ∀ C v0 tau b s : ℝ, C ≠ 0 → s ≠ 0 → tau * s + b ≠ 0 →
      fhnCharPoly C v0 tau b s ≠ 0 →
      closedLoopTF C (fhnImpedance v0 tau b s) s =
        (tau * s + b) / fhnCharPoly C v0 tau b s := by
  intro C v0 tau b s hC hs hts _
  unfold closedLoopTF fhnImpedance fhnCharPoly
  have hCs : C * s ≠ 0 := mul_ne_zero hC hs
  have hrel : 1 + (-(1 - v0 ^ 2) + 1 / (tau * s + b)) / (C * s) =
      (C * tau * s ^ 2 + (C * b - tau * (1 - v0 ^ 2)) * s + (1 - b * (1 - v0 ^ 2))) /
        (C * s * (tau * s + b)) := by
    rw [eq_div_iff (mul_ne_zero hCs hts), add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hCs,
      add_mul, one_div_mul_cancel hts]
    ring
  rw [hrel, div_div_eq_mul_div, ← mul_assoc, one_div_mul_cancel hCs, one_mul]

/-! ### Suite 2: Routh-Hurwitz Local Stability & Hopf Criticality (`Eq. 2`) -/

theorem solution_fhn_routh_hurwitz_stability :
    -- At `C = 1`, `fhnCharPoly / tau = s^2 + c_1 s + c_0` identically
    (∀ v0 tau b s : ℝ, tau ≠ 0 →
      fhnCharPoly 1 v0 tau b s / tau = s ^ 2 + fhnC1 v0 tau b * s + fhnC0 v0 tau b) ∧
    -- For `tau > 0, b > 0`, Routh-Hurwitz stability `c_1 > 0 ∧ c_0 > 0` holds iff `1 - v0^2 < min(b/tau, 1/b)`
    (∀ v0 tau b : ℝ, 0 < tau → 0 < b →
      ((0 < fhnC1 v0 tau b ∧ 0 < fhnC0 v0 tau b) ↔
        (1 - v0 ^ 2 < b / tau ∧ 1 - v0 ^ 2 < 1 / b))) ∧
    -- Whenever `|v0| >= 1`, both `c_1 > 0` and `c_0 > 0` hold unconditionally for all `tau > 0, b > 0`!
    (∀ v0 tau b : ℝ, 0 < tau → 0 < b → 1 ≤ v0 ^ 2 →
      0 < fhnC1 v0 tau b ∧ 0 < fhnC0 v0 tau b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v0 tau b s htau
    unfold fhnCharPoly fhnC1 fhnC0
    field_simp [htau]
  · intro v0 tau b htau hb
    unfold fhnC1 fhnC0
    constructor
    · rintro ⟨h1, h0⟩
      refine ⟨by linarith, ?_⟩
      have hnum : 0 < 1 - b * (1 - v0 ^ 2) := (div_pos_iff_of_pos_right htau).mp h0
      rw [lt_div_iff₀ hb]; linarith
    · rintro ⟨h1, h0⟩
      refine ⟨by linarith, div_pos ?_ htau⟩
      have := (lt_div_iff₀ hb).mp h0; linarith
  · intro v0 tau b htau hb hv
    unfold fhnC1 fhnC0
    have hbt : 0 < b / tau := div_pos hb htau
    refine ⟨by linarith, div_pos (by nlinarith) htau⟩

/-! ### Suite 3: Connor-Stevens Differential Ionic Gain Sign Laws (`Eqs. 14, 16`) -/

theorem solution_connor_stevens_differential_gain_signs :
    ∀ gNa gK gA mInf hInf nInf aInf bInf v0 eNa eK eA dm dh dn da db : ℝ,
      0 ≤ gNa → 0 ≤ gK → 0 ≤ gA →
      0 < mInf → 0 < hInf → 0 < nInf → 0 < aInf → 0 < bInf →
      eK < v0 → v0 < eNa → eA ≤ v0 →
      0 < dm → dh < 0 → 0 < dn → 0 < da → db < 0 →
      gammaM gNa mInf hInf v0 eNa dm ≤ 0 ∧
      0 ≤ gammaH gNa mInf v0 eNa dh ∧
      0 ≤ gammaN gK nInf v0 eK dn ∧
      0 ≤ gammaA gA aInf bInf v0 eA da ∧
      gammaB gA aInf v0 eA db ≤ 0 := by
  intro gNa gK gA m h n a b v0 eNa eK eA dm dh dn da db
    hgNa hgK hgA hm hh hn ha hb heK heNa heA hdm hdh hdn hda hdb
  unfold gammaM gammaH gammaN gammaA gammaB
  have h1 : 0 ≤ 3 * gNa * m ^ 2 * h := by positivity
  have h2 : (v0 - eNa) * dm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdm)
  have h3 : 0 ≤ gNa * m ^ 3 := by positivity
  have h4 : 0 ≤ (v0 - eNa) * dh := mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt hdh)
  have h5 : 0 ≤ 4 * gK * n ^ 3 := by positivity
  have h6 : 0 ≤ (v0 - eK) * dn := mul_nonneg (by linarith) (le_of_lt hdn)
  have h7 : 0 ≤ 3 * gA * a ^ 2 * b := by positivity
  have h8 : 0 ≤ (v0 - eA) * da := mul_nonneg (by linarith) (le_of_lt hda)
  have h9 : 0 ≤ gA * a ^ 3 := by positivity
  have h10 : (v0 - eA) * db ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hdb)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 3 * gNa * m ^ 2 * h * (v0 - eNa) * dm = (3 * gNa * m ^ 2 * h) * ((v0 - eNa) * dm) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  · have : gNa * m ^ 3 * (v0 - eNa) * dh = (gNa * m ^ 3) * ((v0 - eNa) * dh) := by ring
    rw [this]; exact mul_nonneg h3 h4
  · have : 4 * gK * n ^ 3 * (v0 - eK) * dn = (4 * gK * n ^ 3) * ((v0 - eK) * dn) := by ring
    rw [this]; exact mul_nonneg h5 h6
  · have : 3 * gA * a ^ 2 * b * (v0 - eA) * da = (3 * gA * a ^ 2 * b) * ((v0 - eA) * da) := by ring
    rw [this]; exact mul_nonneg h7 h8
  · have : gA * a ^ 3 * (v0 - eA) * db = (gA * a ^ 3) * ((v0 - eA) * db) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos h9 h10

/-! ### Suite 4: Strict Positive Feedback of Sodium Activation (`Eq. 16`) & Static Conductance Nonnegativity -/

theorem solution_strict_sodium_positive_feedback :
    (∀ gNa mInf hInf v0 eNa dm : ℝ,
      0 < gNa → 0 < mInf → 0 < hInf → v0 < eNa → 0 < dm →
      gammaM gNa mInf hInf v0 eNa dm < 0) ∧
    (∀ gNa gK gL gA mInf hInf nInf aInf bInf : ℝ,
      0 ≤ gNa → 0 ≤ gK → 0 ≤ gL → 0 ≤ gA →
      0 ≤ mInf → 0 ≤ hInf → 0 ≤ nInf → 0 ≤ aInf → 0 ≤ bInf →
      0 ≤ gamma0Exact gNa gK gL gA mInf hInf nInf aInf bInf) := by
  refine ⟨?_, ?_⟩
  · intro gNa m h v0 eNa dm hg hm hh hv hdm
    unfold gammaM
    have hpos : 0 < 3 * gNa * m ^ 2 * h * dm := by positivity
    have hneg : v0 - eNa < 0 := by linarith
    nlinarith
  · intro gNa gK gL gA m h n a b hgNa hgK hgL hgA hm hh hn ha hb
    unfold gamma0Exact; positivity

/-! ### Suite 5: Verbatim Published Errata in `Eq. (14)` (Missing `gA a^3 b`) & `Eq. (6)` (Dropped `C`) -/

theorem solution_verbatim_errata_eq14_missing_gA_and_eq6_capacitance :
    -- Erratum 1: Exact `gamma_0` exceeds printed Eq. (14) `gamma_0` by `gA * a_inf^3 * b_inf > 0`
    (∀ gNa gK gL gA mInf hInf nInf aInf bInf : ℝ,
      gamma0Exact gNa gK gL gA mInf hInf nInf aInf bInf -
        gamma0Printed gNa gK gL mInf hInf nInf = gA * aInf ^ 3 * bInf) ∧
    (∀ gNa gK gL gA mInf hInf nInf aInf bInf : ℝ,
      0 < gA → 0 < aInf → 0 < bInf →
      gamma0Printed gNa gK gL mInf hInf nInf <
        gamma0Exact gNa gK gL gA mInf hInf nInf aInf bInf) ∧
    -- Erratum 2: Exact capacitance-retained FHN denominator differs from printed Eq. (6) (`C = 1`) by `(C - 1) * s * (tau * s + b)`
    (∀ C v0 tau b s : ℝ,
      fhnCharPoly C v0 tau b s - fhnCharPoly 1 v0 tau b s = (C - 1) * s * (tau * s + b)) ∧
    (fhnCharPoly 2 0 1 1 1 = 3 ∧ fhnCharPoly 1 0 1 1 1 = 1) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => by unfold gamma0Exact gamma0Printed; ring, ?_,
    fun _ _ _ _ _ => by unfold fhnCharPoly; ring, nonvacuous.2⟩
  intro gNa gK gL gA m h n a b hgA ha hb
  unfold gamma0Exact gamma0Printed
  have : 0 < gA * a ^ 3 * b := by positivity
  linarith

end

end BioProblems.NeuromodulationLinearControlImpedance
