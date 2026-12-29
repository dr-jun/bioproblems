import BioProblems.Statements.SynapticCurrentConductanceHomotopy
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Formal Proofs for Homotopic Mapping Between Current- and Conductance-Based Synapses

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim steady-state scaling audit of `Eq. (2)` (`[1/gamma + d/dt]^2 phi = Q[V]`) for
`arXiv:1510.00427` (`homotopy_paper.tex`).
-/

namespace BioProblems.SynapticCurrentConductanceHomotopy

noncomputable section

/-! ### Suite 1: Sigmoid Firing-Rate Bounds, Monotonicity & Exact Logistic Derivative (`Eq. 3`) -/

theorem solution_sigmoid_firing_rate_bounds_and_derivative :
    (∀ qMax theta sigma V : ℝ, 0 < qMax →
      0 < firingRate qMax theta sigma V ∧ firingRate qMax theta sigma V < qMax) ∧
    (∀ qMax theta sigma : ℝ, firingRate qMax theta sigma theta = qMax / 2) ∧
    (∀ qMax theta sigma V1 V2 : ℝ, 0 < qMax → 0 < sigma → V1 < V2 →
      firingRate qMax theta sigma V1 < firingRate qMax theta sigma V2) ∧
    (∀ qMax theta sigma V : ℝ, qMax ≠ 0 → sigma ≠ 0 →
      HasDerivAt (firingRate qMax theta sigma)
        (firingRate qMax theta sigma V * (1 - firingRate qMax theta sigma V / qMax) / sigma) V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro qMax theta sigma V hq
    unfold firingRate
    have he : 0 < Real.exp (-(V - theta) / sigma) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp (-(V - theta) / sigma) := by linarith
    refine ⟨div_pos hq hden, (div_lt_iff₀ hden).mpr (by nlinarith)⟩
  · intro qMax theta sigma
    unfold firingRate
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero]; ring
  · intro qMax theta sigma V1 V2 hq hs hlt
    unfold firingRate
    have he : Real.exp (-(V2 - theta) / sigma) < Real.exp (-(V1 - theta) / sigma) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hs)
    have hd2 : 0 < 1 + Real.exp (-(V2 - theta) / sigma) := by
      linarith [Real.exp_pos (-(V2 - theta) / sigma)]
    exact div_lt_div_of_pos_left hq hd2 (by linarith)
  · intro qMax theta sigma V hq hs
    have hlin : HasDerivAt (fun x : ℝ => -(x - theta) / sigma) (-1 / sigma) V := by
      have h1 : HasDerivAt (fun x : ℝ => (-1 / sigma) * x + theta / sigma) (-1 / sigma) V := by
        simpa using ((hasDerivAt_id V).const_mul (-1 / sigma)).add_const (theta / sigma)
      have hfn : (fun x : ℝ => (-1 / sigma) * x + theta / sigma) = (fun x : ℝ => -(x - theta) / sigma) := by
        ext x; ring
      rwa [hfn] at h1
    have hden_d : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(x - theta) / sigma))
        (Real.exp (-(V - theta) / sigma) * (-1 / sigma)) V := by
      simpa using hlin.exp.const_add 1
    have hden_ne : 1 + Real.exp (-(V - theta) / sigma) ≠ 0 := by
      linarith [Real.exp_pos (-(V - theta) / sigma)]
    have hdiv := HasDerivAt.div (hasDerivAt_const V qMax) hden_d hden_ne
    exact hdiv.congr_deriv (by
      unfold firingRate
      field_simp [hq, hs, hden_ne]
      ring)

/-! ### Suite 2: Homotopy Synaptic Current Equivalence & `V_bar` Invariance (`Eqs. 7-8`) -/

theorem solution_homotopy_current_equivalence_and_vbar_invariance :
    (∀ h g V Vbar Eb : ℝ, iSynHomotopy h g V Vbar Eb = iSynFluct h g V Vbar Eb) ∧
    (∀ g V Vbar Eb : ℝ,
      iSynHomotopy 0 g V Vbar Eb = iCur g Vbar Eb ∧
      iSynHomotopy 1 g V Vbar Eb = iCon g V Eb) ∧
    -- At `V = V_bar`, synaptic current is completely independent of homotopy parameter `h`!
    (∀ h1 h2 g Vbar Eb : ℝ,
      iSynHomotopy h1 g Vbar Vbar Eb = iSynHomotopy h2 g Vbar Vbar Eb) := by
  refine ⟨fun h g V Vbar Eb => by unfold iSynHomotopy iSynFluct iCur iCon; ring,
    fun g V Vbar Eb => by unfold iSynHomotopy iCur iCon; constructor <;> ring,
    fun h1 h2 g Vbar Eb => by unfold iSynHomotopy iCur iCon; ring⟩

/-! ### Suite 3: Shunting Effective Time Constant Compression (`Eq. 10`) -/

theorem solution_shunting_effective_time_constant_compression :
    (∀ tau1 h gTot : ℝ, 0 < tau1 → 0 ≤ h → 0 ≤ gTot →
      0 < tauH tau1 h gTot ∧ tauH tau1 h gTot ≤ tau1) ∧
    (∀ tau1 h gTot : ℝ, 0 < tau1 → 0 < h → 0 < gTot →
      tauH tau1 h gTot < tau1) ∧
    -- Monotonic shunting compression: increasing `h` or `gTot` strictly decreases `tau_h`!
    (∀ tau1 h1 h2 gTot : ℝ, 0 < tau1 → 0 ≤ h1 → h1 < h2 → 0 < gTot →
      tauH tau1 h2 gTot < tauH tau1 h1 gTot) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tau1 h gTot ht hh hg
    unfold tauH invTauH
    have h1 : 0 < 1 / tau1 := one_div_pos.mpr ht
    have hden : 0 < 1 / tau1 + h * gTot := by nlinarith
    refine ⟨one_div_pos.mpr hden, ?_⟩
    rw [div_le_iff₀ hden]
    have heq : tau1 * (1 / tau1 + h * gTot) = 1 + tau1 * (h * gTot) := by
      field_simp [ne_of_gt ht]
    nlinarith
  · intro tau1 h gTot ht hh hg
    unfold tauH invTauH
    have h1 : 0 < 1 / tau1 := one_div_pos.mpr ht
    have hden : 0 < 1 / tau1 + h * gTot := by nlinarith
    rw [div_lt_iff₀ hden]
    have heq : tau1 * (1 / tau1 + h * gTot) = 1 + tau1 * (h * gTot) := by
      field_simp [ne_of_gt ht]
    nlinarith [mul_pos ht (mul_pos hh hg)]
  · intro tau1 h1 h2 gTot ht hh1 h12 hg
    unfold tauH invTauH
    have hd1 : 0 < 1 / tau1 + h1 * gTot := by nlinarith [one_div_pos.mpr ht]
    exact div_lt_div_of_pos_left (by norm_num) hd1 (by nlinarith)

/-! ### Suite 4: Exact Equilibrium Voltage `h`-Invariance Criterion (`Eqs. 9-10`) -/

theorem solution_equilibrium_voltage_invariance_criterion :
    ∀ tau1 h Vbar Ee Ei Ex muPhiE muPhiI muPhiX : ℝ,
      0 < tau1 → 0 < invTauH tau1 h (muPhiE + muPhiI + muPhiX) →
      (eqVoltage3 tau1 h Vbar Ee Ei Ex muPhiE muPhiI muPhiX = Vbar ↔
        Vbar / tau1 = (Ee - Vbar) * muPhiE + (Ei - Vbar) * muPhiI + (Ex - Vbar) * muPhiX) := by
  intro tau1 h Vbar Ee Ei Ex muPhiE muPhiI muPhiX ht hden
  unfold eqVoltage3
  unfold invTauH at hden ⊢
  rw [div_eq_iff (ne_of_gt hden)]
  have h1 : Vbar * (1 / tau1 + h * (muPhiE + muPhiI + muPhiX)) =
      Vbar / tau1 + h * Vbar * (muPhiE + muPhiI + muPhiX) := by
    field_simp [ne_of_gt ht]
  rw [h1]
  constructor <;> intro heq <;> linarith

/-! ### Suite 5: Verbatim Audit of `Eq. (2)` Steady-State `gamma^2` Scaling (`homotopy_paper.tex`) -/

theorem solution_verbatim_audit_eq2_steady_state_scaling :
    -- Printed Eq. (2) `[1/gamma + d/dt]^2 phi = Q[V]` at steady state `(d/dt = 0)` gives `(1/gamma)^2 * phi = Q`,
    -- i.e. `phi_printed = gamma^2 * Q`, whereas canonical Robinson `[1 + (1/gamma) d/dt]^2 phi = Q` gives `phi = Q`!
    (∀ gamma Q : ℝ, gamma ≠ 0 →
      (1 / gamma) ^ 2 * (gamma ^ 2 * Q) = Q) ∧
    (∀ gamma Q : ℝ, 0 < gamma → gamma ≠ 1 → 0 < Q →
      gamma ^ 2 * Q ≠ Q) := by
  refine ⟨?_, ?_⟩
  · intro gamma Q hg
    field_simp [hg]
  · intro gamma Q hg hne hQ heq
    have hsq : gamma ^ 2 = 1 := by
      have h1 : (gamma ^ 2 - 1) * Q = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact absurd h2 (ne_of_gt hQ)
    have hfac : (gamma - 1) * (gamma + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact hne (by linarith)
    · linarith

end

end BioProblems.SynapticCurrentConductanceHomotopy
