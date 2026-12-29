import BioProblems.Statements.RapheLocusCoeruleusPacemaker

/-!
# Formal Proofs for Simplified Pacemaker Models of Raphe & Locus Coeruleus Neurons

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
two verbatim published errata (`L576`, `L477-L478`) for Tuckwell, Zhou & Penington (2015,
`arXiv:1508.05468`).
-/

namespace BioProblems.RapheLocusCoeruleusPacemaker

noncomputable section

/-! ### Suite 1: Cubic Nullcline Sign Structure & Tangent-Case Refutation (`L310, L477-L478`) -/

theorem solution_cubic_nullcline_sign_structure_and_tangent_refutation :
    -- For `alpha > 0` and `V1 < V2 < V3`:
    -- `f(V) < 0` on `(V1, V2)` and `(V3, infty)`, `f(V) > 0` on `(-infty, V1)` and `(V2, V3)`
    (∀ alpha V1 V2 V3 V : ℝ, 0 < alpha → V1 < V2 → V2 < V3 →
      (V < V1 → 0 < cubicF alpha V1 V2 V3 V) ∧
      (V1 < V → V < V2 → cubicF alpha V1 V2 V3 V < 0) ∧
      (V2 < V → V < V3 → 0 < cubicF alpha V1 V2 V3 V) ∧
      (V3 < V → cubicF alpha V1 V2 V3 V < 0)) ∧
    -- Tangent case `V1 = V2 < V3`: `0 <= f(V)` iff `V <= V3`, and `f(V) < 0` strictly for every `V > V3`!
    (∀ alpha V1 V3 V : ℝ, 0 < alpha → V1 < V3 →
      (V ≤ V3 → 0 ≤ cubicF alpha V1 V1 V3 V) ∧
      (V3 < V → cubicF alpha V1 V1 V3 V < 0)) := by
  refine ⟨?_, ?_⟩
  · intro alpha V1 V2 V3 V ha h12 h23
    unfold cubicF
    refine ⟨fun hV => div_pos ?_ ha, fun h1 h2 => div_neg_of_neg_of_pos ?_ ha,
      fun h2 h3 => div_pos ?_ ha, fun h3 => div_neg_of_neg_of_pos ?_ ha⟩
    · have a : V - V1 < 0 := by linarith
      have b : V - V2 < 0 := by linarith
      have c : 0 < V3 - V := by linarith
      exact mul_pos (mul_pos_of_neg_of_neg a b) c
    · have a : 0 < V - V1 := by linarith
      have b : V - V2 < 0 := by linarith
      have c : 0 < V3 - V := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a b) c
    · have a : 0 < V - V1 := by linarith
      have b : 0 < V - V2 := by linarith
      have c : 0 < V3 - V := by linarith
      exact mul_pos (mul_pos a b) c
    · have a : 0 < V - V1 := by linarith
      have b : 0 < V - V2 := by linarith
      have c : V3 - V < 0 := by linarith
      exact mul_neg_of_pos_of_neg (mul_pos a b) c
  · intro alpha V1 V3 V ha h13
    unfold cubicF
    refine ⟨fun hV => div_nonneg (mul_nonneg (mul_self_nonneg (V - V1)) (by linarith)) (le_of_lt ha),
      fun hV => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)) ha⟩

/-! ### Suite 2: Two-Component Jacobian Trace, Determinant & Bifurcation Identities (`L298-L300, L578, L602`) -/

theorem solution_two_component_jacobian_trace_det_and_bifurcations :
    -- Exact Jacobian `[[f'(V), -lam], [g'(V) + k R, k V]]`:
    -- Trace = `f'(V) + k V`, Det = `k V f'(V) + lam (g'(V) + k R)`.
    -- At Hopf bifurcation (`tr = 0` and `det > 0`): `f'(V) = -k V` and `lam (g'(V) + k R) > (k V)^2`.
    -- At Saddle-Node bifurcation (`det = 0`, `V != 0`, `k > 0`): `f'(V) = -lam (g'(V) + k R) / (k V)`.
    (∀ f' lam g' k R V : ℝ,
      let tr := f' + k * V
      let det := f' * (k * V) - (-lam) * (g' + k * R)
      (tr = 0 ∧ 0 < det → f' = -(k * V) ∧ (k * V) ^ 2 < lam * (g' + k * R)) ∧
      (det = 0 ∧ k * V ≠ 0 → f' = -(lam * (g' + k * R)) / (k * V))) ∧
    -- Exact derivative expansion of cubic `f'(V)` equals `-3 V^2 + 2(V1+V2+V3)V - (V1 V2 + V1 V3 + V2 V3)` over `alpha`
    (∀ alpha V1 V2 V3 V : ℝ,
      cubicFDeriv alpha V1 V2 V3 V =
        (-3 * V ^ 2 + 2 * (V1 + V2 + V3) * V - (V1 * V2 + V1 * V3 + V2 * V3)) / alpha) := by
  refine ⟨?_, fun alpha V1 V2 V3 V => by unfold cubicFDeriv; ring⟩
  intro f' lam g' k R V
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨htr, hdet⟩
    have hf : f' = -(k * V) := by linarith
    refine ⟨hf, ?_⟩
    rw [hf] at hdet
    nlinarith
  · rintro ⟨hdet, hkv⟩
    have hmul : f' * (k * V) = -(lam * (g' + k * R)) := by linarith
    exact (eq_div_iff hkv).mpr hmul

/-! ### Suite 3: Hodgkin-Huxley Boltzmann Gating Bounds & Strict Monotonicity (`L662, L668, L679`) -/

theorem solution_hh_boltzmann_gating_bounds_and_monotonicity :
    -- Both `boltzAct` and `boltzInact` lie strictly in `(0, 1)`, equal `1/2` at `V = Vhalf`,
    -- `boltzAct` is strictly increasing, `boltzInact` is strictly decreasing, and `boltzAct + boltzInact = 1`!
    ∀ Vhalf kSlope V1 V2 : ℝ, 0 < kSlope →
      0 < boltzAct Vhalf kSlope V1 ∧ boltzAct Vhalf kSlope V1 < 1 ∧
      0 < boltzInact Vhalf kSlope V1 ∧ boltzInact Vhalf kSlope V1 < 1 ∧
      boltzAct Vhalf kSlope Vhalf = 1 / 2 ∧
      boltzAct Vhalf kSlope V1 + boltzInact Vhalf kSlope V1 = 1 ∧
      (V1 < V2 → boltzAct Vhalf kSlope V1 < boltzAct Vhalf kSlope V2 ∧
        boltzInact Vhalf kSlope V2 < boltzInact Vhalf kSlope V1) := by
  intro Vhalf kSlope V1 V2 hk
  unfold boltzAct boltzInact
  have hex1 : 0 < Real.exp (-(V1 - Vhalf) / kSlope) := Real.exp_pos _
  have hex2 : 0 < Real.exp ((V1 - Vhalf) / kSlope) := Real.exp_pos _
  have hprod : Real.exp (-(V1 - Vhalf) / kSlope) * Real.exp ((V1 - Vhalf) / kSlope) = 1 := by
    rw [← Real.exp_add]; have h0 : -(V1 - Vhalf) / kSlope + (V1 - Vhalf) / kSlope = 0 := by ring
    rw [h0, Real.exp_zero]
  refine ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
    div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
    by simp only [sub_self, neg_zero, zero_div, Real.exp_zero]; norm_num, ?_, ?_⟩
  · have hd1 : 1 + Real.exp (-(V1 - Vhalf) / kSlope) ≠ 0 := by linarith
    have hd2 : 1 + Real.exp ((V1 - Vhalf) / kSlope) ≠ 0 := by linarith
    field_simp [hd1, hd2]
    have hneg : -((V1 - Vhalf) / kSlope) = -(V1 - Vhalf) / kSlope := by ring
    rw [hneg]
    linear_combination -hprod
  · intro hlt
    have heA : Real.exp (-(V2 - Vhalf) / kSlope) < Real.exp (-(V1 - Vhalf) / kSlope) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hk)
    have heI : Real.exp ((V1 - Vhalf) / kSlope) < Real.exp ((V2 - Vhalf) / kSlope) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hk)
    refine ⟨div_lt_div_of_pos_left one_pos (by linarith [Real.exp_pos (-(V2 - Vhalf) / kSlope)]) (by linarith),
      div_lt_div_of_pos_left one_pos (by linarith) (by linarith)⟩

/-! ### Suite 4: Channel Time Constants & Steady-State Current Threshold (`L664, L670, L681, L764`) -/

theorem solution_channel_time_constants_and_steady_current_threshold :
    -- Gaussian time constant (`L664, L670`): `a < tauGauss(V) <= a + b` with peak `a + b` at `V = V0`
    (∀ a b V0 k0 V : ℝ, 0 < b →
      a < tauGauss a b V0 k0 V ∧ tauGauss a b V0 k0 V ≤ a + b ∧ tauGauss a b V0 k0 V0 = a + b) ∧
    -- Hyperbolic-secant KDR time constant (`L681`): `a < tauCosh(V) <= a + b` with peak `a + b` at `V = V0`
    (∀ a b V0 k0 V : ℝ, 0 < b →
      a < tauCosh a b V0 k0 V ∧ tauCosh a b V0 k0 V ≤ a + b ∧ tauCosh a b V0 k0 V0 = a + b) ∧
    -- Steady-state current threshold (`L764-L776`): `0 < F_inf(V) - mu <-> mu < F_inf(V)`
    (∀ Finf mu : ℝ, 0 < Finf - mu ↔ mu < Finf) := by
  refine ⟨?_, ?_, fun _ _ => sub_pos⟩
  · intro a b V0 k0 V hb
    unfold tauGauss
    have hex_pos : 0 < Real.exp (-((V - V0) / k0) ^ 2) := Real.exp_pos _
    have hex_le : Real.exp (-((V - V0) / k0) ^ 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))
    refine ⟨by nlinarith, by nlinarith, by simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, mul_one]⟩
  · intro a b V0 k0 V hb
    unfold tauCosh
    have hc_ge : 1 ≤ Real.cosh ((V - V0) / k0) := Real.one_le_cosh _
    have hc_pos : 0 < Real.cosh ((V - V0) / k0) := lt_of_lt_of_le one_pos hc_ge
    have hdiv_le : b / Real.cosh ((V - V0) / k0) ≤ b :=
      (div_le_iff₀ hc_pos).mpr (by nlinarith)
    refine ⟨by linarith [div_pos hb hc_pos], by linarith,
      by simp only [sub_self, zero_div, Real.cosh_zero, div_one]⟩

/-! ### Suite 5: Verbatim Published Errata in `Eq. (equilibriumEqn)` (`L576`) & `L477-L478` -/

theorem solution_verbatim_errata_equilibrium_missing_kv_and_cubic_sign :
    -- Erratum 1 (`L576`): `Eq. (equilibriumEqn)` drops `1 / (k V)` from the `R`-nullcline (`L563-L564`).
    -- For every subthreshold voltage `V < 0` and `eps, k > 0`, the true `R`-nullcline is STRICTLY POSITIVE
    -- while the printed RHS `rNullclinePrinted` is STRICTLY NEGATIVE (opposite signs and ratio `1 / (k V)`!).
    (∀ eps Va ka k V : ℝ, 0 < eps → 0 < k → V < 0 →
      rNullclineTrue eps Va ka k V = rNullclinePrinted eps Va ka V / (k * V) ∧
      0 < rNullclineTrue eps Va ka k V ∧
      rNullclinePrinted eps Va ka V < 0 ∧
      rNullclineTrue eps Va ka k V ≠ rNullclinePrinted eps Va ka V) ∧
    -- Erratum 2 (`L477-L478`): concrete refutation at `V1 = V2 = -60, V3 = 20, alpha > 0, V = 21`
    (∀ alpha : ℝ, 0 < alpha → cubicF alpha (-60) (-60) 20 21 < 0) := by
  refine ⟨?_, ?_⟩
  · intro eps Va ka k V heps hk hV
    unfold rNullclineTrue rNullclinePrinted logisticRec
    have hden : 0 < 1 + Real.exp (-(V - Va) / ka) := by linarith [Real.exp_pos (-(V - Va) / ka)]
    have hg : 0 < eps / (1 + Real.exp (-(V - Va) / ka)) := div_pos heps hden
    have hkv : k * V < 0 := mul_neg_of_pos_of_neg hk hV
    have htrue : 0 < -(eps / (1 + Real.exp (-(V - Va) / ka))) / (k * V) :=
      div_pos_of_neg_of_neg (neg_lt_zero.mpr hg) hkv
    have hprint : -(eps / (1 + Real.exp (-(V - Va) / ka))) < 0 := neg_lt_zero.mpr hg
    exact ⟨rfl, htrue, hprint, ne_of_gt (lt_trans hprint htrue)⟩
  · intro alpha ha
    unfold cubicF
    exact div_neg_of_neg_of_pos (by norm_num) ha

end

end BioProblems.RapheLocusCoeruleusPacemaker
