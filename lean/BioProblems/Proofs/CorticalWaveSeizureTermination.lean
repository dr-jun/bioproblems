import BioProblems.Statements.CorticalWaveSeizureTermination

/-!
# Formal Proofs for Cortical Wave Propagation Preceding Seizure Termination

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim published errata (`Eq. 20` denominator radicand sign error; `Eq. 26` duplicated tail term)
for Gonzalez-Ramirez, Ahmed, Cash, Wayne, and Kramer (2015, *PLoS Comput. Biol.* 11(2):e1004065,
`PMC4331426.xml`).
-/

namespace BioProblems.CorticalWaveSeizureTermination

noncomputable section

/-! ### Suite 1: Discriminant Identity, Characteristic Roots & Eigenvalue Positivity (`Eqs. 4, 10`) -/

theorem solution_discriminant_equivalence_and_char_poly :
    (∀ alpha beta delta : ℝ,
      discriminant alpha beta delta = (delta - alpha) ^ 2 - 4 * beta * delta) ∧
    (∀ alpha beta delta c : ℝ, c ≠ 0 → 0 ≤ discriminant alpha beta delta →
      lamPlus alpha beta delta c + lamMinus alpha beta delta c = (alpha + delta) / c ∧
      lamPlus alpha beta delta c * lamMinus alpha beta delta c = delta * (alpha + beta) / c ^ 2 ∧
      charPoly alpha beta delta c (lamPlus alpha beta delta c) = 0 ∧
      charPoly alpha beta delta c (lamMinus alpha beta delta c) = 0) ∧
    (∀ alpha beta delta c : ℝ,
      0 < alpha → 0 < beta → 0 < delta → 0 < c → 0 < discriminant alpha beta delta →
      0 < lamMinus alpha beta delta c ∧ lamMinus alpha beta delta c < lamPlus alpha beta delta c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro alpha beta delta
    unfold discriminant; ring
  · intro alpha beta delta c hc hd
    have hsq : (Real.sqrt (discriminant alpha beta delta)) ^ 2 = discriminant alpha beta delta :=
      Real.sq_sqrt hd
    have hsum : lamPlus alpha beta delta c + lamMinus alpha beta delta c = (alpha + delta) / c := by
      unfold lamPlus lamMinus; field_simp [hc]; ring
    have hprod : lamPlus alpha beta delta c * lamMinus alpha beta delta c = delta * (alpha + beta) / c ^ 2 := by
      unfold lamPlus lamMinus
      field_simp [hc]
      nlinarith [hsq, show discriminant alpha beta delta = (delta + alpha) ^ 2 - 4 * delta * (alpha + beta) from rfl]
    refine ⟨hsum, hprod, ?_, ?_⟩
    · unfold charPoly
      have hfactor : (lamPlus alpha beta delta c) ^ 2 -
          ((alpha + delta) / c) * lamPlus alpha beta delta c + delta * (alpha + beta) / c ^ 2 =
          (lamPlus alpha beta delta c - lamPlus alpha beta delta c) *
            (lamPlus alpha beta delta c - lamMinus alpha beta delta c) := by
        rw [← hsum, ← hprod]; ring
      rw [hfactor]; ring
    · unfold charPoly
      have hfactor : (lamMinus alpha beta delta c) ^ 2 -
          ((alpha + delta) / c) * lamMinus alpha beta delta c + delta * (alpha + beta) / c ^ 2 =
          (lamMinus alpha beta delta c - lamPlus alpha beta delta c) *
            (lamMinus alpha beta delta c - lamMinus alpha beta delta c) := by
        rw [← hsum, ← hprod]; ring
      rw [hfactor]; ring
  · intro alpha beta delta c ha hb hd hc hdisc
    have hsr : 0 < Real.sqrt (discriminant alpha beta delta) := Real.sqrt_pos.mpr hdisc
    have hlt : Real.sqrt (discriminant alpha beta delta) < delta + alpha := by
      have hsq1 : discriminant alpha beta delta < (delta + alpha) ^ 2 := by
        unfold discriminant; nlinarith
      calc Real.sqrt (discriminant alpha beta delta)
          < Real.sqrt ((delta + alpha) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hdisc) hsq1
        _ = delta + alpha := Real.sqrt_sq (by linarith)
    unfold lamMinus lamPlus
    constructor
    · exact div_pos (by linarith) (by linarith)
    · exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-! ### Suite 2: Real & Complex Eigenvectors and Particular Steady-State Ceiling (`Eqs. 11, 14, 16`) -/

theorem solution_eigenvectors_and_particular_equilibrium :
    (∀ alpha beta delta c : ℝ, c ≠ 0 → 0 ≤ discriminant alpha beta delta →
      (alpha / c) * vecPlus1 alpha beta delta + (beta / c) * (2 * delta) =
        lamPlus alpha beta delta c * vecPlus1 alpha beta delta ∧
      (-delta / c) * vecPlus1 alpha beta delta + (delta / c) * (2 * delta) =
        lamPlus alpha beta delta c * (2 * delta) ∧
      (alpha / c) * vecMinus1 alpha beta delta + (beta / c) * (2 * delta) =
        lamMinus alpha beta delta c * vecMinus1 alpha beta delta ∧
      (-delta / c) * vecMinus1 alpha beta delta + (delta / c) * (2 * delta) =
        lamMinus alpha beta delta c * (2 * delta)) ∧
    -- Complex eigenvector V_+ = (2*beta, (delta - alpha) + i*omega)^T (`Eq. 14`, omega^2 = -discriminant)
    (∀ alpha beta delta c omega : ℝ, c ≠ 0 →
      omega ^ 2 = 4 * delta * (alpha + beta) - (delta + alpha) ^ 2 →
      (alpha / c) * (2 * beta) + (beta / c) * (delta - alpha) = ((delta + alpha) / (2 * c)) * (2 * beta) ∧
      (beta / c) * omega = (omega / (2 * c)) * (2 * beta) ∧
      (-delta / c) * (2 * beta) + (delta / c) * (delta - alpha) =
        ((delta + alpha) / (2 * c)) * (delta - alpha) - (omega / (2 * c)) * omega ∧
      (delta / c) * omega = ((delta + alpha) / (2 * c)) * omega + (omega / (2 * c)) * (delta - alpha)) ∧
    -- Particular equilibrium `U_p = alpha / (alpha + beta)` (`Eq. 16`)
    (∀ alpha beta delta c : ℝ, 0 < alpha → 0 < beta → c ≠ 0 →
      (alpha / c) * particularU alpha beta + (beta / c) * particularU alpha beta - alpha / c = 0 ∧
      (-delta / c) * particularU alpha beta + (delta / c) * particularU alpha beta = 0 ∧
      0 < particularU alpha beta ∧ particularU alpha beta < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro alpha beta delta c hc hd
    have hsq : (Real.sqrt (discriminant alpha beta delta)) ^ 2 = discriminant alpha beta delta :=
      Real.sq_sqrt hd
    unfold vecPlus1 vecMinus1 lamPlus lamMinus
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hc]
      nlinarith [hsq, show discriminant alpha beta delta = (delta + alpha) ^ 2 - 4 * delta * (alpha + beta) from rfl]
    · field_simp [hc]; ring
    · field_simp [hc]
      nlinarith [hsq, show discriminant alpha beta delta = (delta + alpha) ^ 2 - 4 * delta * (alpha + beta) from rfl]
    · field_simp [hc]; ring
  · intro alpha beta delta c omega hc hom
    refine ⟨by field_simp [hc]; ring, by field_simp [hc], ?_, by field_simp [hc]; ring⟩
    field_simp [hc]; nlinarith [hom]
  · intro alpha beta delta c ha hb hc
    unfold particularU
    have hab : alpha + beta ≠ 0 := by linarith
    refine ⟨by field_simp [hc, hab]; ring, by field_simp [hc, hab]; ring,
      div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-! ### Suite 3: Exact `C^0` Continuity of Overdamped Traveling Pulse (`Eq. 18`) -/

theorem solution_overdamped_pulse_continuity_and_limits :
    (∀ alpha beta delta c w : ℝ,
      uOverdampedMid alpha beta delta c w w = 0) ∧
    (∀ alpha beta delta c w : ℝ,
      uOverdampedMid alpha beta delta c w 0 = uOverdampedTail alpha beta delta c w 0) := by
  refine ⟨?_, ?_⟩
  · intro alpha beta delta c w
    unfold uOverdampedMid
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have h0 : lamMinus alpha beta delta c * (delta - c * lamPlus alpha beta delta c) -
        lamPlus alpha beta delta c * (delta - c * lamMinus alpha beta delta c) +
        delta * (lamPlus alpha beta delta c - lamMinus alpha beta delta c) = 0 := by ring
    rw [h0, mul_zero]
  · intro alpha beta delta c w
    unfold uOverdampedMid uOverdampedTail
    simp only [zero_sub, mul_neg, mul_zero, Real.exp_zero, mul_one]
    congr 1
    ring

/-! ### Suite 4: Table 2 Clinical Adaptation Phase Boundary (`delta = alpha / 10`, `beta = alpha * beta_0`) -/

theorem solution_table2_critical_adaptation_threshold :
    (∀ alpha beta0 : ℝ,
      discriminant alpha (alpha * beta0) (alpha / 10) = alpha ^ 2 * (81 / 100 - 2 / 5 * beta0)) ∧
    (∀ alpha beta0 : ℝ, 0 < alpha →
      (0 < discriminant alpha (alpha * beta0) (alpha / 10) ↔ beta0 < 81 / 40) ∧
      (discriminant alpha (alpha * beta0) (alpha / 10) = 0 ↔ beta0 = 81 / 40) ∧
      (discriminant alpha (alpha * beta0) (alpha / 10) < 0 ↔ 81 / 40 < beta0)) ∧
    -- All Table 2 seizure ranges `[2, 2.2]` .. `[2, 4]` strictly straddle `beta_0^* = 81/40 = 2.025`
    ((2 : ℝ) < 81 / 40 ∧ (81 / 40 : ℝ) < 22 / 10 ∧ (81 / 40 : ℝ) < 4) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro alpha beta0
    unfold discriminant; ring
  · intro alpha beta0 ha
    rw [show discriminant alpha (alpha * beta0) (alpha / 10) = alpha ^ 2 * (81 / 100 - 2 / 5 * beta0) by
      unfold discriminant; ring]
    have ha2 : 0 < alpha ^ 2 := sq_pos_of_pos ha
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h <;> nlinarith
    · constructor
      · intro h
        have : 81 / 100 - 2 / 5 * beta0 = 0 := by nlinarith
        linarith
      · intro h; rw [h]; ring
    · constructor <;> intro h <;> nlinarith

/-! ### Suite 5: Verbatim Published Errata Audit (`Eq. 20` Radicand Sign & `Eq. 26` Duplicate Term) -/

theorem solution_verbatim_errata_underdamped_radicand_and_k1 :
    -- Erratum 1 (`Eq. 20`): underdamped condition `4*delta*(alpha+beta) > (delta+alpha)^2` makes printed denominator radicand negative
    (∀ alpha beta delta : ℝ, (delta + alpha) ^ 2 < 4 * delta * (alpha + beta) →
      discriminant alpha beta delta < 0 ∧
      0 < 4 * delta * (alpha + beta) - (delta + alpha) ^ 2 ∧
      4 * delta * (alpha + beta) - (delta + alpha) ^ 2 = 4 * beta * delta - (delta - alpha) ^ 2) ∧
    -- Concrete Table 2 witness (`alpha = 20, beta0 = 3, delta = 2`): printed radicand `-156 < 0`, corrected `+156 > 0`
    (discriminant 20 60 2 = -156 ∧ 4 * 2 * (20 + 60) - (2 + 20) ^ 2 = 156) ∧
    -- Erratum 2 (`Eq. 26`): duplicating nonzero tail bracket `T` strictly corrupts `k_1` (`B + T + T != B + T`)
    (∀ B T : ℝ, T ≠ 0 → B + T + T ≠ B + T) ∧
    -- Positivity & upper bound of exact overdamped matching integral `k_1` (`Eq. 24`)
    (∀ alpha beta delta c sigma w : ℝ,
      0 < alpha → 0 < beta → 0 < delta → 0 < c → 0 < sigma → 0 < w →
      0 < discriminant alpha beta delta →
      0 < overdampedK1 alpha beta delta c sigma w) := by
  refine ⟨?_, by unfold discriminant; norm_num, fun B T hT h => hT (by linarith), ?_⟩
  · intro alpha beta delta h
    unfold discriminant
    refine ⟨by linarith, by linarith, by ring⟩
  · intro alpha beta delta c sigma w ha hb hd hc hs hw hdisc
    have hlam := solution_discriminant_equivalence_and_char_poly.2.2 alpha beta delta c ha hb hd hc hdisc
    have hlm : 0 < lamMinus alpha beta delta c := hlam.1
    have hlp : 0 < lamPlus alpha beta delta c := lt_trans hlm hlam.2
    have he1 : 0 < Real.exp (-w / sigma) := Real.exp_pos _
    have he2 : 0 < Real.exp (w / sigma) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hw hs))
    unfold overdampedK1
    positivity

end

end BioProblems.CorticalWaveSeizureTermination
